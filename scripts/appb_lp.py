"""Exact LP certificates for Appendix B (Table 2): R_2 = 39/206 (Example 3.5, two markets)
and the five-cycle R_1 = 9/4720 (Example 4.6, alpha = 3/4, eps = 1/16).

Solves the LP of Appendix B (primal) and the certificate LP (dual) in floating point
(scipy/HiGHS), recovers exact rationals and checks them exactly with fractions.

Dual certificate (see PrivateForecast/AppBCertificate.lean): weights w_i >= 0, sum 1;
tests F_i(th,s,z) in [0, w_i]; potentials phi(th,s), psi(th,t); kernel bounds kap_i(r) with
  phi(th,s) + psi(th,t) <= sum_i F_i(th,s,t_i)                  for all th,s,t
  sum_{th,s: s_i = r} F_i(th,s,z) mu(th,s) <= kap_i(r)          for all i,r,z
  value = sum phi mu + sum psi nu - sum_{i,r} kap_i(r).
"""
from fractions import Fraction as Fr
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import json, sys


def leading2():
    acc = lambda th, b: Fr(3, 4) if b == th else Fr(1, 4)
    Om = list(product([0, 1], repeat=2))
    sig = list(product([0, 1], repeat=2))          # one player's signal vector (markets)
    S = list(product(sig, sig))                      # profile: (s_0, s_1)
    mu, nu = {}, {}
    for th in Om:
        for s in S:
            v = Fr(1)
            for k in range(2):
                v *= Fr(1, 2) * acc(th[k], s[0][k]) * acc(th[k], s[1][k])
            mu[th, s] = v
            v = Fr(1)
            for k in range(2):
                v *= Fr(1, 2) * (acc(th[k], s[0][k]) if s[0][k] == s[1][k] else 0)
            nu[th, s] = v
    return dict(Om=Om, S=S, T=S, I=[0, 1], sig=sig, tsig=sig, mu=mu, nu=nu)


def leading2_canon():
    from itertools import permutations
    G = []
    for f in product([0, 1], repeat=2):
        for pi in permutations(range(2)):
            for sw in [(0, 1), (1, 0)]:
                G.append((f, pi, sw))

    def act(g, x):
        f, pi, sw = g
        return tuple(x[pi[k]] ^ f[k] for k in range(2))

    def prof(g, s):
        return tuple(act(g, s[g[2][j]]) for j in range(2))

    def image(g, key):
        tag = key[0]
        if tag == "phi" or tag == "psi":
            return (tag, act(g, key[1]), prof(g, key[2]))
        if tag == "F":
            i, th, s, z = key[1:]
            j = g[2].index(i)
            return ("F", j, act(g, th), prof(g, s), act(g, z))
        if tag == "kap":
            i, rr = key[1:]
            return ("kap", g[2].index(i), act(g, rr))
        if tag == "C":
            return ("C", act(g, key[1]), prof(g, key[2]), prof(g, key[3]))
        if tag == "g":
            return ("g", g[2].index(key[1]), act(g, key[2]), act(g, key[3]))
        if tag == "u":
            i, th, s, z = key[1:]
            return ("u", g[2].index(i), act(g, th), prof(g, s), act(g, z))
        if tag == "w":
            return ("w", g[2].index(key[1]))
        return key
    memo = {}

    def canon(key):
        if key not in memo:
            memo[key] = min(image(g, key) for g in G)
        return memo[key]
    return canon


def fivecycle_canon():
    G = []
    for rot in range(5):
        for refl in [False, True]:
            perm = tuple(((-j if refl else j) + rot) % 5 for j in range(5))
            for f in [0, 1]:
                G.append((perm, f))

    def prof(g, s):
        perm, f = g
        return tuple(s[perm[j]] ^ f for j in range(5))

    def image(g, key):
        perm, f = g
        tag = key[0]
        if tag in ("phi", "psi"):
            return (tag, key[1] ^ f, prof(g, key[2]))
        if tag in ("F", "u"):
            i, th, s, z = key[1:]
            return (tag, perm.index(i), th ^ f, prof(g, s), z ^ f)
        if tag == "kap":
            return ("kap", perm.index(key[1]), key[2] ^ f)
        if tag == "C":
            return ("C", key[1] ^ f, prof(g, key[2]), prof(g, key[3]))
        if tag == "g":
            return ("g", perm.index(key[1]), key[2] ^ f, key[3] ^ f)
        if tag == "w":
            return ("w", perm.index(key[1]))
        return key
    memo = {}

    def canon(key):
        if key not in memo:
            memo[key] = min(image(g, key) for g in G)
        return memo[key]
    return canon


def fivecycle():
    acc = lambda th, b: Fr(3, 4) if b == th else Fr(1, 4)
    eps = Fr(1, 16)
    Om = [0, 1]
    S = list(product([0, 1], repeat=5))
    darts = [(a, b) for a in range(5) for b in range(5) if b == (a + 1) % 5 or a == (b + 1) % 5]
    mu, nu = {}, {}
    for th in Om:
        for s in S:
            ind = Fr(1)
            for w in range(5):
                ind *= acc(th, s[w])
            avg = Fr(0)
            for a, b in darts:
                if s[a] == s[b]:
                    p = Fr(1)
                    for w in range(5):
                        if w != b:
                            p *= acc(th, s[w])
                    avg += p
            avg /= 10
            mu[th, s] = ind / 2
            nu[th, s] = ((1 - eps) * ind + eps * avg) / 2
    return dict(Om=Om, S=S, T=S, I=list(range(5)), sig=[0, 1], tsig=[0, 1], mu=mu, nu=nu)


class Vars:
    def __init__(self):
        self.idx = {}
        self.lb, self.ub = [], []

    def add(self, key, lb=None, ub=None):
        self.idx[key] = len(self.lb)
        self.lb.append(lb)
        self.ub.append(ub)
        return self.idx[key]


def solve_dual(D, canon=lambda k: k, method="highs-ds"):
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    V = Vars()
    lbs = {"w": 0, "F": 0}

    def var(key):
        key = canon(key)
        if key not in V.idx:
            V.add(key, lbs.get(key[0]), None)
        return V.idx[key]
    obj = {}

    def addc(key, v):
        k = var(key)
        obj[k] = obj.get(k, 0) + v
    for th in Om:
        for s in S:
            addc(("phi", th, s), -float(mu[th, s]))
        for t in T:
            if nu[th, t] > 0:
                addc(("psi", th, t), -float(nu[th, t]))
    for i in I:
        for r in sig:
            addc(("kap", i, r), 1.0)
    rows = set()

    def addrow(items):
        row = {}
        for key, v in items:
            k = var(key)
            row[k] = row.get(k, 0) + v
        rows.add(tuple(sorted((k, v) for k, v in row.items() if v != 0)))
    for th in Om:
        for s in S:
            for t in T:
                if nu[th, t] > 0:
                    addrow([(("phi", th, s), 1.0), (("psi", th, t), 1.0)] +
                           [(("F", i, th, s, t[i]), -1.0) for i in I])
    for i in I:
        for r in sig:
            for z in tsig:
                addrow([(("kap", i, r), -1.0)] + [(("F", i, th, s, z), float(mu[th, s]))
                                                 for th in Om for s in S if s[i] == r])
        for th in Om:
            for s in S:
                for z in tsig:
                    addrow([(("F", i, th, s, z), 1.0), (("w", i), -1.0)])
    weq = [(var(("w", i))) for i in I]
    n = len(V.lb)
    c = np.zeros(n)
    for k, v in obj.items():
        c[k] = v
    rows = sorted(rows)
    A = lil_matrix((len(rows), n))
    for j, row in enumerate(rows):
        for k, v in row:
            A[j, k] = v
    Aeq = lil_matrix((1, n))
    for k in weq:
        Aeq[0, k] += 1
    res = linprog(c, A_ub=A.tocsr(), b_ub=np.zeros(len(rows)), A_eq=Aeq.tocsr(), b_eq=[1],
                  bounds=list(zip(V.lb, V.ub)), method=method)
    res.canon = canon
    return V, res


def solve_primal(D, canon=lambda k: k, method="highs-ds"):
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    V = Vars()

    def var(key):
        key = canon(key)
        if key not in V.idx:
            V.add(key, None if key[0] == "z" else 0, None)
        return V.idx[key]
    eqs, ubs = set(), set()

    def addrow(target, items, rhs):
        row = {}
        for key, v in items:
            k = var(key)
            row[k] = row.get(k, 0) + v
        target.add((tuple(sorted((k, v) for k, v in row.items() if v != 0)), rhs))
    for th in Om:
        for s in S:
            addrow(eqs, [(("C", th, s, t), 1.0) for t in T if nu[th, t] > 0], float(mu[th, s]))
        for t in T:
            if nu[th, t] > 0:
                addrow(eqs, [(("C", th, s, t), 1.0) for s in S], float(nu[th, t]))
    for i in I:
        for r in sig:
            addrow(eqs, [(("g", i, r, z), 1.0) for z in tsig], 1.0)
        for th in Om:
            for s in S:
                for z in tsig:
                    addrow(ubs, [(("u", i, th, s, z), -1.0), (("g", i, s[i], z), -float(mu[th, s]))]
                           + [(("C", th, s, t), 1.0) for t in T if nu[th, t] > 0 and t[i] == z], 0.0)
        addrow(ubs, [(("z",), -1.0)] + [(("u", i, th, s, z), 1.0)
                                        for th in Om for s in S for z in tsig], 0.0)
    n = len(V.lb)
    c = np.zeros(n)
    c[var(("z",))] = 1

    def mat(rs):
        rs = sorted(rs)
        A = lil_matrix((len(rs), n))
        for j, (row, _) in enumerate(rs):
            for k, v in row:
                A[j, k] = v
        return A.tocsr(), [b for _, b in rs]
    Aub, bub = mat(ubs)
    Aeq, beq = mat(eqs)
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                  bounds=list(zip(V.lb, V.ub)), method=method)
    res.canon = canon
    return V, res


if __name__ == "__main__":
    D = {"leading2": leading2, "five": fivecycle}[sys.argv[1]]()
    V, r = solve_dual(D)
    print("dual", r.status, -r.fun)
    V, r = solve_primal(D)
    print("primal", r.status, r.fun)


def exact_dual(D, V, r, den):
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    x = r.x
    q = lambda key: Fr(float(x[V.idx[r.canon(key)]])).limit_denominator(den)
    w = {i: q(("w", i)) for i in I}
    w[I[-1]] = 1 - sum(w[i] for i in I[:-1])
    F = {}
    for i in I:
        for th in Om:
            for s in S:
                for z in tsig:
                    F[i, th, s, z] = min(max(q(("F", i, th, s, z)), Fr(0)), w[i])
    phi = {(th, s): q(("phi", th, s)) for th in Om for s in S}
    psi = {}
    for th in Om:
        for t in T:
            psi[th, t] = min(sum(F[i, th, s, t[i]] for i in I) - phi[th, s] for s in S)
    kap = {}
    for i in I:
        for r_ in sig:
            kap[i, r_] = max(sum(F[i, th, s, z] * mu[th, s] for th in Om for s in S if s[i] == r_)
                             for z in tsig)
    val = (sum(phi[k] * mu[k] for k in phi) + sum(psi[k] * nu[k] for k in psi)
           - sum(kap.values()))
    return dict(w=w, F=F, phi=phi, psi=psi, kap=kap), val


def exact_primal(D, V, r, den):
    """Rationalize a primal solution; return (C, g, errors) or None if marginals fail."""
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    x = r.x
    q = lambda key: Fr(float(x[V.idx[r.canon(key)]])).limit_denominator(den)
    C = {(th, s, t): (q(("C", th, s, t)) if nu[th, t] > 0 else Fr(0))
         for th in Om for s in S for t in T}
    g = {(i, rr, z): q(("g", i, rr, z)) for i in I for rr in sig for z in tsig}
    ok = all(v >= 0 for v in C.values()) and all(v >= 0 for v in g.values())
    ok = ok and all(sum(g[i, rr, z] for z in tsig) == 1 for i in I for rr in sig)
    ok = ok and all(sum(C[th, s, t] for t in T) == mu[th, s] for th in Om for s in S)
    ok = ok and all(sum(C[th, s, t] for s in S) == nu[th, t] for th in Om for t in T)
    if not ok:
        return None
    err = {}
    for i in I:
        e = Fr(0)
        for th in Om:
            for s in S:
                for z in tsig:
                    gam = sum(C[th, s, t] for t in T if t[i] == z)
                    e += abs(gam - g[i, s[i], z] * mu[th, s])
        err[i] = e / 2
    return C, g, err


def certificates(name):
    """Exact primal (C, g) and dual (w, F, phi, psi, kap) certificates, checked in fractions."""
    if name == "leading2":
        D, cn, target, dden, pden = leading2(), leading2_canon(), Fr(39, 206), 10**6, 10**8
    else:
        D, cn, target, dden, pden = fivecycle(), fivecycle_canon(), Fr(9, 4720), 10**6, 10**8
    V, r = solve_dual(D, cn)
    cert, val = exact_dual(D, V, r, dden)
    assert val == target, (val, target)
    V, r = solve_primal(D, cn)
    res = exact_primal(D, V, r, pden)
    assert res is not None
    C, g, err = res
    assert all(e <= target for e in err.values())
    return D, cert, (C, g), target
