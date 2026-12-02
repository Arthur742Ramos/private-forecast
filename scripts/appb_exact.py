"""Exact-rational LP machinery for Appendix B (used for R_3 = 501541/2126080).

* `leading(n)`: Example 3.5 with n markets (alpha = 3/4); `leading_canon(n)`: orbit
  representatives under per-market flips, market permutations and the firm swap.
* `primal_lp`, `dual_lp`: the LP of Appendix B and the certificate LP of
  PrivateForecast/AppBCertificate.lean, built with Fraction coefficients and restricted to
  invariant solutions (one variable per orbit; rows deduplicated).
* `simplex`: two-phase dense simplex in exact rational arithmetic (Bland's rule).
Standard library only.
"""
from fractions import Fraction as Fr
from itertools import product, permutations
import sys, time


def leading(n):
    acc = lambda th, b: Fr(3, 4) if b == th else Fr(1, 4)
    Om = list(product([0, 1], repeat=n))
    sig = Om
    S = list(product(sig, sig))
    mu, nu = {}, {}
    for th in Om:
        for s in S:
            v, w = Fr(1), Fr(1)
            for k in range(n):
                v *= Fr(1, 2) * acc(th[k], s[0][k]) * acc(th[k], s[1][k])
                w *= Fr(1, 2) * (acc(th[k], s[0][k]) if s[0][k] == s[1][k] else 0)
            mu[th, s], nu[th, s] = v, w
    return dict(Om=Om, S=S, T=S, I=[0, 1], sig=sig, tsig=sig, mu=mu, nu=nu)


def leading_canon(n):
    G = [(f, pi, sw) for f in product([0, 1], repeat=n) for pi in permutations(range(n))
         for sw in [(0, 1), (1, 0)]]
    act = lambda g, x: tuple(x[g[1][k]] ^ g[0][k] for k in range(n))
    prof = lambda g, s: tuple(act(g, s[g[2][j]]) for j in range(2))

    def image(g, key):
        tag = key[0]
        if tag in ("phi", "psi"):
            return (tag, act(g, key[1]), prof(g, key[2]))
        if tag in ("F", "u"):
            i, th, s, z = key[1:]
            return (tag, g[2].index(i), act(g, th), prof(g, s), act(g, z))
        if tag == "kap":
            return ("kap", g[2].index(key[1]), act(g, key[2]))
        if tag == "C":
            return ("C", act(g, key[1]), prof(g, key[2]), prof(g, key[3]))
        if tag == "g":
            return ("g", g[2].index(key[1]), act(g, key[2]), act(g, key[3]))
        if tag == "w":
            return ("w", g[2].index(key[1]))
        return key
    memo = {}

    def canon(key):
        if key not in memo:
            memo[key] = min(image(g, key) for g in G)
        return memo[key]
    return canon


class LP:
    """min c.x subject to rows (sense '<=' or '='), x_j >= 0 or free."""

    def __init__(self, canon):
        self.canon, self.idx, self.free, self.obj = canon, {}, [], {}
        self.rows = {}

    def var(self, key, free=False):
        key = self.canon(key)
        if key not in self.idx:
            self.idx[key] = len(self.free)
            self.free.append(free)
        return self.idx[key]

    def row(self, items, sense, rhs, free=()):
        r = {}
        for key, v in items:
            k = self.var(key, key[0] in free)
            r[k] = r.get(k, 0) + v
        r = tuple(sorted((k, v) for k, v in r.items() if v != 0))
        self.rows[(r, sense, rhs)] = True

    def cost(self, key, v, free=()):
        k = self.var(key, key[0] in free)
        self.obj[k] = self.obj.get(k, 0) + v


def primal_lp(D, canon):
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    L, fr = LP(canon), ("z",)
    for th in Om:
        for s in S:
            L.row([(("C", th, s, t), 1) for t in T if nu[th, t] > 0], "=", mu[th, s])
        for t in T:
            if nu[th, t] > 0:
                L.row([(("C", th, s, t), 1) for s in S], "=", nu[th, t])
    for i in I:
        for r in sig:
            L.row([(("g", i, r, z), 1) for z in tsig], "=", Fr(1))
        for th in Om:
            for s in S:
                for z in tsig:
                    L.row([(("u", i, th, s, z), -1), (("g", i, s[i], z), -mu[th, s])] +
                          [(("C", th, s, t), 1) for t in T if nu[th, t] > 0 and t[i] == z],
                          "<=", Fr(0))
        L.row([(("z",), -1)] + [(("u", i, th, s, z), 1) for th in Om for s in S for z in tsig],
              "<=", Fr(0), fr)
    L.cost(("z",), Fr(1), fr)
    return L


def dual_lp(D, canon):
    """Maximisation written as min of the negative."""
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    L, fr = LP(canon), ("phi", "psi", "kap")
    for th in Om:
        for s in S:
            L.cost(("phi", th, s), -mu[th, s], fr)
        for t in T:
            if nu[th, t] > 0:
                L.cost(("psi", th, t), -nu[th, t], fr)
    for i in I:
        for r in sig:
            L.cost(("kap", i, r), Fr(1), fr)
    for th in Om:
        for s in S:
            for t in T:
                if nu[th, t] > 0:
                    L.row([(("phi", th, s), 1), (("psi", th, t), 1)] +
                          [(("F", i, th, s, t[i]), -1) for i in I], "<=", Fr(0), fr)
    for i in I:
        for r in sig:
            for z in tsig:
                L.row([(("kap", i, r), -1)] + [(("F", i, th, s, z), mu[th, s])
                                               for th in Om for s in S if s[i] == r],
                      "<=", Fr(0), fr)
        for th in Om:
            for s in S:
                for z in tsig:
                    L.row([(("F", i, th, s, z), 1), (("w", i), -1)], "<=", Fr(0), fr)
    L.row([(("w", i), 1) for i in I], "=", Fr(1), fr)
    return L


def simplex(L, verbose=True):
    """Exact two-phase simplex. Returns (value, x) with x indexed like L.idx."""
    n0 = len(L.free)
    # column map: original var j -> (pos col, neg col or None)
    cols = []
    ncol = 0
    for j in range(n0):
        if L.free[j]:
            cols.append((ncol, ncol + 1)); ncol += 2
        else:
            cols.append((ncol, None)); ncol += 1
    rows = list(L.rows.keys())
    m = len(rows)
    A, b, basis = [], [], []
    nslack = sum(1 for _, s, _ in rows if s == "<=")
    total = ncol + nslack + m  # artificials at the end
    art0 = ncol + nslack
    sl = ncol
    for k, (r, sense, rhs) in enumerate(rows):
        a = [Fr(0)] * total
        for j, v in r:
            p, q = cols[j]
            a[p] += v
            if q is not None:
                a[q] -= v
        if sense == "<=":
            a[sl] = Fr(1); sl += 1
        rhs = Fr(rhs)
        if rhs < 0:
            a = [-x for x in a]; rhs = -rhs
        a[art0 + k] = Fr(1)
        A.append(a); b.append(rhs); basis.append(art0 + k)
    # sparse rows as dicts for speed
    T_ = [{j: v for j, v in enumerate(a) if v != 0} for a in A]

    def run(cost, allowed):
        # reduced costs computed from scratch each iteration is expensive; maintain objective row
        z = dict()
        for j, v in cost.items():
            if v != 0:
                z[j] = v
        zval = Fr(0)
        for k, bk in enumerate(basis):
            cb = cost.get(bk, 0)
            if cb != 0:
                for j, v in T_[k].items():
                    z[j] = z.get(j, 0) - cb * v
                zval -= cb * b[k]
        z = {j: v for j, v in z.items() if v != 0}
        it = 0
        t0 = time.time()
        while True:
            cand = [j for j, v in z.items() if v < 0 and allowed(j)]
            if not cand:
                return -zval
            e = min(cand, key=lambda j: (z[j], j)) if it % 50 != 49 else min(cand)
            best, lr = None, None
            for k in range(m):
                a = T_[k].get(e, 0)
                if a > 0:
                    ratio = b[k] / a
                    if best is None or ratio < best or (ratio == best and basis[k] < basis[lr]):
                        best, lr = ratio, k
            if lr is None:
                raise ValueError("unbounded")
            piv = T_[lr][e]
            prow = {j: v / piv for j, v in T_[lr].items()}
            b[lr] = b[lr] / piv
            T_[lr] = prow
            for k in range(m):
                if k != lr:
                    a = T_[k].get(e, 0)
                    if a != 0:
                        rk = T_[k]
                        for j, v in prow.items():
                            nv = rk.get(j, 0) - a * v
                            if nv == 0:
                                rk.pop(j, None)
                            else:
                                rk[j] = nv
                        b[k] -= a * b[lr]
            a = z.get(e, 0)
            if a != 0:
                for j, v in prow.items():
                    nv = z.get(j, 0) - a * v
                    if nv == 0:
                        z.pop(j, None)
                    else:
                        z[j] = nv
                zval -= a * b[lr]
            basis[lr] = e
            it += 1
            if verbose and it % 100 == 0:
                print(f"  it {it} obj {float(-zval):.10f} {time.time() - t0:.1f}s", file=sys.stderr)
    ph1 = {art0 + k: Fr(1) for k in range(m)}
    v1 = run(ph1, lambda j: True)
    assert v1 == 0, v1
    # drive out artificials at zero level when possible
    for k in range(m):
        if basis[k] >= art0:
            for j, v in list(T_[k].items()):
                if j < art0 and v != 0:
                    piv = v
                    prow = {jj: vv / piv for jj, vv in T_[k].items()}
                    b[k] /= piv
                    T_[k] = prow
                    for kk in range(m):
                        if kk != k and T_[kk].get(j, 0) != 0:
                            a = T_[kk][j]
                            for jj, vv in prow.items():
                                nv = T_[kk].get(jj, 0) - a * vv
                                if nv == 0:
                                    T_[kk].pop(jj, None)
                                else:
                                    T_[kk][jj] = nv
                            b[kk] -= a * b[k]
                    basis[k] = j
                    break
    ph2 = {}
    for j, v in L.obj.items():
        p, q = cols[j]
        ph2[p] = ph2.get(p, 0) + v
        if q is not None:
            ph2[q] = ph2.get(q, 0) - v
    val = run(ph2, lambda j: j < art0)
    xs = [Fr(0)] * total
    for k, bk in enumerate(basis):
        xs[bk] = b[k]
    x = {}
    for key, j in L.idx.items():
        p, q = cols[j]
        x[key] = xs[p] - (xs[q] if q is not None else 0)
    return val, x


def certificates3(n=3, verbose=False):
    """Exact primal and dual certificates for Example 3.5 with n markets, expanded to the full
    index sets and re-checked exactly. Coupling entries are only stored for t_0 = t_1
    (nu vanishes elsewhere)."""
    D, cn = leading(n), leading_canon(n)
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    vp, x = simplex(primal_lp(D, cn), verbose)
    vd, y = simplex(dual_lp(D, cn), verbose)
    vd = -vd
    assert vp == vd
    V = vp
    get = lambda sol, key: sol[cn(key)]
    # primal
    Cd = {(th, s, u): get(x, ("C", th, s, (u, u))) for th in Om for s in S for u in sig}
    g = {(i, r, z): get(x, ("g", i, r, z)) for i in I for r in sig for z in sig}
    assert all(v >= 0 for v in Cd.values()) and all(v >= 0 for v in g.values())
    assert all(sum(g[i, r, z] for z in sig) == 1 for i in I for r in sig)
    assert all(sum(Cd[th, s, u] for u in sig) == mu[th, s] for th in Om for s in S)
    for th in Om:
        for t in T:
            tot = sum(Cd[th, s, t[0]] for s in S) if t[0] == t[1] else 0
            assert tot == nu[th, t]
    for i in I:
        e = sum(abs(Cd[th, s, z] - g[i, s[i], z] * mu[th, s]) for th in Om for s in S for z in sig) / 2
        assert e == V, (e, V)
    # dual
    w = {i: get(y, ("w", i)) for i in I}
    assert all(v == Fr(1, len(I)) for v in w.values())
    F = {(i, th, s, z): get(y, ("F", i, th, s, z)) for i in I for th in Om for s in S for z in sig}
    assert all(0 <= v <= w[k[0]] for k, v in F.items())
    phi = {(th, s): get(y, ("phi", th, s)) for th in Om for s in S}
    psid = {(th, u): get(y, ("psi", th, (u, u))) for th in Om for u in sig}
    kap = {(i, r): get(y, ("kap", i, r)) for i in I for r in sig}
    for th in Om:
        for s in S:
            for u in sig:
                assert phi[th, s] + psid[th, u] <= F[0, th, s, u] + F[1, th, s, u]
    for i in I:
        for r in sig:
            for z in sig:
                assert sum(F[i, th, s, z] * mu[th, s] for th in Om for s in S if s[i] == r) <= kap[i, r]
    val = (sum(phi[k] * mu[k] for k in phi) + sum(psid[th, u] * nu[th, (u, u)] for th in Om for u in sig)
           - sum(kap.values()))
    assert val == V
    return dict(V=V, Cd=Cd, g=g, F=F, phi=phi, psid=psid, kap=kap, D=D)
