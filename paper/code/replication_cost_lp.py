#!/usr/bin/env python3
"""Replication script for "Private Forecasts across Independent Markets" (Appendix B).

eta_n = min over couplings gamma and private kernels g_i of max_i e_i, where
e_i = TV(law of (theta, s, t_i) under gamma, mu(theta, s) g_i(t_i | s_i)).
By the identity R = eta (Theorem 2.3) these are replication costs. Usage:
    python3 replication_cost_lp.py            # tv 1 2 3 c5 reverse
    python3 replication_cost_lp.py 4          # two-firm n = 4 (about two minutes)

Everything is exact rational arithmetic (fractions.Fraction). The LP is reduced
by symmetries that leave the convex problem invariant (so an invariant optimum
exists): per-market state flips, permutations of markets, swapping firms.
Each optimum is certified by an exact dual solution checked against the
original constraint data.
"""
import itertools
import math
import sys
import time
from fractions import Fraction as F

# ----------------------------------------------------------------------------
# Small exact LP:  minimize c.x  s.t.  A x = b,  x >= 0   (two-phase simplex)
# ----------------------------------------------------------------------------


class LP:
    def __init__(self):
        self.nv = 0
        self.rows = []  # (dict col->coef, rhs)
        self.c = {}

    def var(self):
        self.nv += 1
        return self.nv - 1

    def eq(self, coefs, rhs):
        self.rows.append(({j: F(v) for j, v in coefs.items() if v}, F(rhs)))

    def ge(self, coefs, rhs):
        s = self.var()
        d = {j: F(v) for j, v in coefs.items() if v}
        d[s] = F(-1)
        self.rows.append((d, F(rhs)))


def solve(lp, verbose=False):
    n, m = lp.nv, len(lp.rows)
    N = n + m
    T, b, sgn = [], [], []
    for i, (d, r) in enumerate(lp.rows):
        sg = -1 if r < 0 else 1
        row = [F(0)] * N
        for j, v in d.items():
            row[j] += sg * v
        row[n + i] = F(1)
        T.append(row)
        b.append(sg * r)
        sgn.append(sg)
    basis = [n + i for i in range(m)]

    def pivot(pr, pc, obj, negz):
        prow = T[pr]
        pv = prow[pc]
        if pv != 1:
            inv = 1 / pv
            for j in range(N):
                if prow[j]:
                    prow[j] *= inv
            b[pr] *= inv
        nz = [j for j in range(N) if prow[j]]
        bp = b[pr]
        for i in range(len(T)):
            if i != pr:
                f = T[i][pc]
                if f:
                    row = T[i]
                    for j in nz:
                        row[j] -= f * prow[j]
                    b[i] -= f * bp
        f = obj[pc]
        if f:
            for j in nz:
                obj[j] -= f * prow[j]
            negz -= f * bp
        basis[pr] = pc
        return negz

    def run(obj, negz, allowed, tag):
        it, stall, bland = 0, 0, False
        t0 = time.time()
        while True:
            pc = -1
            if bland:
                for j in range(N):
                    if allowed[j] and obj[j] < 0:
                        pc = j
                        break
            else:
                best = 0
                for j in range(N):
                    if allowed[j] and obj[j] < best:
                        best, pc = obj[j], j
            if pc < 0:
                return negz
            pr, br = -1, None
            for i in range(len(T)):
                a = T[i][pc]
                if a > 0:
                    r = b[i] / a
                    if br is None or r < br or (r == br and basis[i] < basis[pr]):
                        br, pr = r, i
            if pr < 0:
                raise RuntimeError("unbounded")
            old = negz
            negz = pivot(pr, pc, obj, negz)
            it += 1
            if negz == old:
                stall += 1
                bland = stall > 30
            else:
                stall, bland = 0, False
            if verbose and it % 100 == 0:
                print(f"  [{tag}] it={it} obj={float(-negz):.10f} "
                      f"t={time.time() - t0:.0f}s", file=sys.stderr, flush=True)

    # Phase 1
    allowed = [True] * N
    obj = [F(0)] * N
    for j in range(n):
        obj[j] = -sum((T[i][j] for i in range(m)), F(0))
    negz = -sum(b, F(0))
    negz = run(obj, negz, allowed, "phase1")
    if -negz != 0:
        raise RuntimeError("infeasible")
    # Drive artificials out; drop redundant rows
    i = 0
    while i < len(T):
        if basis[i] >= n:
            pc = next((j for j in range(n) if T[i][j] != 0), -1)
            if pc >= 0:
                pivot(i, pc, [F(0)] * N, F(0))
                i += 1
            else:
                del T[i], b[i], basis[i]
            continue
        i += 1
    # Phase 2
    allowed = [j < n for j in range(N)]
    c = [F(0)] * N
    for j, v in lp.c.items():
        c[j] = F(v)
    obj = c[:]
    for i in range(len(T)):
        cb = c[basis[i]]
        if cb:
            for j in range(N):
                if T[i][j]:
                    obj[j] -= cb * T[i][j]
    negz = -sum((c[basis[i]] * b[i] for i in range(len(T))), F(0))
    negz = run(obj, negz, allowed, "phase2")
    val = -negz
    x = [F(0)] * n
    for i in range(len(T)):
        if basis[i] < n:
            x[basis[i]] = b[i]
    # Exact certificate check against the ORIGINAL data.
    y = [sgn[i] * (-obj[n + i]) for i in range(m)]  # duals of original rows
    for (d, r) in lp.rows:  # primal feasibility
        assert sum((v * x[j] for j, v in d.items()), F(0)) == r
    assert all(v >= 0 for v in x)
    assert sum((v * x[j] for j, v in lp.c.items()), F(0)) == val
    red = [F(lp.c.get(j, 0)) for j in range(n)]  # dual feasibility
    for i, (d, r) in enumerate(lp.rows):
        if y[i]:
            for j, v in d.items():
                red[j] -= y[i] * v
    assert all(v >= 0 for v in red), "dual infeasible"
    assert sum((y[i] * lp.rows[i][1] for i in range(m)), F(0)) == val  # strong duality
    return val, x


# ----------------------------------------------------------------------------
# Two-firm example: private independent 3/4 forecasts vs one public forecast
# ----------------------------------------------------------------------------
P1 = {0: F(3, 4), 1: F(1, 4)}  # law of a signal bit given theta = 0


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for rest in compositions(n - i, k - 1):
            yield (i,) + rest


def eta_two_firm(n, verbose=False):
    types = list(itertools.product((0, 1), repeat=3))  # (s1_j, s2_j, t_j)
    idx = {tp: i for i, tp in enumerate(types)}
    orbits = list(compositions(n, 8))

    def swap(k):
        return tuple(k[idx[(tp[1], tp[0], tp[2])]] for tp in types)

    def rep(k):
        return min(k, swap(k))

    lp = LP()
    Cvar = {}
    for k in orbits:
        r = rep(k)
        if r not in Cvar:
            Cvar[r] = lp.var()
    h = [lp.var() for _ in range(n + 1)]  # g(t|s1) = h[weight(t xor s1)]
    obj = {}
    sts = {}
    tw = {}
    for k in orbits:
        size = math.factorial(n)
        for kt in k:
            size //= math.factorial(kt)
        pi = F(1)
        for tp, kt in zip(types, k):
            pi *= (P1[tp[0]] * P1[tp[1]]) ** kt
        v1 = sum(kt for tp, kt in zip(types, k) if tp[0] != tp[2])
        a = lp.var()
        obj[a] = F(1)
        # a >= C_o - |o| pi_o h_{v1}   (positive part of the TV difference)
        lp.ge({a: 1, Cvar[rep(k)]: -1, h[v1]: size * pi}, 0)
        m = tuple(sum(kt for tp, kt in zip(types, k) if tp[:2] == ab)
                  for ab in itertools.product((0, 1), repeat=2))
        sts.setdefault(m, {}).setdefault(Cvar[rep(k)], F(0))
        sts[m][Cvar[rep(k)]] += 1
        w = sum(kt for tp, kt in zip(types, k) if tp[2] == 1)
        tw.setdefault(w, {}).setdefault(Cvar[rep(k)], F(0))
        tw[w][Cvar[rep(k)]] += 1
    seen = set()
    for m, coefs in sts.items():
        msw = (m[0], m[2], m[1], m[3])
        if min(m, msw) in seen:
            continue
        seen.add(min(m, msw))
        size = math.factorial(n)
        for mm in m:
            size //= math.factorial(mm)
        mass = F(size)
        for ab, mm in zip(itertools.product((0, 1), repeat=2), m):
            mass *= (P1[ab[0]] * P1[ab[1]]) ** mm
        lp.eq(coefs, mass)
    for w in range(n):  # weight n is implied by total mass
        lp.eq(tw[w], math.comb(n, w) * F(1, 4) ** w * F(3, 4) ** (n - w))
    lp.eq({h[v]: math.comb(n, v) for v in range(n + 1)}, 1)
    lp.c = obj
    val, x = solve(lp, verbose)
    return val, [x[j] for j in h]


# ----------------------------------------------------------------------------
# Five-cycle graph model, one market, sharing probability eps = 1/16
# ----------------------------------------------------------------------------
def five_cycle_laws(eps):
    m = 5
    edges = [(i, (i + 1) % m) for i in range(m)]
    P, Q = {}, {}
    for x in itertools.product((0, 1), repeat=m):  # 1 = forecast error
        px = F(1)
        for xi in x:
            px *= P1[xi]
        P[x] = px
        mix = F(0)
        for (u, v) in edges:
            if x[u] == x[v]:
                q = P1[x[u]]
                for i in range(m):
                    if i not in (u, v):
                        q *= P1[x[i]]
                mix += q
        Q[x] = (1 - eps) * px + eps * mix / len(edges)
    return P, Q


def eta_five_cycle(eps, verbose=False):
    m = 5
    P, Q = five_cycle_laws(eps)
    perms = []
    for r in range(m):
        perms.append([(i + r) % m for i in range(m)])
        perms.append([(r - i) % m for i in range(m)])

    def act(p, x):
        return tuple(x[p[i]] for i in range(m))

    sig = list(itertools.product((0, 1), repeat=m))
    orb_of, orb_size = {}, {}
    for s in sig:
        for t in sig:
            key = min((act(p, s), act(p, t)) for p in perms)
            orb_of[(s, t)] = key
            orb_size[key] = orb_size.get(key, 0) + 1
    lp = LP()
    C = {k: lp.var() for k in orb_size}
    k0, k1 = lp.var(), lp.var()  # common kernel g(b|a): k0 if b == a else k1
    lp.eq({k0: 1, k1: 1}, 1)

    def canon(x):
        return min(act(p, x) for p in perms)

    for s in {canon(s) for s in sig}:
        coefs = {}
        for t in sig:
            o = orb_of[(s, t)]
            coefs[C[o]] = coefs.get(C[o], F(0)) + F(1, orb_size[o])
        lp.eq(coefs, P[s])
    for t in {canon(t) for t in sig}:
        coefs = {}
        for s in sig:
            o = orb_of[(s, t)]
            coefs[C[o]] = coefs.get(C[o], F(0)) + F(1, orb_size[o])
        lp.eq(coefs, Q[t])
    obj = {}
    for s in sig:  # player 0; the dihedral symmetry makes all e_i equal
        for bit in (0, 1):
            a = lp.var()
            obj[a] = F(1)
            coefs = {a: F(1)}
            for t in sig:
                if t[0] == bit:
                    o = orb_of[(s, t)]
                    coefs[C[o]] = coefs.get(C[o], F(0)) - F(1, orb_size[o])
            kv = k0 if bit == s[0] else k1
            coefs[kv] = coefs.get(kv, F(0)) + P[s]
            lp.ge(coefs, 0)
    lp.c = obj
    val, x = solve(lp, verbose)
    return val, (x[k0], x[k1])


# ---------------------------------------------------------------------------
# Generic eta for small explicit structures (no symmetry reduction)
# ---------------------------------------------------------------------------
def eta_generic(mu, nu, m):
    """mu: dict (theta, s_tuple) -> prob, nu: dict (theta, t_tuple) -> prob."""
    thetas = sorted({k[0] for k in mu} | {k[0] for k in nu})
    S = sorted({k[1] for k in mu})
    T = sorted({k[1] for k in nu})
    Si = [sorted({s[i] for s in S}) for i in range(m)]
    Ti = [sorted({t[i] for t in T}) for i in range(m)]
    lp = LP()
    G = {}
    for th in thetas:
        for s in S:
            if mu.get((th, s), 0) == 0:
                continue
            for t in T:
                if nu.get((th, t), 0) == 0:
                    continue
                G[(th, s, t)] = lp.var()
    for th in thetas:
        for s in S:
            if mu.get((th, s), 0):
                lp.eq({G[(th, s, t)]: 1 for t in T if (th, s, t) in G}, mu[(th, s)])
        for t in T:
            if nu.get((th, t), 0):
                lp.eq({G[(th, s, t)]: 1 for s in S if (th, s, t) in G}, nu[(th, t)])
    g = [{(a, b): lp.var() for a in Si[i] for b in Ti[i]} for i in range(m)]
    for i in range(m):
        for a in Si[i]:
            lp.eq({g[i][(a, b)]: 1 for b in Ti[i]}, 1)
    z = lp.var()
    for i in range(m):
        tot = {z: F(1)}
        for th in thetas:
            for s in S:
                if not mu.get((th, s), 0):
                    continue
                for b in Ti[i]:
                    av = lp.var()
                    tot[av] = F(-1)
                    co = {av: F(1), g[i][(s[i], b)]: mu[(th, s)]}
                    for t in T:
                        if t[i] == b and (th, s, t) in G:
                            co[G[(th, s, t)]] = co.get(G[(th, s, t)], F(0)) - 1
                    lp.ge(co, 0)
        lp.ge(tot, 0)
    lp.c = {z: F(1)}
    val, _ = solve(lp)
    return val


def bsc(x, th, a):
    return a if x == th else 1 - a



if __name__ == "__main__":
    which = sys.argv[1:] or ["tv", "1", "2", "3", "c5", "reverse"]
    claims = {1: F(3, 28), 2: F(39, 206), 3: F(501541, 2126080)}
    for w in which:
        t0 = time.time()
        if w == "tv":
            P, Q = five_cycle_laws(F(1, 16))
            tv = sum(abs(P[x] - Q[x]) for x in P) / 2
            print(f"five-cycle one-market TV(mu, nu), eps=1/16: {tv} = {float(tv):.6f}"
                  f"  (paper: 189/16384, match={tv == F(189, 16384)})", flush=True)
        elif w == "reverse":
            a, half = F(3, 4), F(1, 2)
            indep = {(th, (x, y)): half * bsc(x, th, a) * bsc(y, th, a)
                     for th in (0, 1) for x in (0, 1) for y in (0, 1)}
            public = {(th, (x, x)): half * bsc(x, th, a) for th in (0, 1) for x in (0, 1)}
            v1 = eta_generic(indep, public, 2)
            v2 = eta_generic(public, indep, 2)
            print(f"one market, no symmetry reduction: private -> common {v1}, "
                  f"common -> private {v2}  [{time.time() - t0:.1f}s]", flush=True)
        elif w == "c5":
            val, k = eta_five_cycle(F(1, 16), verbose=True)
            print(f"five-cycle eta_1 (eps=1/16): {val} = {float(val):.6f}; "
                  f"kernel crossover = {k[1]}  [{time.time() - t0:.1f}s]", flush=True)
        else:
            n = int(w)
            val, h = eta_two_firm(n, verbose=True)
            c = claims.get(n)
            tag = f"paper: {c}, match={val == c}" if c is not None else "n = 4"
            print(f"two-firm eta_{n}: {val} = {float(val):.8f}  ({tag}); "
                  f"kernel h = {[str(v) for v in h]}  [{time.time() - t0:.1f}s]", flush=True)
