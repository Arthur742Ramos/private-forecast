"""Generate the certificate tables of PrivateForecast/AppCAgreementData.lean: the agreement
example (a signal about the rival's signals), where R(mu, nu) = eta(mu, nu) = 3/40.

Usage: python3 scripts/appc_agreement_gen.py > tables.lean
Requires numpy and scipy. The LP of Appendix B (primal: coupling and private kernels; dual:
weights, tests, potentials and kernel bounds) is solved in floating point by the generic
routines of scripts/appb_lp.py, then every number is replaced by an exact rational and all
constraints are re-checked with fractions before printing. The Lean kernel checks them again;
no floating-point value is used as a proof.

Encoding (as in PrivateForecast/AppCAgreement.lean): every signal is a pair of booleans.
Player 0's source signal x is stored as (x, x) and its target signal as (x, c), where
c = 1{y = y'} records whether player 1's two forecasts agree.
"""
import sys
from fractions import Fraction as Fr
from itertools import product
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from appb_lp import solve_dual, solve_primal, exact_dual, exact_primal
from appb_gen import table

TARGET = Fr(3, 40)


def acc(th, b):
    return Fr(3, 4) if b == th else Fr(1, 4)


def data():
    sig = [(c & 1, c >> 1) for c in range(4)]          # code = p.1 + 2 p.2
    S = [(sig[c % 4], sig[c // 4]) for c in range(16)]  # code = enc s_0 + 4 enc s_1
    mu, nu = {}, {}
    for th in [0, 1]:
        for s in S:
            a, b = s
            mu[th, s] = Fr(1, 2) * ((acc(th, a[0]) if a[1] == a[0] else 0)
                                    * acc(th, b[0]) * acc(th, b[1]))
            nu[th, s] = Fr(1, 2) * acc(th, a[0]) * ((1 if a[1] == int(b[0] == b[1]) else 0)
                                                    * acc(th, b[0]) * acc(th, b[1]))
    assert sum(mu.values()) == 1 and sum(nu.values()) == 1
    return dict(Om=[0, 1], S=S, T=S, I=[0, 1], sig=sig, tsig=sig, mu=mu, nu=nu)


def check_dual(D, cert):
    Om, S, T, I, sig, tsig, mu, nu = (D[k] for k in "Om S T I sig tsig mu nu".split())
    w, F, phi, psi, kap = (cert[k] for k in "w F phi psi kap".split())
    assert all(w[i] >= 0 for i in I) and sum(w.values()) == 1
    assert all(0 <= F[i, th, s, z] <= w[i] for i in I for th in Om for s in S for z in tsig)
    assert all(phi[th, s] + psi[th, t] <= sum(F[i, th, s, t[i]] for i in I)
               for th in Om for s in S for t in T)
    assert all(sum(F[i, th, s, z] * mu[th, s] for th in Om for s in S if s[i] == r) <= kap[i, r]
               for i in I for r in sig for z in tsig)
    val = (sum(phi[k] * mu[k] for k in phi) + sum(psi[k] * nu[k] for k in psi)
           - sum(kap.values()))
    assert val == TARGET, val


def main():
    D = data()
    V, r = solve_dual(D)
    cert, val = exact_dual(D, V, r, 10**4)
    assert val == TARGET, val
    check_dual(D, cert)
    V, r = solve_primal(D)
    res = exact_primal(D, V, r, 10**4)
    assert res is not None
    C, g, err = res
    assert all(e == TARGET for e in err.values()), err
    S, sig = D["S"], D["sig"]
    out = []
    out.append(table("qC", "The coupling `γ(θ, s, t)`.",
                     [[C[th, s, t] for t in S] for th in [0, 1] for s in S],
                     ("(θ : Bool) (s t : Prof)", "16 * θ.toNat + encP s", "encP t")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[g[i, r, z] for z in sig] for i in range(2) for r in sig],
                     ("(i : Fin 2) (r z : Sig)", "4 * i.val + encS r", "encS z")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[cert["F"][i, th, s, z] for z in sig] for i in range(2) for th in [0, 1]
                      for s in S],
                     ("(i : Fin 2) (θ : Bool) (s : Prof) (z : Sig)",
                      "32 * i.val + 16 * θ.toNat + encP s", "encS z")))
    out.append(table("qphi", "The dual potential `φ(θ, s)`.",
                     [[cert["phi"][th, s] for s in S] for th in [0, 1]],
                     ("(θ : Bool) (s : Prof)", "θ.toNat", "encP s")))
    out.append(table("qpsi", "The dual potential `ψ(θ, t)`.",
                     [[cert["psi"][th, s] for s in S] for th in [0, 1]],
                     ("(θ : Bool) (t : Prof)", "θ.toNat", "encP t")))
    out.append(table("qkap", "The kernel bounds `κ_i(r)`.",
                     [[cert["kap"][i, r] for r in sig] for i in range(2)],
                     ("(i : Fin 2) (r : Sig)", "i.val", "encS r")))
    out.append(table("qw", "The player weights `w_i`.",
                     [[cert["w"][i] for i in range(2)]],
                     ("(i : Fin 2)", "0", "i.val")))
    return "\n\n".join(out)


if __name__ == "__main__":
    print(main())
