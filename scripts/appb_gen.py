"""Generate the certificate tables of PrivateForecast/AppBFiveCycle.lean and
PrivateForecast/AppBLeading2.lean (Appendix B, Table 2).

Usage: python3 scripts/appb_gen.py five|leading2|leading3 > tables.lean
Prints the Lean `def`s of the tables; the proofs in the Lean files are hand-written.
Requires numpy and scipy (floating-point LP solve); all certificates are then made exact and
re-checked with fractions in scripts/appb_lp.py before being printed (the Lean kernel checks
them again).
"""
import sys
from fractions import Fraction as Fr
from math import lcm
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from appb_lp import certificates


def table(name, doc, rows, acc):
    """A table packed as one natural number per row; entry `c` of row `r` is
    `(((row >>> (w c)) % 2^w) - O) / D`.  `acc` = (signature, row expression, column expression)."""
    vals = [Fr(v) for row in rows for v in row]
    D = lcm(*[v.denominator for v in vals])
    O = max(0, -min(int(v * D) for v in vals))
    w = max((int(v * D) + O).bit_length() for v in vals) or 1
    packed = [sum((int(Fr(v) * D) + O) << (w * c) for c, v in enumerate(row)) for row in rows]
    sig, rexp, cexp = acc
    out = [f"/-- {doc} -/", f"def {name}Data : List ℕ := ["]
    out += ["  " + str(x) + ("," if j < len(packed) - 1 else "]") for j, x in enumerate(packed)]
    out.append(f"def {name} {sig} : ℚ := lookQ {name}Data {w} {O} {D} ({rexp}) ({cexp})")
    return "\n".join(out)


def bits(c, n):
    return tuple((c >> k) & 1 for k in range(n))


def five():
    D, cert, (C, g), target = certificates("five")
    S = [bits(c, 5) for c in range(32)]
    out = []
    out.append(table("qC", "The coupling `γ(θ, s, t)`.",
                     [[C[th, s, t] for t in S] for th in [0, 1] for s in S],
                     ("(θ : Bool) (s t : Fin 5 → Bool)", "32 * θ.toNat + enc s", "enc t")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[g[i, r, z] for z in [0, 1]] for i in range(5) for r in [0, 1]],
                     ("(i : Fin 5) (r z : Bool)", "2 * i.val + r.toNat", "z.toNat")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[cert["F"][i, th, s, z] for z in [0, 1]] for i in range(5) for th in [0, 1]
                      for s in S],
                     ("(i : Fin 5) (θ : Bool) (s : Fin 5 → Bool) (z : Bool)",
                      "64 * i.val + 32 * θ.toNat + enc s", "z.toNat")))
    out.append(table("qphi", "The dual potential `φ(θ, s)`.",
                     [[cert["phi"][th, s] for s in S] for th in [0, 1]],
                     ("(θ : Bool) (s : Fin 5 → Bool)", "θ.toNat", "enc s")))
    out.append(table("qpsi", "The dual potential `ψ(θ, t)`.",
                     [[cert["psi"][th, s] for s in S] for th in [0, 1]],
                     ("(θ : Bool) (t : Fin 5 → Bool)", "θ.toNat", "enc t")))
    out.append(table("qkap", "The kernel bounds `κ_i(r)`.",
                     [[cert["kap"][i, r] for r in [0, 1]] for i in range(5)],
                     ("(i : Fin 5) (r : Bool)", "i.val", "r.toNat")))
    assert all(v == Fr(1, 5) for v in cert["w"].values())
    return "\n\n".join(out)


def leading2():
    D, cert, (C, g), target = certificates("leading2")
    V = [bits(c, 2) for c in range(4)]          # theta, a signal vector of one player
    P = [(V[c % 4], V[c // 4]) for c in range(16)]  # profile code = enc s_0 + 4 enc s_1
    out = []
    out.append(table("qC", "The coupling `γ(θ, s, t)`.",
                     [[C[th, s, t] for t in P] for th in V for s in P],
                     ("(θ : Vec) (s t : Prof)", "16 * encV θ + encP s", "encP t")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[g[i, r, z] for z in V] for i in range(2) for r in V],
                     ("(i : Fin 2) (r z : Vec)", "4 * i.val + encV r", "encV z")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[cert["F"][i, th, s, z] for z in V] for i in range(2) for th in V for s in P],
                     ("(i : Fin 2) (θ : Vec) (s : Prof) (z : Vec)",
                      "64 * i.val + 16 * encV θ + encP s", "encV z")))
    out.append(table("qphi", "The dual potential `φ(θ, s)`.",
                     [[cert["phi"][th, s] for s in P] for th in V],
                     ("(θ : Vec) (s : Prof)", "encV θ", "encP s")))
    out.append(table("qpsi", "The dual potential `ψ(θ, t)`.",
                     [[cert["psi"][th, s] for s in P] for th in V],
                     ("(θ : Vec) (t : Prof)", "encV θ", "encP t")))
    out.append(table("qkap", "The kernel bounds `κ_i(r)`.",
                     [[cert["kap"][i, r] for r in V] for i in range(2)],
                     ("(i : Fin 2) (r : Vec)", "i.val", "encV r")))
    assert all(v == Fr(1, 2) for v in cert["w"].values())
    return "\n\n".join(out)


def leading3():
    """Tables for PrivateForecast/AppBLeading3Data.lean (exact simplex, scripts/appb_exact.py)."""
    from appb_exact import certificates3
    c = certificates3()
    V = [bits(k, 3) for k in range(8)]
    P = [(V[k % 8], V[k // 8]) for k in range(64)]
    out = []
    out.append(table("qCd", "The coupling on the diagonal: `γ(θ, s, (u, u))`.",
                     [[c["Cd"][th, s, u] for u in V] for th in V for s in P],
                     ("(θ : Vec) (s : Prof) (u : Vec)", "64 * encV θ + encP s", "encV u")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[c["g"][i, r, z] for z in V] for i in range(2) for r in V],
                     ("(i : Fin 2) (r z : Vec)", "8 * i.val + encV r", "encV z")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[c["F"][i, th, s, z] for z in V] for i in range(2) for th in V for s in P],
                     ("(i : Fin 2) (θ : Vec) (s : Prof) (z : Vec)",
                      "512 * i.val + 64 * encV θ + encP s", "encV z")))
    out.append(table("qphi", "The dual potential `φ(θ, s)`.",
                     [[c["phi"][th, s] for s in P] for th in V],
                     ("(θ : Vec) (s : Prof)", "encV θ", "encP s")))
    out.append(table("qpsid", "The dual potential on the diagonal: `ψ(θ, (u, u))`.",
                     [[c["psid"][th, u] for u in V] for th in V],
                     ("(θ : Vec) (u : Vec)", "encV θ", "encV u")))
    out.append(table("qkap", "The kernel bounds `κ_i(r)`.",
                     [[c["kap"][i, r] for r in V] for i in range(2)],
                     ("(i : Fin 2) (r : Vec)", "i.val", "encV r")))
    return "\n\n".join(out)


if __name__ == "__main__":
    print({"five": five, "leading2": leading2, "leading3": leading3}[sys.argv[1]]())
