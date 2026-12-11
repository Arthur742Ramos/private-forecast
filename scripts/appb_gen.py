"""Generate the certificate tables of PrivateForecast/AppBFiveCycle.lean and
PrivateForecast/AppBLeading2.lean (Appendix B, Table 2).

Usage: python3 scripts/appb_gen.py five|leading2|leading3|leading4 > tables.lean
Prints the Lean `def`s of the tables; the proofs in the Lean files are hand-written.
Requires numpy and scipy (floating-point LP solve); all certificates are then made exact and
re-checked with fractions in scripts/appb_lp.py before being printed (the Lean kernel checks
them again).
"""
import sys
from fractions import Fraction as Fr
from math import lcm
sys.set_int_max_str_digits(0)  # packed rows of the larger tables exceed the default limit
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
                     [[c["Cd"][th, s, u] for s in P for u in V] for th in V],
                     ("(θ : Vec) (s : Prof) (u : Vec)", "encV θ", "8 * encP s + encV u")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[c["g"][i, r, z] for z in V] for i in range(2) for r in V],
                     ("(i : Fin 2) (r z : Vec)", "8 * i.val + encV r", "encV z")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[c["F"][i, th, s, z] for s in P for z in V] for i in range(2) for th in V],
                     ("(i : Fin 2) (θ : Vec) (s : Prof) (z : Vec)",
                      "8 * i.val + encV θ", "8 * encP s + encV z")))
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


def leading4():
    """Tables for PrivateForecast/AppBLeading4Data.lean (exact simplex, scripts/appb_exact.py)."""
    from appb_exact import certificates3
    c = certificates3(4)
    V = [bits(k, 4) for k in range(16)]
    P = [(V[k % 16], V[k // 16]) for k in range(256)]
    out = []
    out.append(table("qCd", "The coupling on the diagonal: `γ(θ, s, (u, u))`.",
                     [[c["Cd"][th, s, u] for s in P for u in V] for th in V],
                     ("(θ : Vec) (s : Prof) (u : Vec)", "encV θ", "16 * encP s + encV u")))
    out.append(table("qg", "The private kernels `g_i(z | r)`.",
                     [[c["g"][i, r, z] for z in V] for i in range(2) for r in V],
                     ("(i : Fin 2) (r z : Vec)", "16 * i.val + encV r", "encV z")))
    out.append(table("qF", "The dual tests `F_i(θ, s, z)`.",
                     [[c["F"][i, th, s, z] for s in P for z in V] for i in range(2) for th in V],
                     ("(i : Fin 2) (θ : Vec) (s : Prof) (z : Vec)",
                      "16 * i.val + encV θ", "16 * encP s + encV z")))
    out.append(table("qphi", "The dual potential `φ(θ, s)`.",
                     [[c["phi"][th, s] for s in P] for th in V],
                     ("(θ : Vec) (s : Prof)", "encV θ", "encP s")))
    out.append(table("qpsid", "The dual potential on the diagonal: `ψ(θ, (u, u))`.",
                     [[c["psid"][th, u] for u in V] for th in V],
                     ("(θ : Vec) (u : Vec)", "encV θ", "encV u")))
    out.append(table("qkap", "The kernel bounds `κ_i(r)`.",
                     [[c["kap"][i, r] for r in V] for i in range(2)],
                     ("(i : Fin 2) (r : Vec)", "i.val", "encV r")))
    return "\n\n".join(out) + "\n\n" + leading4_checks(c)


def leading4_checks(cert):
    """The chunked finite checks of PrivateForecast/AppBLeading4Data.lean."""
    import appb_exact
    D = appb_exact.leading(4)
    mu = D["mu"]
    V = [bits(k, 4) for k in range(16)]
    P = [(V[k % 16], V[k // 16]) for k in range(256)]
    Cd, g, R = cert["Cd"], cert["g"], cert["V"]
    E = {}
    for i in range(2):
        for k, th in enumerate(V):
            E[i, k] = sum(abs(Cd[th, s, z] - g[i, s[i], z] * mu[th, s]) for s in P for z in V)
    assert sum(E.values()) == 4 * R  # two players, each (sum)/2 = R
    for i in range(2):
        assert sum(E[i, k] for k in range(16)) / 2 == R
    out = []
    o = out.append
    o("/-- The state with binary code `k`. -/")
    o("def vecOf (k : Fin 16) : Vec := fun j ↦ Nat.testBit k.val j.val")
    o("")
    o("theorem vecOf_surj : ∀ θ : Vec, ∃ k : Fin 16, vecOf k = θ := by decide +kernel")
    o("")
    o("theorem vecOf_bij : Function.Bijective vecOf := by decide +kernel")
    o("")
    o("theorem sum_vec (f : Vec → ℚ) : ∑ θ, f θ = ∑ k : Fin 16, f (vecOf k) :=")
    o("  (Fintype.sum_bijective vecOf vecOf_bij (fun k ↦ f (vecOf k)) f (fun _ ↦ rfl)).symm")
    o("")
    vals = ", ".join(f"{E[i, k].numerator}/{E[i, k].denominator}" for i in range(2) for k in range(16))
    o("/-- Partial simulation errors `∑_{s, z} |γ(θ, s, z) - g_i(z | s_i) μ(θ, s)|`, one per player")
    o("and state (`16 i + k`). -/")
    o(f"def qerrTab : List ℚ := [{vals}]")
    o("")
    o("/-! ### Chunks, one declaration each to bound the kernel's working memory -/")
    o("")
    for k in range(16):
        o(f"theorem qCd_nonneg_{k} : ∀ s u, 0 ≤ qCd (vecOf {k}) s u := by decide +kernel")
        o(f"theorem qCd_left_{k} : ∀ s, ∑ u, qCd (vecOf {k}) s u = qmu (vecOf {k}) s := by decide +kernel")
        o(f"theorem qCd_right_{k} : ∀ u, ∑ s, qCd (vecOf {k}) s u = qnud (vecOf {k}) u := by decide +kernel")
        o(f"theorem q_pointwise_{k} : ∀ s u, qphi (vecOf {k}) s + qpsid (vecOf {k}) u ≤")
        o(f"    qF 0 (vecOf {k}) s u + qF 1 (vecOf {k}) s u := by decide +kernel")
        for i in range(2):
            o(f"theorem qF_bounds_{i}_{k} : ∀ s z, 0 ≤ qF {i} (vecOf {k}) s z ∧ qF {i} (vecOf {k}) s z ≤ 1 / 2 := by")
            o("  decide +kernel")
            o(f"theorem q_err_{i}_{k} : ∑ s, ∑ z, |qCd (vecOf {k}) s z - qg {i} (s {i}) z * qmu (vecOf {k}) s| =")
            o(f"    qerrTab.getD {16 * i + k} 0 := by decide +kernel")
    for i in range(2):
        for r in range(16):
            for z in range(16):
                o(f"theorem q_kernel_{i}_{r}_{z} : ∑ θ, ∑ s : Prof, (if s {i} = vecOf {r} then qF {i} θ s (vecOf {z}) * qmu θ s else 0) ≤")
                o(f"    qkap {i} (vecOf {r}) := by decide +kernel")
    o("")
    o("/-! ### Assembled checks -/")
    o("")
    def byk(name):
        return ", ".join(f"{name}_{k}" for k in range(16))
    for nm, stmt in [("qCd_nonneg", "∀ θ s u, 0 ≤ qCd θ s u"),
                     ("qCd_left", "∀ θ s, ∑ u, qCd θ s u = qmu θ s"),
                     ("qCd_right", "∀ θ u, ∑ s, qCd θ s u = qnud θ u"),
                     ("q_pointwise", "∀ θ s u, qphi θ s + qpsid θ u ≤ qF 0 θ s u + qF 1 θ s u")]:
        o(f"theorem {nm} : {stmt} := by")
        o("  intro θ")
        o("  obtain ⟨k, rfl⟩ := vecOf_surj θ")
        o("  fin_cases k")
        o(f"  exacts [{byk(nm)}]")
        o("")
    o("theorem qF_bounds : ∀ i θ s z, 0 ≤ qF i θ s z ∧ qF i θ s z ≤ 1 / 2 := by")
    o("  intro i θ")
    o("  obtain ⟨k, rfl⟩ := vecOf_surj θ")
    o("  fin_cases i <;> fin_cases k")
    o(f"  exacts [{', '.join(f'qF_bounds_{i}_{k}' for i in range(2) for k in range(16))}]")
    o("")
    o("theorem qg_nonneg : ∀ i r z, 0 ≤ qg i r z := by decide +kernel")
    o("theorem qg_sum : ∀ i r, ∑ z, qg i r z = 1 := by decide +kernel")
    o("theorem qphi_nonpos : ∀ θ s, qphi θ s ≤ 0 := by decide +kernel")
    o("")
    o("theorem qerrTab_sum : ∀ i : Fin 2, (∑ k : Fin 16, qerrTab.getD (16 * i.val + k.val) 0) / 2 =")
    o(f"    {R.numerator} / {R.denominator} := by decide +kernel")
    o("")
    o(f"theorem q_err : ∀ i : Fin 2, (∑ θ, ∑ s, ∑ z, |qCd θ s z - qg i (s i) z * qmu θ s|) / 2 =")
    o(f"    {R.numerator} / {R.denominator} := by")
    o("  intro i")
    o("  rw [sum_vec, ← qerrTab_sum i]")
    o("  congr 1")
    o("  refine Finset.sum_congr rfl fun k _ ↦ ?_")
    o("  fin_cases i <;> fin_cases k")
    o(f"  exacts [{', '.join(f'q_err_{i}_{k}' for i in range(2) for k in range(16))}]")
    o("")
    o("theorem q_kernel : ∀ i r z,")
    o("    ∑ θ, ∑ s : Prof, (if s i = r then qF i θ s z * qmu θ s else 0) ≤ qkap i r := by")
    o("  intro i r z")
    o("  obtain ⟨kr, rfl⟩ := vecOf_surj r")
    o("  obtain ⟨kz, rfl⟩ := vecOf_surj z")
    o("  fin_cases i <;> fin_cases kr <;> fin_cases kz")
    names = [f"q_kernel_{i}_{r}_{z}" for i in range(2) for r in range(16) for z in range(16)]
    o("  exacts [" + ",\n    ".join(", ".join(names[j:j + 6]) for j in range(0, len(names), 6)) + "]")
    o("")
    o(f"theorem q_value : ∑ θ, ∑ s, qphi θ s * qmu θ s + ∑ θ, ∑ u, qpsid θ u * qnud θ u -")
    o(f"    ∑ i, ∑ r, qkap i r = {R.numerator} / {R.denominator} := by decide +kernel")
    return "\n".join(out)


if __name__ == "__main__":
    print({"five": five, "leading2": leading2, "leading3": leading3,
           "leading4": leading4}[sys.argv[1]]())
