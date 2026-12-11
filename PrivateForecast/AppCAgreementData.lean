module

public import PrivateForecast.AppBCertificate
public import PrivateForecast.AppCAgreement

/-!
# The agreement example: certificate data for `R = 3/40`

Data and finite checks for `PrivateForecast/AppCAgreementCost.lean`. The structures are
`Agreement.source` and `Agreement.target` (every signal is a pair of booleans; see
`PrivateForecast/AppCAgreement.lean`).

* Upper bound: an explicit coupling (`qC`) and private kernels (`qg`) with simulation error
  exactly `3/40` for both players.
* Lower bound: an LP dual certificate (weights `qw = (1/5, 4/5)`, tests `qF`, potentials
  `qphi`, `qpsi`, kernel bounds `qkap`) of value `3/40`.

The tables were computed by `scripts/appc_agreement_gen.py` (an LP solved in floating point,
then made exact with rationals and re-checked with fractions). All finite conditions are
verified in `ℚ` by kernel evaluation (`decide +kernel`); no floating-point value is used.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace PrivateForecast
namespace Agreement

/-- Binary code of a signal. -/
def encS (p : Sig) : ℕ := p.1.toNat + 2 * p.2.toNat

/-- Code of a profile. -/
def encP (s : Prof) : ℕ := encS (s 0) + 4 * encS (s 1)

/-- The coupling `γ(θ, s, t)`. -/
def qCData : List ℕ := [
  347904737280,
  0,
  0,
  29687870914560,
  498062089990162022400,
  0,
  0,
  42501298345827159244800,
  46730671726814610801651110665912320,
  0,
  0,
  7975367974709594407118982624281886720,
  109038234029231380199140461568327680,
  0,
  0,
  5316911983139663491615231539706593280,
  12885360640,
  0,
  0,
  9895956971520,
  109038234029231546219837086299586560,
  0,
  0,
  83741363734449827496834882278082478080,
  31153781151209353152808525876101120,
  0,
  0,
  23926103924128783221356947872845660160,
  327114702087694140597421384704983040,
  0,
  0,
  251224091203349099978819623453426974720]
def qC (θ : Bool) (s t : Prof) : ℚ := lookQ qCData 8 0 1280 (16 * θ.toNat + encP s) (encP t)

/-- The private kernels `g_i(z | r)`. -/
def qgData : List ℕ := [
  1795,
  10,
  10,
  28720,
  55,
  29440,
  9985,
  28720]
def qg (i : Fin 2) (r z : Sig) : ℚ := lookQ qgData 4 0 10 (4 * i.val + encS r) (encS z)

/-- The dual tests `F_i(θ, s, z)`. -/
def qFData : List ℕ := [
  33816576,
  0,
  0,
  57065472,
  3483,
  0,
  0,
  3483,
  3483,
  0,
  0,
  3483,
  0,
  0,
  0,
  0,
  3483,
  0,
  0,
  0,
  3483,
  0,
  0,
  3483,
  3483,
  0,
  0,
  3483,
  57065472,
  0,
  0,
  31703040,
  82576,
  0,
  0,
  0,
  891756,
  0,
  0,
  891756,
  891756,
  0,
  0,
  891756,
  1337580,
  0,
  0,
  1337580,
  227384064,
  0,
  0,
  227829888,
  227384064,
  0,
  0,
  227384064,
  227384064,
  0,
  0,
  227384064,
  25363968,
  0,
  0,
  25165824]
def qF (i : Fin 2) (θ : Bool) (s : Prof) (z : Sig) : ℚ := lookQ qFData 7 0 135 (32 * i.val + 16 * θ.toNat + encP s) (encS z)

/-- The dual potential `φ(θ, s)`. -/
def qphiData : List ℕ := [
  143556632134836848874895470616337448992,
  127965564176357622152007992673757906353]
def qphi (θ : Bool) (s : Prof) : ℚ := lookQ qphiData 8 108 135 (θ.toNat) (encP s)

/-- The dual potential `ψ(θ, t)`. -/
def qpsiData : List ℕ := [
  28924568616524606622070193330,
  45270471788961381933719224320]
def qpsi (θ : Bool) (t : Prof) : ℚ := lookQ qpsiData 6 23 45 (θ.toNat) (encP t)

/-- The kernel bounds `κ_i(r)`. -/
def qkapData : List ℕ := [
  6291481,
  4394000]
def qkap (i : Fin 2) (r : Sig) : ℚ := lookQ qkapData 6 0 640 (i.val) (encS r)

/-- The player weights `w_i`. -/
def qwData : List ℕ := [
  33]
def qw (i : Fin 2) : ℚ := lookQ qwData 3 0 5 (0) (i.val)

/-- Accuracy `3/4`, over `ℚ`. -/
def qacc (θ b : Bool) : ℚ := if b = θ then 3 / 4 else 1 / 4

/-- The source weight over `ℚ`. -/
def qmu (θ : Bool) (s : Prof) : ℚ :=
  1 / 2 * ((if (s 0).2 = (s 0).1 then qacc θ (s 0).1 else 0) *
    (qacc θ (s 1).1 * qacc θ (s 1).2))

/-- The target weight over `ℚ`. -/
def qnu (θ : Bool) (t : Prof) : ℚ :=
  1 / 2 * (qacc θ (t 0).1 * ((if (t 0).2 = agree (t 1) then 1 else 0) *
    (qacc θ (t 1).1 * qacc θ (t 1).2)))

/-! ## Finite checks, by kernel evaluation -/

theorem qC_nonneg : ∀ θ s t, 0 ≤ qC θ s t := by decide +kernel
theorem qC_left : ∀ θ s, ∑ t, qC θ s t = qmu θ s := by decide +kernel
theorem qC_right : ∀ θ t, ∑ s, qC θ s t = qnu θ t := by decide +kernel
theorem qg_nonneg : ∀ i r z, 0 ≤ qg i r z := by decide +kernel
theorem qg_sum : ∀ i r, ∑ z, qg i r z = 1 := by decide +kernel
theorem q_err : ∀ i : Fin 2, (∑ θ, ∑ s : Prof, ∑ z : Sig,
    |(∑ t : Prof, if t i = z then qC θ s t else 0) - qg i (s i) z * qmu θ s|) / 2 =
      3 / 40 := by decide +kernel
theorem qw_nonneg : ∀ i, 0 ≤ qw i := by decide +kernel
theorem qw_sum : ∑ i, qw i = 1 := by decide +kernel
theorem qF_bounds : ∀ i θ s z, 0 ≤ qF i θ s z ∧ qF i θ s z ≤ qw i := by decide +kernel
theorem q_pointwise : ∀ θ s t, qphi θ s + qpsi θ t ≤ ∑ i, qF i θ s (t i) := by decide +kernel
theorem q_kernel : ∀ i r z,
    ∑ θ, ∑ s : Prof, (if s i = r then qF i θ s z * qmu θ s else 0) ≤ qkap i r := by
  decide +kernel
theorem q_value : ∑ θ, ∑ s, qphi θ s * qmu θ s + ∑ θ, ∑ t, qpsi θ t * qnu θ t -
    ∑ i, ∑ r, qkap i r = 3 / 40 := by decide +kernel

end Agreement
end PrivateForecast
