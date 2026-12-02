module

public import PrivateForecast.Corollaries
public import PrivateForecast.LeadingCompat

/-!
# Example 3.5: `lim R_n = 1/2`

Each firm is compatible alone but the pair is not, so `𝒞 = {∅, {1}, {2}}`, `β = 1/2` and the
two-player corollary gives `R_n → 1/2`. Together with `cost_leading` (`R_1 = 3/28`) this checks
both values stated in Example 3.5.
-/

@[expose] public section


open scoped Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

/-- The limit `L = 1/2` in Example 3.5. -/
theorem limitValue_leading : limitValue privateForecasts commonForecast = 1 / 2 := by
  unfold limitValue
  rw [coverValue_eq_half_of_card_two (Fintype.card_fin 2) compatible_leading_singleton
    not_compatible_leading_pair]
  norm_num

/-- **Example 3.5.** `R_n → 1/2` for private versus common forecasts. -/
theorem tendsto_marketCost_leading :
    Tendsto (marketCost privateForecasts commonForecast) atTop (𝓝 (1 / 2)) :=
  two_player_limit_half privateForecasts commonForecast (Fintype.card_fin 2) same_prior
    compatible_leading_singleton not_compatible_leading_pair

end PrivateForecast
end
