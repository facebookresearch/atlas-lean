/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Construction

@[expose] public section

/-! # Monopoly prices and maximizing quantiles

For a continuous concave revenue curve `r` with `r(0) ≥ 0` and `r(1) ≥ 0`, the revenue of a
price `p` is `p S(p)` with `S(p) = Pr[value ≥ p]`. Then (`isMonopoly_iff`):

`v` maximizes `p ↦ p S(p)`  ↔  `S(v)` maximizes `r` on `[0, 1]` and `r(S(v)) = v S(v)`.

Neither right-hand clause can be dropped: for the point mass at `1` (`r(q) = q`), the quantile
`1` maximizes `r` and every price `v ≤ 1` sells with probability `1`, but `r(1) = 1 ≠ 1/2` so
`v = 1/2` is not a monopoly price; conversely, for `r(q) = q(1 - q)` at `v = 3/4`, `S(3/4) = 1/4`
satisfies `r(1/4) = (3/4)(1/4) = 3/16` while `r(1/2) = 1/4 > 3/16`, so `3/4` is not a monopoly
price. Monopoly prices need not be unique either: on a flat maximal piece of `r`, as for
`r(q) = min(2q, 1)`, every price in `[1, 2]` earns the maximal revenue `1` (Jin, Lu, Qi, Tang and
Xiao break ties by the largest price). All three cases are checked in the tests.

Two kinds of price interval are distinct here. A constant piece of the price map `q ↦ r(q)/q`
is an atom of the value law (as at the top of a triangular law) and is allowed. A gap in the
support (an interval of prices with zero mass inside the support) cannot occur for continuous
`r`, because `q ↦ r(q)/q` is then continuous on `(0, 1]`.

`curve_max_of_odds` specializes to the curve of convex odds: if `v ∈ (0, ū]` maximizes
`p/(1 + Y(p))` on `(0, ū)`, and additionally `Tendsto Y (𝓝[<] ū) (𝓝 (Y ū))` when `v = ū` (an
arbitrary value assigned to `Y(ū)` does not give the top atom), then `q̄ = 1/(1 + Y(v))` maximizes
the curve, `r(q̄) = v q̄`, and `q̄ ∈ [0, 1]`.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.OddsCurve

open RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- The product `p * sellQuantile r p`. For a curve `r` that is continuous and concave on `[0, 1]`
with `0 ≤ r 0`, `sellQuantile r p = (valueLaw r).real (Ici p)`, so `revenue r p` equals the
expected posted-price revenue `p * Pr[value ≥ p]` against `valueLaw r`. Without concavity,
`p * sellQuantile r p` can differ from `p * (valueLaw r).real (Ici p)` (see the tests). -/
noncomputable def revenue (r : ℝ → ℝ) (p : ℝ) : ℝ := p * sellQuantile r p

lemma curve_nonneg_of_concave (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ r x := by
  have := hr.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x) hx.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at this
  nlinarith [hx.1, hx.2]

/-- For a curve `r` continuous on `[0, 1]` with `0 ≤ r 0`, `revenue r p ≤ r (sellQuantile r p)`
for every real price `p`. -/
lemma revenue_le (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) (p : ℝ) :
    revenue r p ≤ r (sellQuantile r p) := (sellQuantile_mem hc h0 p).2

/-- For `q ∈ (0, 1]` with `r(q) ≥ 0`, let `p = r(q)/q`. Then `r(q) ≤ p * sellQuantile r p`.
This comparison is with the selling-quantile formula, without a concavity assumption. If `r` is
continuous and concave on `[0, 1]` with `r(0) ≥ 0`, the product is the expected receipt of price
`p` against `valueLaw r`. For the point mass at `1` and `q = 1/2`, the inequality is strict. -/
lemma le_revenue {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) (hrq : 0 ≤ r q) : r q ≤ revenue r (r q / q) := by
  have hmem : q ∈ sellSet r (r q / q) := ⟨⟨hq.1.le, hq.2⟩, by rw [div_mul_cancel₀ _ hq.1.ne']⟩
  have hle : q ≤ sellQuantile r (r q / q) := le_csSup (bddAbove_sellSet _) hmem
  calc r q = r q / q * q := by rw [div_mul_cancel₀ _ hq.1.ne']
    _ ≤ r q / q * sellQuantile r (r q / q) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hrq hq.1.le)

/-- **Monopoly price characterization.** For a continuous concave revenue curve `r` on `[0, 1]`
with `0 ≤ r 0` and `0 ≤ r 1`, a real price `v` maximizes `p ↦ revenue r p` over all real prices `p`
iff `sellQuantile r v` maximizes `r` on `[0, 1]` and `r (sellQuantile r v) = v * sellQuantile r v`.

Not proved by this theorem itself (verified by concrete examples in the tests): neither right-hand
clause alone suffices — for `r(q) = q` at `v = 1/2`, `sellQuantile r (1/2) = 1` maximizes `r`
while `r(1) = 1 ≠ 1/2`; for `r(q) = q * (1 - q)` at `v = 3/4`, `sellQuantile r (3/4) = 1/4`
satisfies `r(1/4) = 3/16 = (3/4) * (1/4)` while `r(1/2) = 1/4 > 3/16` — and maximizing prices need
not be unique (`r(q) = min (2 * q) 1` earns `1` at every `v ∈ [1, 2]`). -/
theorem isMonopoly_iff (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1) (v : ℝ) :
    (∀ p, revenue r p ≤ revenue r v) ↔
      (∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v)) ∧
        r (sellQuantile r v) = v * sellQuantile r v := by
  set s := sellQuantile r v
  have hs := sellQuantile_mem hc h0 v
  constructor
  · intro hmax
    -- every positive quantile is dominated by `R(v)`
    have hpos : ∀ x ∈ Ioc (0 : ℝ) 1, r x ≤ revenue r v := fun x hx =>
      (le_revenue hx (curve_nonneg_of_concave hr h0 h1 ⟨hx.1.le, hx.2⟩)).trans (hmax _)
    -- and so is `0`, by continuity
    have hzero : r 0 ≤ revenue r v := by
      have ht : Tendsto r (𝓝[Ioc 0 1] 0) (𝓝 (r 0)) :=
        ((hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self)
      have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
      exact le_of_tendsto ht (eventually_nhdsWithin_of_forall hpos)
    have hall : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ revenue r v := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with h' | h'
      · rw [← h']; exact hzero
      · exact hpos x ⟨h', hx.2⟩
    have heq : r s = v * s := le_antisymm (hall s hs.1) (revenue_le hc h0 v)
    exact ⟨fun x hx => (hall x hx).trans (le_of_eq heq.symm), heq⟩
  · rintro ⟨hmax, heq⟩ p
    calc revenue r p ≤ r (sellQuantile r p) := revenue_le hc h0 p
      _ ≤ r s := hmax _ (sellQuantile_mem hc h0 p).1
      _ = revenue r v := heq

/-! ### For the curve of convex odds -/

namespace OddsData

variable {u : ℝ} {Y : ℝ → ℝ} (h : OddsData u Y)
include h

/-- **Monopoly price in odds coordinates.** Under `OddsData u Y` (`0 < u`, `Y` nonnegative,
nondecreasing and convex on `(0, u)`, with `Y(p) → 0` as `p → 0⁺`), suppose `0 < v ≤ u`,
`p / (1 + Y p) ≤ v / (1 + Y v)` for every `0 < p < u`, and `Y` tends to `Y u` from the left
if `v = u`. Then
`1 / (1 + Y v) ∈ Icc 0 1`, `1 / (1 + Y v)` maximizes `curveOfOdds u Y` on `[0, 1]`, and
`curveOfOdds u Y (1 / (1 + Y v)) = v * (1 / (1 + Y v))`. -/
theorem curve_max_of_odds {v : ℝ} (hv : v ∈ Ioc 0 u)
    (hmax : ∀ p ∈ Ioo 0 u, p / (1 + Y p) ≤ v / (1 + Y v))
    (hlim : v = u → Tendsto Y (𝓝[<] u) (𝓝 (Y u))) :
    1 / (1 + Y v) ∈ Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, curveOfOdds u Y x ≤ curveOfOdds u Y (1 / (1 + Y v))) ∧
      curveOfOdds u Y (1 / (1 + Y v)) = v * (1 / (1 + Y v)) := by
  have hc := h.continuousOn_curve
  have hr := h.concaveOn_curve
  have h0 : 0 ≤ curveOfOdds u Y 0 := h.curve_zero.ge
  have h1 := h.curve_one_nonneg
  -- the selling quantile of `v`
  have hSv : sellQuantile (curveOfOdds u Y) v = 1 / (1 + Y v) := by
    rcases eq_or_lt_of_le hv.2 with hvu | hvu
    · subst hvu; exact h.sellQuantile_curve_top_of_tendsto (hlim rfl)
    · exact h.sellQuantile_curve ⟨hv.1, hvu⟩
  have hSv' := sellQuantile_mem hc h0 v
  rw [hSv] at hSv'
  -- `v` maximizes the revenue over all prices
  have hRv : revenue (curveOfOdds u Y) v = v / (1 + Y v) := by
    rw [revenue, hSv, mul_one_div]
  have hRv0 : 0 ≤ revenue (curveOfOdds u Y) v := by
    rw [revenue, hSv]; exact mul_nonneg hv.1.le hSv'.1.1
  have hin : ∀ p ∈ Ioo 0 u, revenue (curveOfOdds u Y) p ≤ revenue (curveOfOdds u Y) v := by
    intro p hp
    rw [hRv, revenue, h.sellQuantile_curve hp, mul_one_div]
    exact hmax p hp
  have hall : ∀ p, revenue (curveOfOdds u Y) p ≤ revenue (curveOfOdds u Y) v := by
    intro p
    rcases le_or_gt p 0 with hp0 | hp0
    · rw [revenue, h.sellQuantile_curve_of_nonpos hp0, mul_one]; linarith
    rcases lt_trichotomy p u with hpu | hpu | hpu
    · exact hin p ⟨hp0, hpu⟩
    · -- at the top: `ū S(ū) ≤ p' S(p')` in the limit `p' → ū⁻`
      subst hpu
      have hle : ∀ p' ∈ Ioo 0 p, p' * sellQuantile (curveOfOdds p Y) p ≤
          revenue (curveOfOdds p Y) v := fun p' hp' =>
        le_trans (mul_le_mul_of_nonneg_left (sellQuantile_antitone hc h0 hp'.2.le) hp'.1.le)
          (hin p' hp')
      have ht : Tendsto (fun p' => p' * sellQuantile (curveOfOdds p Y) p) (𝓝[<] p)
          (𝓝 (p * sellQuantile (curveOfOdds p Y) p)) :=
        ((continuous_id.mul continuous_const).tendsto p).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hp0] with p' hp'
      exact hle p' hp'
    · rw [revenue, h.sellQuantile_curve_of_lt hpu, mul_zero]; exact hRv0
  obtain ⟨hmx, heq⟩ := (isMonopoly_iff hr hc h0 h1 v).1 hall
  rw [hSv] at hmx heq
  exact ⟨hSv'.1, hmx, heq⟩

end OddsData

end MathlibExt.GameTheory.MechanismDesign.OddsCurve
