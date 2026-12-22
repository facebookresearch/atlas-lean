/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PricedWardropEfficiency
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Oligopoly pricing on parallel links

Profit-maximizing providers own disjoint sets of parallel links and set per-unit prices on them;
users route by a priced Wardrop equilibrium with reservation utility (`IsPricedWardrop`). At an
oligopoly equilibrium (`IsOligopolyEquilibrium`), with convex, nondecreasing, differentiable
latencies vanishing at zero flow and the source's Assumption 4.1, the social surplus is at least
five sixths of that of every feasible flow, and the bound is attained for every number of links
(`oligopoly_pricedSocialSurplus_five_sixths`).

## Main results

* `oligopoly_pricedSocialSurplus_five_sixths`: the theorem.

## Implementation notes

* A provider's profit is the payments on its links (`oligopolyProfit`). An oligopoly equilibrium
  is a priced Wardrop equilibrium `x` at prices `p` such that no provider earns more at any priced
  Wardrop equilibrium after changing the prices of its own links, the other prices staying fixed.
* Write `a i = ℓ i (x i)`, `b i = ℓ i' (x i)`, `L` for the common cost of the used links
  (`IsPricedWardrop.exists_level`) and `μ i = L - a i - x i b i` for the markup of link `i` over
  its Pigovian price. The facts about the markups below are the source's: that every link is used
  is its Lemma 4.2, and the bounds on the markups are the halves of its Proposition 4.4, (16)–(18),
  that the proof needs, which the source proves from the KKT conditions of each provider's problem
  (its Appendix E). Here they are derived by explicit deviations. The source then bounds the
  surplus through finite-dimensional relaxations; the per-link quadratic bound below, along the
  lines of the page's proof sketch, is derived here.
  - Each property of the markups comes from a deviation whose priced Wardrop equilibrium is built
    explicitly (`isPricedWardrop_of_level`): moving a little flow onto a link from the outside
    option or from another provider's link of zero latency, away from it to the outside option or
    to the other links, between two links of one provider, and a provider-wide price cut by `θ`
    that lowers the common cost to `L - θ` and draws flow from each other provider's link `j` at
    rate about `1 / b j` (found with the intermediate value theorem and bounded with the
    latencies' tangents and chords). Hence every link is used, the markups are nonnegative and
    equal on the links of each provider, and those of provider `s`, with flow `X_s`, are at most
    `X_s / ∑_{owner j ≠ s} 1 / b j`; Assumption 4.1 rules out an unused link beside a used one of
    zero latency.
  - Convexity bounds the surplus of every feasible flow `y` by that of `x` plus
    `∑ i ((R - L + μ i) (y i - x i) - b i (y i - x i) ^ 2)` (`mul_sub_le_quadratic`). Subtracting
    the largest markup `ν` times the total flow change, each link `j` of another provider than the
    one with markup `ν` adds at most `(ν - μ j) ^ 2 / (4 b j)`, the markup bound gives
    `ν ^ 2 ∑_j 1 / b j ≤ ν X_s`, and with `five_mul_sq_le` the total is at most a fifth of the
    surplus of `x`.
* The tight instances are those of the source's Example 5.2 (`tightLatency`, `tightPrice`,
  `tightFlow`): every deviation of a provider is bounded through the conditions of a priced
  Wardrop equilibrium alone.

Public helpers: `nonneg_of_monotoneOn`, `mul_le_mul_of_convexOn`, `oligopolyProfit`,
`IsOligopolyEquilibrium`, `IsPricedWardrop.exists_level`, `isPricedWardrop_of_level`,
`sum_update_eq`, `exists_pos_forall_le`, `mul_sub_le_quadratic`, `five_mul_sq_le`,
`five_mul_pricedSocialSurplus_le_six_mul`, `tightLatency`, `tightPrice`, `tightFlow`, their
lemmas, and `tight_isOligopolyEquilibrium`. The tangent-line and derivative facts come from main's
`ConvexOn.add_fderiv_sub_le` and Mathlib's `HasDerivWithinAt.nonneg_of_monotoneOn`.

## References

* D. Acemoglu and A. Ozdaglar, *Competition and efficiency in congested markets*, Mathematics of
  Operations Research 32(1) (2007), 1–31.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting

open Finset Set Filter Topology

/-! ### Convex latencies -/

section Latency

variable {f : ℝ → ℝ}

-- A nondecreasing latency vanishing at zero flow is nonnegative.
theorem nonneg_of_monotoneOn (hm : MonotoneOn f (Set.Ici 0)) (h0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  rw [← h0]
  exact hm self_mem_Ici ht ht

-- A convex latency vanishing at zero flow is at most its flow times its derivative (the tangent
-- line at `x`, main's `ConvexOn.add_fderiv_sub_le`, at zero flow).
private theorem le_mul_deriv (hconv : ConvexOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0) {x : ℝ}
    (hx : 0 ≤ x) (hd : DifferentiableAt ℝ f x) : f x ≤ x * deriv f x := by
  have h := hconv.add_fderiv_sub_le (Set.mem_Ici.2 hx) (Set.mem_Ici.2 le_rfl) hd
  rw [hd.hasDerivAt.hasFDerivAt.fderiv, h0] at h
  have h' : f x + deriv f x * (0 - x) ≤ 0 := by simpa [mul_comm] using h
  linarith

-- Near a point, a differentiable latency is within `η |h|` of its tangent line.
private theorem exists_abs_sub_le {x : ℝ} (hd : DifferentiableAt ℝ f x) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ h : ℝ, |h| < δ → |f (x + h) - f x - deriv f x * h| ≤ η * |h| := by
  have h2 := (hasDerivAt_iff_isLittleO.1 hd.hasDerivAt).def hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have := hball (y := x + h) (by simpa [Real.dist_eq] using hh)
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using this

-- Below a positive flow `x`, a convex latency vanishing at zero lies below its chord from zero
-- (Mathlib's `ConvexOn.secant_mono`).
theorem mul_le_mul_of_convexOn (hconv : ConvexOn ℝ (Set.Ici 0) f) (h0 : f 0 = 0) {x t : ℝ}
    (hx : 0 < x) (ht : 0 ≤ t) (htx : t ≤ x) : f t * x ≤ t * f x := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [h0]
  have h := hconv.secant_mono (a := 0) (x := t) (y := x) (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 ht'.le) (Set.mem_Ici.2 hx.le) ht'.ne' hx.ne' htx
  simp only [h0, sub_zero] at h
  rw [div_le_div_iff₀ ht' hx] at h
  linarith

-- Just above a point, a differentiable latency rises at most at its derivative plus `ε`.
private theorem exists_sub_le_mul {x : ℝ} (hd : DifferentiableAt ℝ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 < h → h ≤ δ → f (x + h) - f x ≤ (deriv f x + ε) * h := by
  obtain ⟨δ, hδ, hb⟩ := exists_abs_sub_le hd hε
  refine ⟨δ / 2, by positivity, fun h hh hhδ => ?_⟩
  have := hb h (by rw [abs_of_pos hh]; linarith)
  rw [abs_of_pos hh] at this
  have := (abs_le.1 this).2
  nlinarith

-- Just below a point, a differentiable latency falls at least at its derivative minus `ε`.
private theorem exists_mul_le_sub {x : ℝ} (hd : DifferentiableAt ℝ f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 < h → h ≤ δ → (deriv f x - ε) * h ≤ f x - f (x - h) := by
  obtain ⟨δ, hδ, hb⟩ := exists_abs_sub_le hd hε
  refine ⟨δ / 2, by positivity, fun h hh hhδ => ?_⟩
  have := hb (-h) (by rw [abs_neg, abs_of_pos hh]; linarith)
  rw [abs_neg, abs_of_pos hh, ← sub_eq_add_neg] at this
  have := (abs_le.1 this).2
  nlinarith

end Latency

/-! ### Oligopoly equilibria -/

section Model

variable {ι σ : Type*} [Fintype ι]

-- The profit of provider `s`: the payments `x i * p i` on the links `i` it owns.
@[nolint docBlame]
noncomputable def oligopolyProfit [DecidableEq σ] (owner : ι → σ) (s : σ) (p x : ι → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => owner i = s), x i * p i

-- A (pure-strategy) oligopoly equilibrium, as in Acemoglu–Ozdaglar's Definition 4.1: the flows
-- `x` form a priced Wardrop equilibrium at the prices `p`, and no provider `s` earns more at any
-- priced Wardrop equilibrium `x'` after changing the prices of its own links, the other prices
-- staying fixed (a price change outside `[0, ∞)` admits no priced Wardrop equilibrium).
@[nolint docBlame]
def IsOligopolyEquilibrium [DecidableEq σ] (owner : ι → σ) (ℓ : ι → ℝ → ℝ) (d R : ℝ)
    (p x : ι → ℝ) : Prop :=
  IsPricedWardrop ℓ p d R x ∧
    ∀ (s : σ) (q x' : ι → ℝ), (∀ i, owner i ≠ s → q i = p i) → IsPricedWardrop ℓ q d R x' →
      oligopolyProfit owner s q x' ≤ oligopolyProfit owner s p x

-- At a priced Wardrop equilibrium, the used links share a cost `L ≤ R`, every link costs at
-- least `L`, and all demand is served when `L < R`.
theorem IsPricedWardrop.exists_level {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ} {x : ι → ℝ}
    (h : IsPricedWardrop ℓ p d R x) :
    ∃ L, (∀ i, 0 < x i → ℓ i (x i) + p i = L) ∧ (∀ i, L ≤ ℓ i (x i) + p i) ∧ L ≤ R ∧
      (L < R → ∑ i, x i = d) := by
  obtain ⟨-, -, -, -, -, hused, hfull⟩ := isPricedWardrop_iff.1 h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨R, fun i => isEmptyElim i, fun i => isEmptyElim i, le_rfl, fun h => absurd h
      (lt_irrefl R)⟩
  set m := univ.inf' univ_nonempty (fun j => ℓ j (x j) + p j)
  have hm : ∀ j, m ≤ ℓ j (x j) + p j := fun j => inf'_le _ (mem_univ j)
  refine ⟨min m R, fun i hi => ?_, fun i => (min_le_left _ _).trans (hm i), min_le_right _ _,
    fun hlt => ?_⟩
  · have hmi : ℓ i (x i) + p i = m := le_antisymm (le_inf' _ _ fun j _ => (hused i hi).1 j) (hm i)
    rw [min_eq_left (hmi ▸ (hused i hi).2), hmi]
  · obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun j => ℓ j (x j) + p j)
    have : m < R := by
      by_contra hc
      rw [min_eq_right (not_lt.1 hc)] at hlt
      exact lt_irrefl R hlt
    exact hfull ⟨j, hj ▸ this⟩

-- A converse: flows sharing a cost level `L ≤ R` with the stated properties form a priced
-- Wardrop equilibrium.
theorem isPricedWardrop_of_level {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ} {x : ι → ℝ} {L : ℝ}
    (hc : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) (hm : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0))
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ d)
    (hused : ∀ i, 0 < x i → ℓ i (x i) + p i = L) (hlev : ∀ i, L ≤ ℓ i (x i) + p i)
    (hLR : L ≤ R) (hfull : L < R → ∑ i, x i = d) : IsPricedWardrop ℓ p d R x :=
  isPricedWardrop_iff.2 ⟨hc, hm, hp, hx, hs,
    fun i hi => ⟨fun j => (hused i hi).trans_le (hlev j), (hused i hi).trans_le hLR⟩,
    fun ⟨j, hj⟩ => hfull ((hlev j).trans_lt hj)⟩

end Model

/-! ### Profitable deviations -/

section Gain

variable {f : ℝ → ℝ} {x L : ℝ}

-- With a positive markup `L - f x - x f'(x)` over the Pigovian price, a little more flow `h`
-- at the price `L - f (x + h)` earns more than `x` at the price `L - f x`.
private theorem exists_gain_up (hx : 0 ≤ x) (hd : DifferentiableAt ℝ f x) (hb : 0 ≤ deriv f x)
    (hμ : 0 < L - f x - x * deriv f x) {H : ℝ} (hH : 0 < H) :
    ∃ h, 0 < h ∧ h ≤ H ∧ f (x + h) ≤ L ∧ x * (L - f x) < (x + h) * (L - f (x + h)) := by
  set b := deriv f x
  set μ := L - f x - x * b
  obtain ⟨δ, hδ, hest⟩ := exists_sub_le_mul hd (ε := μ / (4 * (x + 1))) (by positivity)
  set h := min (min δ H) (min 1 (μ / (4 * (b + 1)))) with hh
  have h0 : 0 < h := by positivity
  have hδ' : h ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hH' : h ≤ H := (min_le_left _ _).trans (min_le_right _ _)
  have h1 : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hμb : h ≤ μ / (4 * (b + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hup := hest h h0 hδ'
  have hbh : b * h ≤ μ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hμb
    nlinarith
  have hεh : μ / (4 * (x + 1)) * (x + h) ≤ μ / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hεh' : μ / (4 * (x + 1)) * h ≤ μ / 4 := by
    have : μ / (4 * (x + 1)) * h ≤ μ / (4 * (x + 1)) * (x + h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨h, h0, hH', ?_, ?_⟩
  · nlinarith
  · have key : (x + h) * (L - f (x + h)) - x * (L - f x) =
        h * (L - f x) - (f (x + h) - f x) * (x + h) := by ring
    have hmul : (f (x + h) - f x) * (x + h) ≤ (b + μ / (4 * (x + 1))) * h * (x + h) :=
      mul_le_mul_of_nonneg_right hup (by linarith)
    have : h * (L - f x) - (b + μ / (4 * (x + 1))) * h * (x + h) =
        h * (μ - b * h - μ / (4 * (x + 1)) * (x + h)) := by ring
    have hpos : 0 < h * (μ - b * h - μ / (4 * (x + 1)) * (x + h)) :=
      mul_pos h0 (by linarith)
    linarith

-- With a negative markup and positive flow, a little less flow `h` at the price
-- `L - f (x - h)` earns more than `x` at the price `L - f x`, for every small `h`.
private theorem exists_gain_down (hx : 0 < x) (hd : DifferentiableAt ℝ f x) (hb : 0 ≤ deriv f x)
    (hμ : L - f x - x * deriv f x < 0) :
    ∃ H > 0, H < x ∧ ∀ h, 0 < h → h ≤ H → x * (L - f x) < (x - h) * (L - f (x - h)) := by
  set b := deriv f x
  set κ := x * b - (L - f x)
  have hκ : 0 < κ := by simp only [κ]; linarith
  obtain ⟨δ, hδ, hest⟩ := exists_mul_le_sub hd (ε := κ / (4 * (x + 1))) (by positivity)
  set H := min (min δ (x / 2)) (κ / (4 * (b + 1)))
  have hH0 : 0 < H := by positivity
  have hHδ : H ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hHx : H ≤ x / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hHκ : H ≤ κ / (4 * (b + 1)) := min_le_right _ _
  refine ⟨H, hH0, by linarith, fun h h0 hhH => ?_⟩
  have hdown := hest h h0 (hhH.trans hHδ)
  have hbh : b * h ≤ κ / 4 := by
    have := hhH.trans hHκ
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hεx : κ / (4 * (x + 1)) * (x - h) ≤ κ / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hxh : 0 < x - h := by linarith
  have key : (x - h) * (L - f (x - h)) - x * (L - f x) =
      (f x - f (x - h)) * (x - h) - h * (L - f x) := by ring
  have hmul : (b - κ / (4 * (x + 1))) * h * (x - h) ≤ (f x - f (x - h)) * (x - h) :=
    mul_le_mul_of_nonneg_right hdown hxh.le
  have : (b - κ / (4 * (x + 1))) * h * (x - h) - h * (L - f x) =
      h * (κ - b * h - κ / (4 * (x + 1)) * (x - h)) := by simp only [κ]; ring
  have hpos : 0 < h * (κ - b * h - κ / (4 * (x + 1)) * (x - h)) := mul_pos h0 (by linarith)
  linarith

end Gain

section Deviations

variable {ι σ : Type*} [Fintype ι] [DecidableEq σ]

-- Changing one coordinate of a vector changes its sum by the difference.
theorem sum_update_eq [DecidableEq ι] (y : ι → ℝ) (i : ι) (v : ℝ) :
    ∑ j, Function.update y i v j = ∑ j, y j + (v - y i) := by
  rw [Finset.sum_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase univ y (mem_univ i)]
  ring

-- A finite family of positive numbers has a positive lower bound.
theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ j ∈ s, 0 < f j) :
    ∃ θ > 0, ∀ j ∈ s, θ ≤ f j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨s.inf' hs f, (Finset.lt_inf'_iff hs).2 hf, fun j hj => Finset.inf'_le f hj⟩

-- The data of an equilibrium `(p, x)` used in the deviation arguments: convex latencies, the
-- common cost `L` of the used links, and the fact that no provider gains by changing its prices.
private structure Setting (owner : ι → σ) (ℓ : ι → ℝ → ℝ) (d R : ℝ) (p x : ι → ℝ) (L : ℝ) :
    Prop where
  cont : ∀ i, ContinuousOn (ℓ i) (Set.Ici 0)
  mono : ∀ i, MonotoneOn (ℓ i) (Set.Ici 0)
  conv : ∀ i, ConvexOn ℝ (Set.Ici 0) (ℓ i)
  zero : ∀ i, ℓ i 0 = 0
  diff : ∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t
  price : ∀ i, 0 ≤ p i
  flow : ∀ i, 0 ≤ x i
  total : ∑ i, x i ≤ d
  used : ∀ i, 0 < x i → ℓ i (x i) + p i = L
  level : ∀ i, L ≤ ℓ i (x i) + p i
  le_R : L ≤ R
  full : L < R → ∑ i, x i = d
  dev : ∀ (s : σ) (q y : ι → ℝ), (∀ k, owner k ≠ s → q k = p k) → IsPricedWardrop ℓ q d R y →
    oligopolyProfit owner s q y ≤ oligopolyProfit owner s p x

variable {owner : ι → σ} {ℓ : ι → ℝ → ℝ} {d R : ℝ} {p x : ι → ℝ} {L : ℝ}

namespace Setting

-- When the provider of link `i` changes only `p i` to `r`, and its other links earn no less at the
-- new flows `y`, link `i` earns no more.
private theorem dev1 [DecidableEq ι] (S : Setting owner ℓ d R p x L) (i : ι) (r : ℝ)
    (y : ι → ℝ)
    (hy : IsPricedWardrop ℓ (Function.update p i r) d R y)
    (hown : ∀ k, k ≠ i → owner k = owner i → x k * p k ≤ y k * p k) : y i * r ≤ x i * p i := by
  have h := S.dev (owner i) (Function.update p i r) y
    (fun k hk => Function.update_of_ne (fun e => hk (congrArg owner e)) _ _) hy
  have hmem : i ∈ univ.filter (fun k => owner k = owner i) := by simp
  simp only [oligopolyProfit] at h
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at h
  have hrest : ∑ k ∈ (univ.filter (fun k => owner k = owner i)).erase i, x k * p k ≤
      ∑ k ∈ (univ.filter (fun k => owner k = owner i)).erase i,
        y k * Function.update p i r k := Finset.sum_le_sum fun k hk => by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hko : owner k = owner i := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hk)).2
    rw [Function.update_of_ne hki]
    exact hown k hki hko
  simp only [Function.update_self] at h
  linarith

private theorem mul_price (S : Setting owner ℓ d R p x L) (i : ι) :
    x i * p i = x i * (L - ℓ i (x i)) := by
  rcases (S.flow i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [← S.used i h]
    ring

-- Mathlib's `HasDerivWithinAt.nonneg_of_monotoneOn`, at a point of `[0, ∞)`.
private theorem deriv_nonneg (S : Setting owner ℓ d R p x L) (i : ι) :
    0 ≤ deriv (ℓ i) (x i) := by
  refine (S.diff i _ (S.flow i)).hasDerivAt.hasDerivWithinAt.nonneg_of_monotoneOn ?_ (S.mono i)
  rw [accPt_principal_iff_nhdsWithin]
  exact (nhdsGT_neBot (x i)).mono (nhdsWithin_mono (x i) fun s (hs : x i < s) =>
    ⟨(S.flow i).trans hs.le, ne_of_gt hs⟩)

private theorem le_mul_deriv (S : Setting owner ℓ d R p x L) (i : ι) :
    ℓ i (x i) ≤ x i * deriv (ℓ i) (x i) :=
  SelfishRouting.le_mul_deriv (S.conv i) (S.zero i) (S.flow i) (S.diff i _ (S.flow i))

private theorem lat_nonneg (S : Setting owner ℓ d R p x L) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ℓ i t :=
  nonneg_of_monotoneOn (S.mono i) (S.zero i) ht

private theorem deriv_pos (S : Setting owner ℓ d R p x L) {j : ι} (hj : 0 < ℓ j (x j)) :
    0 < deriv (ℓ j) (x j) := by
  by_contra h
  push Not at h
  have := mul_le_mul_of_nonneg_left h (S.flow j)
  linarith [S.le_mul_deriv j]

-- With unserved demand, the markup of every link is at most zero: the link could serve a little
-- more of that demand at a slightly lower price.
private theorem markup_nonpos_of_sum_lt (S : Setting owner ℓ d R p x L) (hlt : ∑ j, x j < d)
    (i : ι) : L - ℓ i (x i) - x i * deriv (ℓ i) (x i) ≤ 0 := by
  classical
  by_contra hμ
  have hLR : ¬ L < R := fun h => (S.full h ▸ hlt).ne rfl
  obtain ⟨h, h0, hH, hfL, hgain⟩ := exists_gain_up (S.flow i) (S.diff i _ (S.flow i))
    (S.deriv_nonneg i) (not_le.1 hμ) (H := d - ∑ j, x j) (sub_pos.2 hlt)
  have hWE : IsPricedWardrop ℓ (Function.update p i (L - ℓ i (x i + h))) d R
      (Function.update x i (x i + h)) := by
    refine isPricedWardrop_of_level (L := L) S.cont S.mono ?_ ?_ ?_ ?_ ?_ S.le_R
      (fun h' => absurd h' hLR)
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hfL
      · simpa [hj] using S.price j
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using add_nonneg (S.flow j) h0.le
      · simpa [hj] using S.flow j
    · rw [sum_update_eq]
      linarith
    · intro j hj'
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using S.used j (by simpa [hj] using hj')
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using S.level j
  have := S.dev1 i _ _ hWE fun k hk _ => by rw [Function.update_of_ne hk]
  simp only [Function.update_self] at this
  rw [S.mul_price i] at this
  linarith

-- With a used competitor of zero latency, the markup of every other link is at most zero: that
-- link could take a little of the competitor's flow at a slightly lower price.
private theorem markup_nonpos_of_zero (S : Setting owner ℓ d R p x L) {i j : ι}
    (hji : owner j ≠ owner i) (hxj : 0 < x j) (haj : ℓ j (x j) = 0) :
    L - ℓ i (x i) - x i * deriv (ℓ i) (x i) ≤ 0 := by
  classical
  by_contra hμ
  have hji' : j ≠ i := fun e => hji (congrArg owner e)
  obtain ⟨h, h0, hH, hfL, hgain⟩ := exists_gain_up (S.flow i) (S.diff i _ (S.flow i))
    (S.deriv_nonneg i) (not_le.1 hμ) hxj
  have hpj : p j = L := by simpa [haj] using S.used j hxj
  have hlj : ℓ j (x j - h) = 0 :=
    le_antisymm (haj ▸ S.mono j (sub_nonneg.2 hH) (S.flow j) (by linarith))
      (S.lat_nonneg j (sub_nonneg.2 hH))
  set y := Function.update (Function.update x j (x j - h)) i (x i + h)
  have hyi : y i = x i + h := by simp [y]
  have hyj : y j = x j - h := by simp [y, hji']
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k hki hkj => by simp [y, hki, hkj]
  have hsum : ∑ k, y k = ∑ k, x k := by
    simp only [y]
    rw [sum_update_eq, sum_update_eq, Function.update_of_ne hji'.symm]
    ring
  have hWE : IsPricedWardrop ℓ (Function.update p i (L - ℓ i (x i + h))) d R y := by
    refine isPricedWardrop_of_level (L := L) S.cont S.mono ?_ ?_ (hsum ▸ S.total) ?_ ?_ S.le_R
      (fun h' => hsum ▸ S.full h')
    · intro k
      rcases eq_or_ne k i with rfl | hk
      · simpa using hfL
      · simpa [hk] using S.price k
    · intro k
      rcases eq_or_ne k i with rfl | hki
      · rw [hyi]; exact add_nonneg (S.flow k) h0.le
      rcases eq_or_ne k j with rfl | hkj
      · rw [hyj]; exact sub_nonneg.2 hH
      · rw [hyk k hki hkj]; exact S.flow k
    · intro k hk'
      rcases eq_or_ne k i with rfl | hki
      · simp [hyi]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hyj, hki, hlj, hpj]
      · rw [hyk k hki hkj] at hk' ⊢
        simpa [hki] using S.used k hk'
    · intro k
      rcases eq_or_ne k i with rfl | hki
      · simp [hyi]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hyj, hki, hlj, hpj]
      · rw [hyk k hki hkj]
        simpa [hki] using S.level k
  have := S.dev1 i _ _ hWE fun k hk hko => by
    rw [hyk k hk fun e => hji (e ▸ hko)]
  rw [hyi, S.mul_price i] at this
  linarith

-- When the outside option ties with the used links, the markup of a used link is at least zero:
-- otherwise its provider could raise the price and send a little flow to the outside option.
private theorem markup_nonneg_of_eq (S : Setting owner ℓ d R p x L) (hLR : L = R) {i : ι}
    (hxi : 0 < x i) : 0 ≤ L - ℓ i (x i) - x i * deriv (ℓ i) (x i) := by
  classical
  by_contra hμ
  obtain ⟨H, hH0, hHx, hgain⟩ := exists_gain_down hxi (S.diff i _ (S.flow i))
    (S.deriv_nonneg i) (not_le.1 hμ)
  have hlow : ℓ i (x i - H) ≤ ℓ i (x i) := S.mono i (by simp; linarith) (S.flow i) (by linarith)
  have hpi : p i = L - ℓ i (x i) := by linarith [S.used i hxi]
  have hWE : IsPricedWardrop ℓ (Function.update p i (L - ℓ i (x i - H))) d R
      (Function.update x i (x i - H)) := by
    refine isPricedWardrop_of_level (L := L) S.cont S.mono ?_ ?_ ?_ ?_ ?_ S.le_R
      (fun h' => absurd hLR h'.ne)
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]; linarith [S.price j]
      · simpa [hj] using S.price j
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]; linarith
      · simpa [hj] using S.flow j
    · rw [sum_update_eq]
      linarith [S.total]
    · intro j hj'
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using S.used j (by simpa [hj] using hj')
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using S.level j
  have := S.dev1 i _ _ hWE fun k hk _ => by rw [Function.update_of_ne hk]
  rw [Function.update_self, S.mul_price i] at this
  linarith [hgain H hH0 le_rfl]

-- With a used competitor whose latency stays flat just above its flow, the markup of every other
-- used link is at least zero: otherwise its provider could raise the price and send a little flow
-- to that competitor.
private theorem markup_nonneg_of_flat (S : Setting owner ℓ d R p x L) {i j : ι} (hji : j ≠ i)
    (hxi : 0 < x i) (hxj : 0 < x j) {e : ℝ} (he : 0 < e) (hflat : ℓ j (x j + e) ≤ ℓ j (x j)) :
    0 ≤ L - ℓ i (x i) - x i * deriv (ℓ i) (x i) := by
  classical
  by_contra hμ
  obtain ⟨H, hH0, hHx, hgain⟩ := exists_gain_down hxi (S.diff i _ (S.flow i))
    (S.deriv_nonneg i) (not_le.1 hμ)
  set h := min H e
  have h0 : 0 < h := lt_min hH0 he
  have hhH : h ≤ H := min_le_left _ _
  have hhe : h ≤ e := min_le_right _ _
  have hlow : ℓ i (x i - h) ≤ ℓ i (x i) := S.mono i (by simp; linarith) (S.flow i) (by linarith)
  have hlj : ℓ j (x j + h) = ℓ j (x j) :=
    le_antisymm ((S.mono j (by simp; linarith [S.flow j]) (by simp; linarith [S.flow j])
      (by linarith)).trans hflat) (S.mono j (S.flow j) (by simp; linarith [S.flow j])
      (by linarith))
  have hpi : p i = L - ℓ i (x i) := by linarith [S.used i hxi]
  set y := Function.update (Function.update x j (x j + h)) i (x i - h)
  have hyi : y i = x i - h := by simp [y]
  have hyj : y j = x j + h := by simp [y, hji]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k hki hkj => by simp [y, hki, hkj]
  have hsum : ∑ k, y k = ∑ k, x k := by
    simp only [y]
    rw [sum_update_eq, sum_update_eq, Function.update_of_ne hji.symm]
    ring
  have hWE : IsPricedWardrop ℓ (Function.update p i (L - ℓ i (x i - h))) d R y := by
    refine isPricedWardrop_of_level (L := L) S.cont S.mono ?_ ?_ (hsum ▸ S.total) ?_ ?_ S.le_R
      (fun h' => hsum ▸ S.full h')
    · intro k
      rcases eq_or_ne k i with rfl | hk
      · simp only [Function.update_self]; linarith [S.price k]
      · simpa [hk] using S.price k
    · intro k
      rcases eq_or_ne k i with rfl | hki
      · rw [hyi]; linarith
      rcases eq_or_ne k j with rfl | hkj
      · rw [hyj]; linarith [S.flow k]
      · rw [hyk k hki hkj]; exact S.flow k
    · intro k hk'
      rcases eq_or_ne k i with rfl | hki
      · simp [hyi]
      rcases eq_or_ne k j with rfl | hkj
      · simp only [hyj, Function.update_of_ne hki, hlj]
        exact S.used k hxj
      · rw [hyk k hki hkj] at hk' ⊢
        simpa [hki] using S.used k hk'
    · intro k
      rcases eq_or_ne k i with rfl | hki
      · simp [hyi]
      rcases eq_or_ne k j with rfl | hkj
      · simp only [hyj, Function.update_of_ne hki, hlj]
        exact S.level k
      · rw [hyk k hki hkj]
        simpa [hki] using S.level k
  have := S.dev1 i _ _ hWE fun k hk _ => by
    rcases eq_or_ne k j with rfl | hkj
    · rw [hyj]; nlinarith [S.price k]
    · rw [hyk k hk hkj]
  rw [hyi, S.mul_price i] at this
  linarith [hgain h h0 hhH]

-- At a common cost lowered by `θ`, each used link `k` of another provider than link `i`'s carries
-- a flow `z k ≤ x k` of latency `ℓ k (x k) - θ`, the other links keeping their flows; the flow
-- released is at least `θ` times the sum of those links' reciprocal latency slopes and at most `θ`
-- times the sum of their `x k / ℓ k (x k)`.
private theorem exists_lower_flows (S : Setting owner ℓ d R p x L) (i : ι)
    (hpos : ∀ j, owner j ≠ owner i → 0 < x j → 0 < ℓ j (x j)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθa : ∀ j, owner j ≠ owner i → 0 < x j → θ ≤ ℓ j (x j)) :
    ∃ z : ι → ℝ, (∀ k, 0 ≤ z k) ∧
      (∀ k, owner k ≠ owner i → 0 < x k → ℓ k (z k) = ℓ k (x k) - θ) ∧
      (∀ k, ¬(owner k ≠ owner i ∧ 0 < x k) → z k = x k) ∧
      θ * ∑ j ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), (deriv (ℓ j) (x j))⁻¹ ≤
        ∑ k, (x k - z k) ∧
      ∑ k, (x k - z k) ≤
        θ * ∑ j ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), x j / ℓ j (x j) := by
  have hex : ∀ k, ∃ t, (owner k ≠ owner i ∧ 0 < x k →
      0 ≤ t ∧ t ≤ x k ∧ ℓ k t = ℓ k (x k) - θ) ∧ (¬(owner k ≠ owner i ∧ 0 < x k) → t = x k) := by
    intro k
    by_cases hk : owner k ≠ owner i ∧ 0 < x k
    · obtain ⟨t, ⟨ht0, htx⟩, hte⟩ := intermediate_value_Icc hk.2.le
        ((S.cont k).mono Set.Icc_subset_Ici_self)
        (show ℓ k (x k) - θ ∈ Set.Icc (ℓ k 0) (ℓ k (x k)) from
          ⟨by rw [S.zero k]; linarith [hθa k hk.1 hk.2], by linarith⟩)
      exact ⟨t, fun _ => ⟨ht0, htx, hte⟩, fun h => absurd hk h⟩
    · exact ⟨x k, fun h => absurd h hk, fun _ => rfl⟩
  choose z hz using hex
  have hsplit : ∑ k, (x k - z k) =
      ∑ k ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), (x k - z k) :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
      rw [(hz k).2 (by simpa using hk), sub_self]).symm
  refine ⟨z, fun k => ?_, fun k hki hxk => ((hz k).1 ⟨hki, hxk⟩).2.2,
    fun k hk => (hz k).2 hk, ?_, ?_⟩
  · by_cases hk : owner k ≠ owner i ∧ 0 < x k
    · exact ((hz k).1 hk).1
    · rw [(hz k).2 hk]; exact S.flow k
  · rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : owner k ≠ owner i ∧ 0 < x k := by simpa using hk
    obtain ⟨hz0, -, hzeq⟩ := (hz k).1 hk'
    have hb := S.deriv_pos (hpos k hk'.1 hk'.2)
    have ht : ℓ k (x k) + deriv (ℓ k) (x k) * (z k - x k) ≤ ℓ k (z k) := by
      have h := (S.conv k).add_fderiv_sub_le (Set.mem_Ici.2 (S.flow k)) (Set.mem_Ici.2 hz0)
        (S.diff k _ (S.flow k))
      rw [(S.diff k _ (S.flow k)).hasDerivAt.hasFDerivAt.fderiv] at h
      simpa [mul_comm] using h
    rw [hzeq] at ht
    rw [← div_eq_mul_inv, div_le_iff₀ hb]
    linarith
  · rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : owner k ≠ owner i ∧ 0 < x k := by simpa using hk
    obtain ⟨hz0, hzx, hzeq⟩ := (hz k).1 hk'
    have hc := mul_le_mul_of_convexOn (S.conv k) (S.zero k) hk'.2 hz0 hzx
    rw [hzeq] at hc
    rw [mul_div_assoc', le_div_iff₀ (hpos k hk'.1 hk'.2)]
    linarith

-- The prices of a provider-wide price cut: link `i` at `r`, the provider's other links `θ` lower.
private noncomputable def cutPrices [DecidableEq ι] (owner : ι → σ) (p : ι → ℝ) (i : ι) (θ r : ℝ) :
    ι → ℝ :=
  fun k => if k = i then r else if owner k = owner i then p k - θ else p k

-- The flows of `exists_lower_flows`, with link `i` taking the released flow at the price
-- `L - θ - ℓ i (x i + Δ)` and the provider's other prices `θ` lower, form a priced Wardrop
-- equilibrium at the common cost `L - θ`.
private theorem isPricedWardrop_lower [DecidableEq ι] (S : Setting owner ℓ d R p x L)
    (hsum : ∑ j, x j = d)
    (i : ι) {θ : ℝ} (hθ : 0 ≤ θ) (hθL : θ ≤ L)
    (hθp : ∀ k, k ≠ i → owner k = owner i → 0 < x k → θ ≤ p k) {z : ι → ℝ}
    (hz0 : ∀ k, 0 ≤ z k) (hzl : ∀ k, owner k ≠ owner i → 0 < x k → ℓ k (z k) = ℓ k (x k) - θ)
    (hzx : ∀ k, ¬(owner k ≠ owner i ∧ 0 < x k) → z k = x k) {Δ : ℝ}
    (hΔ : Δ = ∑ k, (x k - z k)) (hΔ0 : 0 ≤ Δ) (hr : 0 ≤ L - θ - ℓ i (x i + Δ)) :
    IsPricedWardrop ℓ (cutPrices owner p i θ (L - θ - ℓ i (x i + Δ))) d R
      (Function.update z i (x i + Δ)) := by
  have hzi : z i = x i := hzx i (by simp)
  have hsumy : ∑ k, Function.update z i (x i + Δ) k = d := by
    rw [sum_update_eq, hΔ, Finset.sum_sub_distrib, hzi, hsum]
    ring
  have hunused : ∀ k, x k = 0 → L ≤ p k := fun k hk => by
    have := S.level k
    rwa [hk, S.zero k, zero_add] at this
  refine isPricedWardrop_of_level (L := L - θ) S.cont S.mono ?_ ?_ hsumy.le ?_ ?_
    (by linarith [S.le_R]) (fun _ => hsumy)
  · intro k
    simp only [cutPrices]
    split_ifs with hki hko
    · exact hr
    · rcases (S.flow k).eq_or_lt with h | h
      · linarith [hunused k h.symm]
      · linarith [hθp k hki hko h]
    · exact S.price k
  · intro k
    rcases eq_or_ne k i with rfl | hk
    · simp only [Function.update_self]; linarith [S.flow k]
    · simpa [hk] using hz0 k
  · intro k hk'
    rcases eq_or_ne k i with rfl | hk
    · simp [cutPrices]
    · simp only [Function.update_of_ne hk] at hk' ⊢
      simp only [cutPrices, hk, ↓reduceIte]
      by_cases hko : owner k = owner i
      · rw [hzx k fun h => h.1 hko] at hk' ⊢
        simp only [hko, ↓reduceIte]
        linarith [S.used k hk']
      · simp only [hko, ↓reduceIte]
        by_cases hxk : 0 < x k
        · rw [hzl k hko hxk]; linarith [S.used k hxk]
        · exfalso
          rw [hzx k (fun h => hxk h.2)] at hk'
          exact hxk hk'
  · intro k
    rcases eq_or_ne k i with rfl | hk
    · simp [cutPrices]
    · simp only [Function.update_of_ne hk, cutPrices, hk, ↓reduceIte]
      by_cases hko : owner k = owner i
      · rw [hzx k fun h => h.1 hko]
        simp only [hko, ↓reduceIte]
        linarith [S.level k]
      · simp only [hko, ↓reduceIte]
        by_cases hxk : 0 < x k
        · rw [hzl k hko hxk]; linarith [S.used k hxk]
        · rw [hzx k (fun h => hxk h.2)]; linarith [S.level k]

-- The arithmetic of the price cut in `markup_mul_le`.
private theorem gain_lower {xi X Δ θ B bi ε g a f L : ℝ} (hxi : 0 ≤ xi) (hX : 0 ≤ X) (hB : 0 < B)
    (hθ : 0 < θ) (hΔlow : θ * B ≤ Δ) (hg : (L - a - xi * bi) * B = X + g)
    (hg0 : 0 < g) (hBbiΔ : B * bi * Δ ≤ g / 4) (hΔg4 : Δ ≤ g / 4)
    (hBε : B * ε * (xi + Δ) ≤ g / 4) (hup : f - a ≤ (bi + ε) * Δ) :
    xi * (L - a) + θ * (X - xi) < (xi + Δ) * (L - θ - f) := by
  set M := (L - a - xi * bi) - bi * Δ - ε * (xi + Δ) with hM
  have hBM : X + g / 2 ≤ B * M := by
    have : B * M = (L - a - xi * bi) * B - B * bi * Δ - B * ε * (xi + Δ) := by
      simp only [hM]; ring
    rw [this]
    linarith
  have hΔ0 : 0 ≤ Δ := (mul_pos hθ hB).le.trans hΔlow
  have hMpos : 0 < M := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_left h hB.le
    rw [mul_zero] at h1
    linarith
  have hΔM : θ * B * M ≤ Δ * M := mul_le_mul_of_nonneg_right hΔlow hMpos.le
  have hθBM : θ * (X + g / 2) ≤ θ * (B * M) := mul_le_mul_of_nonneg_left hBM hθ.le
  have hmul : (f - a) * (xi + Δ) ≤ (bi + ε) * Δ * (xi + Δ) :=
    mul_le_mul_of_nonneg_right hup (by linarith)
  have key : (xi + Δ) * (L - θ - f) - xi * (L - a) - θ * (X - xi) =
      Δ * (L - a) - (f - a) * (xi + Δ) - θ * (X + Δ) := by ring
  have key2 : Δ * (L - a) - (bi + ε) * Δ * (xi + Δ) = Δ * M := by simp only [hM]; ring
  have : θ * (B * M) = θ * B * M := by ring
  nlinarith

-- When all demand is served and every used link of the other providers has positive latency, the
-- markup of link `i` times the sum of the reciprocal latency slopes of those links is at most the
-- flow `X` on the links of `i`'s provider: otherwise cutting the provider's prices by `θ`, which
-- lowers the common cost to `L - θ` and draws flow from each other provider's link `j` at rate
-- about `1 / ℓ j'` onto link `i`, pays.
private theorem markup_mul_le (S : Setting owner ℓ d R p x L) (hsum : ∑ j, x j = d) (i : ι)
    (hpos : ∀ j, owner j ≠ owner i → 0 < x j → 0 < ℓ j (x j))
    (hp : ∀ k, k ≠ i → owner k = owner i → 0 < x k → 0 < p k) :
    (L - ℓ i (x i) - x i * deriv (ℓ i) (x i)) *
      ∑ j ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), (deriv (ℓ j) (x j))⁻¹ ≤
      ∑ k ∈ univ.filter (fun k => owner k = owner i), x k := by
  classical
  by_contra hlt
  push Not at hlt
  set bi := deriv (ℓ i) (x i) with hbi
  set μ := L - ℓ i (x i) - x i * bi with hμ
  set B := ∑ j ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), (deriv (ℓ j) (x j))⁻¹
    with hB
  set X := ∑ k ∈ univ.filter (fun k => owner k = owner i), x k with hX
  have hmemi : i ∈ univ.filter (fun k => owner k = owner i) := by simp
  have hXsplit : X = x i + ∑ k ∈ (univ.filter (fun k => owner k = owner i)).erase i, x k :=
    (Finset.add_sum_erase _ _ hmemi).symm
  have hXi : x i ≤ X := by
    rw [hXsplit]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ (univ.filter (fun k => owner k = owner i)).erase i)
      => S.flow k]
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => inv_nonneg.2 (S.deriv_nonneg j)
  have hxi := S.flow i
  have hbi0 : 0 ≤ bi := S.deriv_nonneg i
  set g := μ * B - X with hg
  have hg0 : 0 < g := by simp only [hg]; linarith
  have hBpos : 0 < B := by
    rcases hB0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hlt; linarith
    · exact h
  have hμpos : 0 < μ := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hB0]
  have hLpos : 0 < L := by
    have : x i * bi ≥ 0 := mul_nonneg hxi hbi0
    linarith [S.lat_nonneg i hxi]
  -- The deviation's parameters.
  set ε := g / (4 * (B + 1) * (x i + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ, hest⟩ := exists_sub_le_mul (S.diff i _ hxi) hε0
  set D := min (min δ 1) (min (g / (4 * (B * bi + 1))) (μ / (2 * (bi + ε + 1)))) with hD
  have hD0 : 0 < D := by positivity
  set C := ∑ j ∈ univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j), x j / ℓ j (x j) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j hj =>
    div_nonneg (S.flow j) (S.lat_nonneg j (S.flow j))
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ :=
    exists_pos_forall_le (univ.filter (fun j => owner j ≠ owner i ∧ 0 < x j))
    (fun j => ℓ j (x j)) (fun j hj => by
      have hj' : owner j ≠ owner i ∧ 0 < x j := by simpa using hj
      exact hpos j hj'.1 hj'.2)
  obtain ⟨θ₁, hθ₁, hθ₁le⟩ := exists_pos_forall_le
    (univ.filter (fun k => k ≠ i ∧ owner k = owner i ∧ 0 < x k)) p (fun k hk => by
      have hk' : k ≠ i ∧ owner k = owner i ∧ 0 < x k := by simpa using hk
      exact hp k hk'.1 hk'.2.1 hk'.2.2)
  set θ := min (min (min θ₀ θ₁) (min (μ / 2) L)) (D / (C + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθμ : θ ≤ μ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθL : θ ≤ L := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hθp : ∀ k, k ≠ i → owner k = owner i → 0 < x k → θ ≤ p k := fun k hki hko hxk =>
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans
      (hθ₁le k (by simp [hki, hko, hxk]))
  have hθC : θ * C ≤ D := by
    have h1 : θ ≤ D / (C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨z, hz0, hzl, hzx, hΔlow, hΔup⟩ := exists_lower_flows S i hpos hθ.le
    (fun j hji hxj => ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans
      (hθ₀le j (by simp [hji, hxj])))
  set Δ := ∑ k, (x k - z k) with hΔdef
  have hΔ0 : 0 < Δ := (mul_pos hθ hBpos).trans_le hΔlow
  have hΔD : Δ ≤ D := hΔup.trans hθC
  have hΔδ : Δ ≤ δ := hΔD.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ1 : Δ ≤ 1 := hΔD.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔg : Δ ≤ g / (4 * (B * bi + 1)) := hΔD.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔμ : Δ ≤ μ / (2 * (bi + ε + 1)) :=
    hΔD.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hup := hest Δ hΔ0 hΔδ
  have hBbiΔ : B * bi * Δ ≤ g / 4 := by
    rw [le_div_iff₀ (by positivity)] at hΔg
    nlinarith
  have hΔg4 : Δ ≤ g / 4 := by
    rw [le_div_iff₀ (by positivity)] at hΔg
    nlinarith [mul_nonneg hB0 hbi0]
  have hbεΔ : (bi + ε) * Δ ≤ μ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hΔμ
    nlinarith
  have hBε : B * ε * (x i + Δ) ≤ g / 4 := by
    have h1 : B * ε * (x i + Δ) ≤ B * ε * (x i + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : B * ε * (x i + 1) = g / 4 * (B / (B + 1)) := by
      simp only [hε]
      field_simp
    have h3 : B / (B + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 : g / 4 * (B / (B + 1)) ≤ g / 4 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ g / 4)
      linarith
    linarith
  have hr0 : 0 ≤ L - θ - ℓ i (x i + Δ) := by
    have : x i * bi ≥ 0 := mul_nonneg hxi hbi0
    linarith
  have hWE := isPricedWardrop_lower S hsum i hθ.le hθL hθp hz0 hzl hzx hΔdef hΔ0.le hr0
  have hdev := S.dev (owner i) _ _ (fun k hk => by
    have hki : k ≠ i := fun e => hk (congrArg owner e)
    simp only [cutPrices, hki, hk, ↓reduceIte]) hWE
  -- The provider's profit: link `i`, and its other links at the same flows and `θ` lower prices.
  have hown : ∀ k ∈ (univ.filter (fun k => owner k = owner i)).erase i,
      Function.update z i (x i + Δ) k * cutPrices owner p i θ (L - θ - ℓ i (x i + Δ)) k =
        x k * p k - θ * x k := fun k hk => by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hko : owner k = owner i := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hk)).2
    simp only [Function.update_of_ne hki, cutPrices, hki, hko, ↓reduceIte,
      hzx k fun h => h.1 hko]
    ring
  simp only [oligopolyProfit] at hdev
  rw [← Finset.add_sum_erase _ _ hmemi, ← Finset.add_sum_erase _ _ hmemi,
    Finset.sum_congr rfl hown, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdev
  simp only [Function.update_self, cutPrices, ↓reduceIte] at hdev
  rw [S.mul_price i] at hdev
  have hrest : ∑ k ∈ (univ.filter (fun k => owner k = owner i)).erase i, x k = X - x i := by
    rw [hXsplit]; ring
  rw [hrest] at hdev
  have := gain_lower hxi (hxi.trans hXi) hBpos hθ hΔlow
    (show μ * B = X + g by simp only [hg]; ring) hg0
    hBbiΔ hΔg4 hBε hup
  linarith

-- When all links are used at a common cost `L < R` and no competitor's latency stays flat just
-- above its flow, the markup of link `i` is at least zero: otherwise a slightly higher price,
-- which raises the common cost to `L + θ` and sends a little flow to the competitors, pays.
private theorem markup_nonneg_of_lt (S : Setting owner ℓ d R p x L) (hLR : L < R)
    (hall : ∀ j, 0 < x j) {i : ι} (hstrict : ∀ j, j ≠ i → ∀ e, 0 < e → ℓ j (x j) < ℓ j (x j + e)) :
    0 ≤ L - ℓ i (x i) - x i * deriv (ℓ i) (x i) := by
  classical
  by_contra hμ
  have hxi := hall i
  obtain ⟨H, hH0, hHx, hgain⟩ := exists_gain_down hxi (S.diff i _ (S.flow i))
    (S.deriv_nonneg i) (not_le.1 hμ)
  have hsum := S.full hLR
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  set e := H / Fintype.card ι with he
  have he0 : 0 < e := by positivity
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_forall_le (univ.filter (fun j => j ≠ i))
    (fun j => ℓ j (x j + e) - ℓ j (x j))
    (fun j hj => sub_pos.2 (hstrict j (by simpa using hj) e he0))
  set θ := min θ₀ (R - L) with hθdef
  have hθ : 0 < θ := lt_min hθ₀ (sub_pos.2 hLR)
  have hθR : θ ≤ R - L := min_le_right _ _
  have hθe : ∀ j, j ≠ i → θ ≤ ℓ j (x j + e) - ℓ j (x j) :=
    fun j hj => (min_le_left _ _).trans (hθ₀le j (by simpa using hj))
  have hex : ∀ k, ∃ t, (k ≠ i → x k ≤ t ∧ t ≤ x k + e ∧ ℓ k t = ℓ k (x k) + θ) ∧
      (k = i → t = x k) := by
    intro k
    by_cases hk : k = i
    · exact ⟨x k, fun h => absurd hk h, fun _ => rfl⟩
    · obtain ⟨t, ⟨ht0, htx⟩, hte⟩ := intermediate_value_Icc (by linarith : x k ≤ x k + e)
        ((S.cont k).mono fun t ht => (S.flow k).trans ht.1)
        (show ℓ k (x k) + θ ∈ Set.Icc (ℓ k (x k)) (ℓ k (x k + e)) from
          ⟨by linarith, by linarith [hθe k hk]⟩)
      exact ⟨t, fun _ => ⟨ht0, htx, hte⟩, fun h => absurd h hk⟩
  choose z hz using hex
  have hzi : z i = x i := (hz i).2 rfl
  set Δ := ∑ k, (z k - x k) with hΔdef
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun k _ => by
    rcases eq_or_ne k i with rfl | hk
    · rw [hzi, sub_self]
    · linarith [((hz k).1 hk).1]
  have hΔH : Δ ≤ H := by
    have : Δ ≤ ∑ _k : ι, e := Finset.sum_le_sum fun k _ => by
      rcases eq_or_ne k i with rfl | hk
      · rw [hzi, sub_self]; exact he0.le
      · linarith [((hz k).1 hk).2.1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, mul_div_cancel₀ _ hcard.ne'] at this
    exact this
  have hlow : ℓ i (x i - Δ) ≤ ℓ i (x i) :=
    S.mono i (by simp; linarith) (S.flow i) (by linarith)
  have hpi : p i = L - ℓ i (x i) := by linarith [S.used i hxi]
  set r := L + θ - ℓ i (x i - Δ) with hr
  have hr0 : 0 ≤ r := by simp only [hr]; linarith [S.price i]
  set y := Function.update z i (x i - Δ) with hy
  have hyi : y i = x i - Δ := by simp [y]
  have hyk : ∀ k, k ≠ i → y k = z k := fun k hk => by simp [y, hk]
  have hsumy : ∑ k, y k = d := by
    have h1 : ∑ k, y k = ∑ k, z k + (x i - Δ - z i) := sum_update_eq z i _
    have h2 : Δ = ∑ k, z k - ∑ k, x k := Finset.sum_sub_distrib _ _
    rw [h1, h2, hzi, hsum]
    ring
  have hWE : IsPricedWardrop ℓ (Function.update p i r) d R y := by
    refine isPricedWardrop_of_level (L := L + θ) S.cont S.mono ?_ ?_ hsumy.le ?_ ?_
      (by linarith) (fun _ => hsumy)
    · intro k
      rcases eq_or_ne k i with rfl | hk
      · simpa using hr0
      · simpa [hk] using S.price k
    · intro k
      rcases eq_or_ne k i with rfl | hk
      · rw [hyi]; linarith
      · rw [hyk k hk]; linarith [((hz k).1 hk).1, S.flow k]
    · intro k _
      rcases eq_or_ne k i with rfl | hk
      · simp [hyi, hr]
      · rw [hyk k hk, Function.update_of_ne hk, ((hz k).1 hk).2.2]
        linarith [S.used k (hall k)]
    · intro k
      rcases eq_or_ne k i with rfl | hk
      · simp [hyi, hr]
      · rw [hyk k hk, Function.update_of_ne hk, ((hz k).1 hk).2.2]
        linarith [S.used k (hall k)]
  have hdev := S.dev1 i _ _ hWE fun k hk _ => by
    rw [hyk k hk]; nlinarith [((hz k).1 hk).1, S.price k]
  rw [hyi, S.mul_price i] at hdev
  have hgain' : x i * (L - ℓ i (x i)) ≤ (x i - Δ) * (L - ℓ i (x i - Δ)) := by
    rcases hΔ0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (hgain Δ h hΔH).le
  have key : (x i - Δ) * r = (x i - Δ) * (L - ℓ i (x i - Δ)) + θ * (x i - Δ) := by
    simp only [hr]; ring
  have : 0 < θ * (x i - Δ) := mul_pos hθ (by linarith)
  linarith

-- Moving `h ≤ x j` from link `j` to link `i`, with the prices of `i` and `j` set to keep their
-- costs at `L`, gives a priced Wardrop equilibrium.
private theorem isPricedWardrop_shift [DecidableEq ι] (S : Setting owner ℓ d R p x L) {i j : ι}
    (hij : i ≠ j) (hxj : 0 < x j) {h : ℝ} (h0 : 0 < h) (hhx : h ≤ x j)
    (hri : ℓ i (x i + h) ≤ L) :
    IsPricedWardrop ℓ (Function.update (Function.update p j (L - ℓ j (x j - h))) i
      (L - ℓ i (x i + h))) d R (Function.update (Function.update x j (x j - h)) i (x i + h)) := by
  have hlow : ℓ j (x j - h) ≤ ℓ j (x j) :=
    S.mono j (by simp; linarith) (S.flow j) (by linarith)
  have hpj : p j = L - ℓ j (x j) := by linarith [S.used j hxj]
  set y := Function.update (Function.update x j (x j - h)) i (x i + h) with hy
  set q := Function.update (Function.update p j (L - ℓ j (x j - h))) i (L - ℓ i (x i + h))
    with hq
  have hyi : y i = x i + h := by simp [y]
  have hyj : y j = x j - h := by simp [y, hij.symm]
  have hyk : ∀ k, k ≠ i → k ≠ j → y k = x k := fun k hki hkj => by simp [y, hki, hkj]
  have hqi : q i = L - ℓ i (x i + h) := by simp [q]
  have hqj : q j = L - ℓ j (x j - h) := by simp [q, hij.symm]
  have hqk : ∀ k, k ≠ i → k ≠ j → q k = p k := fun k hki hkj => by simp [q, hki, hkj]
  have hsum : ∑ k, y k = ∑ k, x k := by
    simp only [y]
    rw [sum_update_eq, sum_update_eq, Function.update_of_ne hij]
    ring
  refine isPricedWardrop_of_level (L := L) S.cont S.mono ?_ ?_ (hsum ▸ S.total) ?_ ?_ S.le_R
    (fun h' => hsum ▸ S.full h')
  · intro k
    rcases eq_or_ne k i with rfl | hki
    · rw [hqi]; linarith
    rcases eq_or_ne k j with rfl | hkj
    · rw [hqj]; linarith [S.price k]
    · rw [hqk k hki hkj]; exact S.price k
  · intro k
    rcases eq_or_ne k i with rfl | hki
    · rw [hyi]; linarith [S.flow k]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hyj]; linarith
    · rw [hyk k hki hkj]; exact S.flow k
  · intro k hk'
    rcases eq_or_ne k i with rfl | hki
    · rw [hyi, hqi]; ring
    rcases eq_or_ne k j with rfl | hkj
    · rw [hyj, hqj]; ring
    · rw [hyk k hki hkj] at hk' ⊢
      rw [hqk k hki hkj]
      exact S.used k hk'
  · intro k
    rcases eq_or_ne k i with rfl | hki
    · rw [hyi, hqi]; linarith
    rcases eq_or_ne k j with rfl | hkj
    · rw [hyj, hqj]; linarith
    · rw [hyk k hki hkj, hqk k hki hkj]
      exact S.level k

-- The shift of `isPricedWardrop_shift` changes the provider's profit only on links `i` and `j`.
private theorem profit_shift [DecidableEq ι] {i j : ι} (hij : i ≠ j) (hown : owner i = owner j)
    {h ri rj : ℝ} :
    oligopolyProfit owner (owner i) (Function.update (Function.update p j rj) i ri)
        (Function.update (Function.update x j (x j - h)) i (x i + h)) -
      oligopolyProfit owner (owner i) p x =
      ((x i + h) * ri - x i * p i) + ((x j - h) * rj - x j * p j) := by
  have hmemi : i ∈ univ.filter (fun k => owner k = owner i) := by simp
  have hmemj : j ∈ univ.filter (fun k => owner k = owner i) := by simp [hown]
  simp only [oligopolyProfit]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ univ.filter (fun k => owner k = owner i),
      Function.update (Function.update x j (x j - h)) i (x i + h) k *
          Function.update (Function.update p j rj) i ri k - x k * p k =
        (if k = i then (x i + h) * ri - x i * p i else 0) +
          (if k = j then (x j - h) * rj - x j * p j else 0) := fun k _ => by
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hki]
    · simp [hki, hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _,
    Finset.sum_ite_eq' _ _ _]
  simp only [hmemi, hmemj, ↓reduceIte]

-- Moving a little flow from a used link `j` to another link `i` of the same provider, at the same
-- common cost, does not pay: so the markup of `i` is at most that of `j`.
private theorem markup_le_markup (S : Setting owner ℓ d R p x L) {i j : ι} (hij : i ≠ j)
    (hown : owner i = owner j) (hxj : 0 < x j) (hpos : 0 < L - ℓ i (x i)) :
    L - ℓ i (x i) - x i * deriv (ℓ i) (x i) ≤ L - ℓ j (x j) - x j * deriv (ℓ j) (x j) := by
  classical
  by_contra hlt
  push Not at hlt
  set bi := deriv (ℓ i) (x i) with hbi
  set bj := deriv (ℓ j) (x j) with hbj
  set g := (L - ℓ i (x i) - x i * bi) - (L - ℓ j (x j) - x j * bj) with hg
  have hg0 : 0 < g := by simp only [hg]; linarith
  have hxi := S.flow i
  have hbi0 : 0 ≤ bi := S.deriv_nonneg i
  have hbj0 : 0 ≤ bj := S.deriv_nonneg j
  set ε := g / (4 * (x i + x j + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δi, hδi, hesti⟩ := exists_sub_le_mul (S.diff i _ hxi) hε0
  obtain ⟨δj, hδj, hestj⟩ := exists_mul_le_sub (S.diff j _ (S.flow j)) hε0
  set h := min (min (min δi δj) (x j / 2))
    (min ((L - ℓ i (x i)) / (bi + ε + 1)) (g / (4 * (bi + bj + 1)))) with hh
  have h0 : 0 < h := by positivity
  have hhi : h ≤ δi := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhj : h ≤ δj := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhx : h ≤ x j / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hhL : h ≤ (L - ℓ i (x i)) / (bi + ε + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hhg : h ≤ g / (4 * (bi + bj + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hupi := hesti h h0 hhi
  have hdownj := hestj h h0 hhj
  have hbεh : (bi + ε) * h ≤ L - ℓ i (x i) := by
    rw [le_div_iff₀ (by positivity)] at hhL
    nlinarith
  have hbbh : (bi + bj) * h ≤ g / 4 := by
    rw [le_div_iff₀ (by positivity)] at hhg
    nlinarith
  have hεx : ε * (x i + x j) ≤ g / 4 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpj : p j = L - ℓ j (x j) := by linarith [S.used j hxj]
  have hWE := isPricedWardrop_shift S hij hxj h0 (by linarith) (by linarith)
  have hdev := S.dev (owner i) _ _ (fun k hk => by
    have hki : k ≠ i := fun e => hk (congrArg owner e)
    have hkj : k ≠ j := fun e => hk (by rw [e, hown])
    simp [hki, hkj]) hWE
  have hdiff := profit_shift (owner := owner) (p := p) (x := x) (h := h)
    (ri := L - ℓ i (x i + h)) (rj := L - ℓ j (x j - h)) hij hown
  -- The profit gains on links `i` and `j`.
  have hAge : h * ((L - ℓ i (x i) - x i * bi) - bi * h - ε * (x i + h)) ≤
      (x i + h) * (L - ℓ i (x i + h)) - x i * p i := by
    have hmul : (ℓ i (x i + h) - ℓ i (x i)) * (x i + h) ≤ (bi + ε) * h * (x i + h) :=
      mul_le_mul_of_nonneg_right hupi (by linarith)
    rw [S.mul_price i]
    nlinarith
  have hBge : h * (-(L - ℓ j (x j) - x j * bj) - bj * h - ε * (x j - h)) ≤
      (x j - h) * (L - ℓ j (x j - h)) - x j * p j := by
    have hmul : (bj - ε) * h * (x j - h) ≤ (ℓ j (x j) - ℓ j (x j - h)) * (x j - h) :=
      mul_le_mul_of_nonneg_right hdownj (by linarith)
    rw [hpj]
    nlinarith
  have hsum : h * ((L - ℓ i (x i) - x i * bi) - bi * h - ε * (x i + h)) +
      h * (-(L - ℓ j (x j) - x j * bj) - bj * h - ε * (x j - h)) =
      h * (g - (bi + bj) * h - ε * (x i + x j)) := by simp only [hg]; ring
  have h2 : h * (g / 2) ≤ h * (g - (bi + bj) * h - ε * (x i + x j)) :=
    mul_le_mul_of_nonneg_left (by linarith) h0.le
  have : 0 < h * (g / 2) := by positivity
  linarith

-- With a positive common cost and positive demand, every link is used: an unused link's provider
-- could either move a little flow onto it from another of its links (which, by Assumption 4.1,
-- has positive latency) or, owning no used link, earn a positive profit with a price just below
-- the common cost.
private theorem flow_pos (S : Setting owner ℓ d R p x L)
    (h41 : ∀ i, 0 < x i → ℓ i (x i) = 0 → ∀ j, owner j = owner i → j = i) (hL : 0 < L)
    (hd : 0 < d) (i : ι) : 0 < x i := by
  by_contra hxi
  have hxi0 : x i = 0 := le_antisymm (not_lt.1 hxi) (S.flow i)
  have hμ : L - ℓ i (x i) - x i * deriv (ℓ i) (x i) = L := by rw [hxi0, S.zero i]; ring
  by_cases hown : ∃ j, j ≠ i ∧ owner j = owner i ∧ 0 < x j
  · obtain ⟨j, hji, hoj, hxj⟩ := hown
    have h := S.markup_le_markup (Ne.symm hji) hoj.symm hxj (by rw [hxi0, S.zero i]; linarith)
    rw [hμ] at h
    have haj : ℓ j (x j) = 0 :=
      le_antisymm (by nlinarith [mul_nonneg (S.flow j) (S.deriv_nonneg j)])
        (S.lat_nonneg j (S.flow j))
    exact hji (h41 j hxj haj i hoj.symm).symm
  push Not at hown
  rcases S.total.lt_or_eq with hlt | heq
  · have := S.markup_nonpos_of_sum_lt hlt i
    linarith
  by_cases hz : ∃ j, owner j ≠ owner i ∧ 0 < x j ∧ ℓ j (x j) = 0
  · obtain ⟨j, hji, hxj, haj⟩ := hz
    have := S.markup_nonpos_of_zero hji hxj haj
    linarith
  push Not at hz
  have hpos : ∀ j, owner j ≠ owner i → 0 < x j → 0 < ℓ j (x j) := fun j hji hxj =>
    lt_of_le_of_ne (S.lat_nonneg j (S.flow j)) (hz j hji hxj).symm
  have hp : ∀ k, k ≠ i → owner k = owner i → 0 < x k → 0 < p k := fun k hki hko hxk =>
    absurd hxk (not_lt.2 (hown k hki hko))
  have h := S.markup_mul_le heq i hpos hp
  have hX : ∑ k ∈ univ.filter (fun k => owner k = owner i), x k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hko := (Finset.mem_filter.1 hk).2
      rcases eq_or_ne k i with rfl | hki
      · exact hxi0
      · exact le_antisymm (hown k hki hko) (S.flow k)
  rw [hμ, hX] at h
  obtain ⟨j, hxj⟩ : ∃ j, 0 < x j := by
    by_contra hne
    push Not at hne
    have : ∑ k, x k ≤ 0 := Finset.sum_nonpos fun k _ => hne k
    linarith
  have hji : owner j ≠ owner i := fun e => by
    rcases eq_or_ne j i with rfl | hji'
    · rw [hxi0] at hxj; exact lt_irrefl 0 hxj
    · exact absurd hxj (not_lt.2 (hown j hji' e))
  have hB : 0 < ∑ k ∈ univ.filter (fun k => owner k ≠ owner i ∧ 0 < x k),
      (deriv (ℓ k) (x k))⁻¹ :=
    Finset.sum_pos' (fun k _ => inv_nonneg.2 (S.deriv_nonneg k))
      ⟨j, by simp [hji, hxj], inv_pos.2 (S.deriv_pos (hpos j hji hxj))⟩
  nlinarith

-- With a positive common cost and positive demand, every markup is at least zero.
private theorem markup_nonneg (S : Setting owner ℓ d R p x L)
    (h41 : ∀ i, 0 < x i → ℓ i (x i) = 0 → ∀ j, owner j = owner i → j = i) (hL : 0 < L)
    (hd : 0 < d) (i : ι) : 0 ≤ L - ℓ i (x i) - x i * deriv (ℓ i) (x i) := by
  have hall := S.flow_pos h41 hL hd
  rcases S.le_R.lt_or_eq with hLR | hLR
  · by_cases hflat : ∃ j, j ≠ i ∧ ∃ e, 0 < e ∧ ℓ j (x j + e) ≤ ℓ j (x j)
    · obtain ⟨j, hji, e, he, hle⟩ := hflat
      exact S.markup_nonneg_of_flat hji (hall i) (hall j) he hle
    · push Not at hflat
      exact S.markup_nonneg_of_lt hLR hall hflat
  · exact S.markup_nonneg_of_eq hLR (hall i)

end Setting

end Deviations

/-! ### The bound -/

section Bound

-- Replacing a convex latency by its tangent at `x` bounds the surplus change of moving from `x` to
-- `y` by a concave quadratic in `y - x`.
theorem mul_sub_le_quadratic {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) f) {x y R : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : DifferentiableAt ℝ f x) :
    y * (R - f y) - x * (R - f x) ≤
      (R - f x - x * deriv f x) * (y - x) - deriv f x * (y - x) ^ 2 := by
  have ht : f x + deriv f x * (y - x) ≤ f y := by
    have h := hconv.add_fderiv_sub_le (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) hd
    rw [hd.hasDerivAt.hasFDerivAt.fderiv] at h
    simpa [mul_comm] using h
  have := mul_le_mul_of_nonneg_left ht hy
  nlinarith

-- The per-link inequality behind the bound: `5 c² ≤ 4 (ν² + t (ν - c) + t²)` when
-- `0 ≤ c ≤ ν` and `c ≤ 2 t`.
theorem five_mul_sq_le {c ν t : ℝ} (hc : 0 ≤ c) (hcν : c ≤ ν) (ht : c ≤ 2 * t) :
    5 * c ^ 2 ≤ 4 * (ν ^ 2 + t * (ν - c) + t ^ 2) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * ν + 3 * c) (sub_nonneg.2 hcν),
    mul_nonneg (sub_nonneg.2 ht) (by linarith : 0 ≤ 2 * ν - c + 2 * t)]

variable {ι σ : Type*} [Fintype ι] [DecidableEq σ]

-- The lower bound: at an oligopoly equilibrium satisfying Assumption 4.1, six times the social
-- surplus is at least five times that of any feasible flow.
theorem five_mul_pricedSocialSurplus_le_six_mul {owner : ι → σ} {ℓ : ι → ℝ → ℝ} {d R : ℝ}
    (hconv : ∀ i, ConvexOn ℝ (Set.Ici 0) (ℓ i)) (hzero : ∀ i, ℓ i 0 = 0)
    (hdiff : ∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t) {p x : ι → ℝ}
    (hOE : IsOligopolyEquilibrium owner ℓ d R p x)
    (h41 : ∀ i, 0 < x i → ℓ i (x i) = 0 → ∀ j, owner j = owner i → j = i) {y : ι → ℝ}
    (hy : y ∈ pricedFeasible d) :
    5 * pricedSocialSurplus ℓ R y ≤ 6 * pricedSocialSurplus ℓ R x := by
  classical
  obtain ⟨hc, hm, hp, hx, hs, -, -⟩ := isPricedWardrop_iff.1 hOE.1
  obtain ⟨L, hused, hlev, hLR, hfull⟩ := hOE.1.exists_level
  have S : Setting owner ℓ d R p x L := ⟨hc, hm, hconv, hzero, hdiff, hp, hx, hs, hused, hlev,
    hLR, hfull, hOE.2⟩
  obtain ⟨hy0, hys⟩ := hy
  simp only [pricedSocialSurplus]
  have hterm0 : ∀ i, 0 ≤ x i * (R - ℓ i (x i)) := fun i => by
    rcases (hx i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg (hx i) (by linarith [hused i h, hp i])
  have hSSx0 : 0 ≤ ∑ i, x i * (R - ℓ i (x i)) := Finset.sum_nonneg fun i _ => hterm0 i
  -- No demand: nothing is routed.
  rcases le_or_gt d 0 with hd | hd
  · have hy_zero : ∀ i, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy0 j).1
        (le_antisymm (hys.trans hd) (Finset.sum_nonneg fun j _ => hy0 j)) i (mem_univ i)
    simp only [hy_zero, zero_mul, Finset.sum_const_zero]
    linarith
  -- A common cost of zero: the equilibrium serves all demand without latency.
  rcases le_or_gt L 0 with hL | hL
  · rcases le_or_gt R 0 with hR | hR
    · have : ∑ i, y i * (R - ℓ i (y i)) ≤ 0 := Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (hy0 i) (by linarith [S.lat_nonneg i (hy0 i)])
      linarith
    · have hsum := hfull (by linarith)
      have hx_eq : ∀ i, x i * (R - ℓ i (x i)) = x i * R := fun i => by
        rcases (hx i).eq_or_lt with h | h
        · rw [← h]; ring
        · have h1 := hused i h
          have h2 := S.lat_nonneg i (hx i)
          have h3 := hp i
          have : ℓ i (x i) = 0 := by linarith
          rw [this]; ring
      have hy_le : ∑ i, y i * (R - ℓ i (y i)) ≤ ∑ i, y i * R := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [S.lat_nonneg i (hy0 i)]) (hy0 i)
      rw [Finset.sum_congr rfl fun i _ => hx_eq i, ← Finset.sum_mul, hsum]
      rw [← Finset.sum_mul] at hy_le
      nlinarith [mul_le_mul_of_nonneg_right hys hR.le]
  -- A positive common cost: every link is used and every markup is at least zero.
  have hall := S.flow_pos h41 hL hd
  have hμ0 := S.markup_nonneg h41 hL hd
  set μ : ι → ℝ := fun i => L - ℓ i (x i) - x i * deriv (ℓ i) (x i) with hμ
  set b : ι → ℝ := fun i => deriv (ℓ i) (x i) with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => S.deriv_nonneg i
  have henv : ∀ i, y i * (R - ℓ i (y i)) - x i * (R - ℓ i (x i)) ≤
      (R - L + μ i) * (y i - x i) - b i * (y i - x i) ^ 2 := fun i => by
    have := mul_sub_le_quadratic (hconv i) (hx i) (hy0 i) (hdiff i _ (hx i)) (R := R)
    simp only [hμ, hb]
    linarith
  have hSS : ∑ i, x i * (μ i + x i * b i) ≤ ∑ i, x i * (R - ℓ i (x i)) :=
    Finset.sum_le_sum fun i _ => by
      have : x i * (R - ℓ i (x i)) - x i * (μ i + x i * b i) = x i * (R - L) := by
        simp only [hμ, hb]; ring
      nlinarith [mul_nonneg (hx i) (sub_nonneg.2 hLR)]
  rcases hs.lt_or_eq with hlt | hsum
  · -- Unserved demand: all markups vanish and the equilibrium is optimal.
    have hLR' : L = R := by
      by_contra h
      exact hlt.ne (hfull (lt_of_le_of_ne hLR h))
    have hμz : ∀ i, μ i = 0 := fun i => le_antisymm (S.markup_nonpos_of_sum_lt hlt i) (hμ0 i)
    have : ∑ i, y i * (R - ℓ i (y i)) - ∑ i, x i * (R - ℓ i (x i)) ≤ 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun i _ => (henv i).trans ?_
      rw [hμz i, hLR']
      nlinarith [mul_nonneg (hb0 i) (sq_nonneg (y i - x i))]
    linarith
  -- All demand served: compare with the largest markup `ν`.
  have hδ : ∑ i, (y i - x i) ≤ 0 := by rw [Finset.sum_sub_distrib, hsum]; linarith
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ μ hne
  set ν := μ k with hν
  have hν0 : 0 ≤ ν := hμ0 k
  set T : ι → ℝ := fun i => (μ i - ν) * (y i - x i) - b i * (y i - x i) ^ 2 with hT
  have hgain : ∑ i, y i * (R - ℓ i (y i)) - ∑ i, x i * (R - ℓ i (x i)) ≤ ∑ i, T i := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ i, (y i * (R - ℓ i (y i)) - x i * (R - ℓ i (x i))) ≤
        ∑ i, ((R - L + μ i) * (y i - x i) - b i * (y i - x i) ^ 2) :=
      Finset.sum_le_sum fun i _ => henv i
    have h2 : ∑ i, ((R - L + μ i) * (y i - x i) - b i * (y i - x i) ^ 2) =
        (R - L + ν) * ∑ i, (y i - x i) + ∑ i, T i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hT]; ring
    have h3 : (R - L + ν) * ∑ i, (y i - x i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hδ
    linarith
  have h5T : 5 * ∑ i, T i ≤ ∑ i, x i * (μ i + x i * b i) := by
    have hTown : ∀ j, μ j = ν → T j ≤ 0 := fun j hj => by
      simp only [hT, hj, sub_self, zero_mul, zero_sub]
      nlinarith [mul_nonneg (hb0 j) (sq_nonneg (y j - x j))]
    have hrhs : ∀ j, 0 ≤ x j * (μ j + x j * b j) := fun j =>
      mul_nonneg (hx j) (add_nonneg (hμ0 j) (mul_nonneg (hx j) (hb0 j)))
    -- A used link of another provider with zero latency: all markups vanish.
    by_cases hz : ∃ j, owner j ≠ owner k ∧ ℓ j (x j) = 0
    · obtain ⟨j, hjk, hj0⟩ := hz
      have hνz : ν = 0 := le_antisymm (S.markup_nonpos_of_zero hjk (hall j) hj0) hν0
      have hμz : ∀ i, μ i = ν := fun i => le_antisymm (hk i (mem_univ i)) (hνz ▸ hμ0 i)
      have h1 : ∑ i, T i ≤ 0 := Finset.sum_nonpos fun i _ => hTown i (hμz i)
      have h2 : 0 ≤ ∑ i, x i * (μ i + x i * b i) := Finset.sum_nonneg fun i _ => hrhs i
      linarith
    push Not at hz
    rcases hν0.eq_or_lt with hνz | hνpos
    · have hμz : ∀ i, μ i = ν := fun i => le_antisymm (hk i (mem_univ i)) (hνz ▸ hμ0 i)
      have h1 : ∑ i, T i ≤ 0 := Finset.sum_nonpos fun i _ => hTown i (hμz i)
      have h2 : 0 ≤ ∑ i, x i * (μ i + x i * b i) := Finset.sum_nonneg fun i _ => hrhs i
      linarith
    -- The links of `k`'s provider all have the largest markup `ν > 0`.
    have hLk : 0 < L - ℓ k (x k) := by
      have : ν = L - ℓ k (x k) - x k * b k := rfl
      nlinarith [mul_nonneg (hx k) (hb0 k)]
    have hμown : ∀ j, owner j = owner k → μ j = ν := fun j hj => by
      rcases eq_or_ne j k with rfl | hjk
      · rfl
      · exact le_antisymm (hk j (mem_univ j))
          (S.markup_le_markup (Ne.symm hjk) hj.symm (hall j) hLk)
    have hpos : ∀ j, owner j ≠ owner k → 0 < x j → 0 < ℓ j (x j) := fun j hj _ =>
      lt_of_le_of_ne (S.lat_nonneg j (hx j)) (hz j hj).symm
    have hpown : ∀ j, j ≠ k → owner j = owner k → 0 < x j → 0 < p j := fun j _ hj hxj => by
      have h1 := hused j hxj
      have h2 : μ j = ν := hμown j hj
      simp only [hμ] at h2
      nlinarith [mul_nonneg (hx j) (hb0 j)]
    have hmul := S.markup_mul_le hsum k hpos hpown
    have hfilter : univ.filter (fun j => owner j ≠ owner k ∧ 0 < x j) =
        univ.filter (fun j => owner j ≠ owner k) := by
      ext j
      simp [hall j]
    rw [hfilter] at hmul
    have hνL : ν ≤ L := by
      simp only [hν, hμ]
      nlinarith [S.lat_nonneg k (hx k), mul_nonneg (hx k) (hb0 k)]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => owner j = owner k) T,
      ← Finset.sum_filter_add_sum_filter_not univ (fun j => owner j = owner k)
        (fun i => x i * (μ i + x i * b i))]
    have hTo : ∑ j ∈ univ.filter (fun j => owner j = owner k), T j ≤ 0 :=
      Finset.sum_nonpos fun j hj => hTown j (hμown j (Finset.mem_filter.1 hj).2)
    have hTj : ∀ j ∈ univ.filter (fun j => ¬owner j = owner k),
        5 * T j ≤ ν ^ 2 * (b j)⁻¹ + x j * (μ j + x j * b j) := by
      intro j hj
      have hjk : owner j ≠ owner k := (Finset.mem_filter.1 hj).2
      have hbj : 0 < b j := S.deriv_pos (hpos j hjk (hall j))
      have hc0 : 0 ≤ ν - μ j := sub_nonneg.2 (hk j (mem_univ j))
      have hcν : ν - μ j ≤ ν := by linarith [hμ0 j]
      have hc2 : ν - μ j ≤ 2 * (x j * b j) := by
        have := S.le_mul_deriv j
        simp only [hμ, hb] at hνL ⊢
        linarith
      have h1 := five_mul_sq_le hc0 hcν hc2
      have h2 : 4 * b j * T j ≤ (ν - μ j) ^ 2 := by
        simp only [hT]
        nlinarith [sq_nonneg (ν - μ j + 2 * b j * (y j - x j))]
      have h3 : 5 * b j * T j ≤ ν ^ 2 + x j * b j * μ j + (x j * b j) ^ 2 := by
        have : ν - (ν - μ j) = μ j := by ring
        rw [this] at h1
        nlinarith
      rw [show ν ^ 2 * (b j)⁻¹ + x j * (μ j + x j * b j) =
          (ν ^ 2 + x j * b j * μ j + (x j * b j) ^ 2) / b j by field_simp; ring,
        le_div_iff₀ hbj]
      linarith
    have hsumT : 5 * ∑ j ∈ univ.filter (fun j => ¬owner j = owner k), T j ≤
        ν ^ 2 * ∑ j ∈ univ.filter (fun j => ¬owner j = owner k), (b j)⁻¹ +
          ∑ j ∈ univ.filter (fun j => ¬owner j = owner k), x j * (μ j + x j * b j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hTj
    have hνB : ν ^ 2 * ∑ j ∈ univ.filter (fun j => ¬owner j = owner k), (b j)⁻¹ ≤
        ν * ∑ j ∈ univ.filter (fun j => owner j = owner k), x j := by
      have := mul_le_mul_of_nonneg_left hmul hν0
      simp only [hb, ne_eq] at this ⊢
      nlinarith
    have hown_rhs : ν * ∑ j ∈ univ.filter (fun j => owner j = owner k), x j ≤
        ∑ j ∈ univ.filter (fun j => owner j = owner k), x j * (μ j + x j * b j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hμown j (Finset.mem_filter.1 hj).2]
      nlinarith [mul_nonneg (hx j) (mul_nonneg (hx j) (hb0 j))]
    linarith
  linarith

end Bound

/-! ### Tightness -/

section Tight

-- The latencies of Acemoglu–Ozdaglar's Example 5.2 on `n` links: zero on the link `0` and
-- `(3/2) (n - 1) t` on each other link.
@[nolint docBlame]
noncomputable def tightLatency (n : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  if (i : ℕ) = 0 then 0 else 3 / 2 * ((n : ℝ) - 1) * t

-- The equilibrium prices of Example 5.2: `1` on the link `0` and `1/2` on each other link.
@[nolint docBlame]
noncomputable def tightPrice (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 1 else 1 / 2

-- The equilibrium flows of Example 5.2: `2/3` on the link `0` and `1 / (3 (n - 1))` on each
-- other link.
@[nolint docBlame]
noncomputable def tightFlow (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 2 / 3 else 1 / (3 * ((n : ℝ) - 1))

-- The latencies of Example 5.2 are nonnegative on `[0, ∞)`.
theorem tightLatency_nonneg (n : ℕ) (hn : 1 ≤ n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tightLatency n i t := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tightLatency
  split_ifs
  · exact le_rfl
  · have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity

-- The instance of Example 5.2 with each link owned by its own provider: `(tightPrice n,
-- tightFlow n)` is an oligopoly equilibrium for demand and reservation utility `1`, its social
-- surplus is `5/6`, and the optimal social surplus is `1`.
theorem tight_isOligopolyEquilibrium (n : ℕ) (hn : 2 ≤ n) :
    IsOligopolyEquilibrium id (tightLatency n) 1 1 (tightPrice n) (tightFlow n) ∧
      6 * pricedSocialSurplus (tightLatency n) 1 (tightFlow n) = 5 ∧
      (∀ y ∈ pricedFeasible 1, pricedSocialSurplus (tightLatency n) 1 y ≤ 1) ∧
      ∃ y ∈ pricedFeasible 1, pricedSocialSurplus (tightLatency n) 1 y = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  have hlat0 : ∀ t, tightLatency (m + 1) 0 t = 0 := fun t => by simp [tightLatency]
  have hlatS : ∀ (i : Fin m) t, tightLatency (m + 1) i.succ t = 3 / 2 * m * t := fun i t => by
    simp [tightLatency]
  have hprice0 : tightPrice (m + 1) 0 = 1 := by simp [tightPrice]
  have hpriceS : ∀ i : Fin m, tightPrice (m + 1) i.succ = 1 / 2 := fun i => by simp [tightPrice]
  have hflow0 : tightFlow (m + 1) 0 = 2 / 3 := by simp [tightFlow]
  have hflowS : ∀ i : Fin m, tightFlow (m + 1) i.succ = 1 / (3 * m) := fun i => by
    simp [tightFlow]
  have hcont : ∀ i, ContinuousOn (tightLatency (m + 1) i) (Set.Ici 0) := fun i => by
    unfold tightLatency
    split_ifs
    · exact continuousOn_const
    · exact (continuous_const.mul continuous_id).continuousOn
  have hmono : ∀ i, MonotoneOn (tightLatency (m + 1) i) (Set.Ici 0) := fun i => by
    intro s _ t _ hst
    unfold tightLatency
    split_ifs
    · exact le_rfl
    · have : 0 ≤ ((m + 1 : ℕ) : ℝ) - 1 := by rw [hcast]; linarith
      nlinarith
  have hlat_nonneg := tightLatency_nonneg (m + 1) (by omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the equilibrium flows form a priced Wardrop equilibrium at the common cost `1`
    have hsum : ∑ i, tightFlow (m + 1) i = 1 := by
      rw [Fin.sum_univ_succ, hflow0]
      simp only [hflowS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hcost : ∀ i, tightLatency (m + 1) i (tightFlow (m + 1) i) + tightPrice (m + 1) i = 1 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hlat0, hprice0]; ring
      · rw [hlatS, hflowS, hpriceS]; field_simp; ring
    refine isPricedWardrop_of_level (L := 1) hcont hmono (fun i => ?_) (fun i => ?_) hsum.le
      (fun i _ => hcost i) (fun i => (hcost i).ge) le_rfl (fun _ => hsum)
    · unfold tightPrice; split_ifs <;> norm_num
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [hflow0]; norm_num
      · rw [hflowS]; positivity
  · -- no provider gains by deviating
    intro s q y hq hWE
    obtain ⟨-, -, hq0, hy0, hys, hused, -⟩ := isPricedWardrop_iff.1 hWE
    have hfilter : univ.filter (fun k : Fin (m + 1) => id k = s) = {s} := by ext k; simp
    simp only [oligopolyProfit, hfilter, Finset.sum_singleton]
    -- every link other than `s` keeps its price
    have hqk : ∀ k, k ≠ s → q k = tightPrice (m + 1) k := fun k hk => hq k hk
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
    · -- the provider of the zero-latency link
      rw [hflow0, hprice0]
      rcases (hy0 0).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; norm_num
      obtain ⟨hle, hleR⟩ := hused 0 h0
      rw [hlat0, zero_add] at hle hleR
      have hj : ∀ j : Fin m, (2 * q 0 - 1) / (3 * m) ≤ y j.succ := fun j => by
        have h1 := hle j.succ
        rw [hlatS, hqk j.succ (Fin.succ_ne_zero j), hpriceS] at h1
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hsumj : (2 * q 0 - 1) / 3 ≤ ∑ j : Fin m, y j.succ := by
        have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        have e : (m : ℝ) * ((2 * q 0 - 1) / (3 * m)) = (2 * q 0 - 1) / 3 := by field_simp
        linarith
      rw [Fin.sum_univ_succ] at hys
      have hy0le : y 0 ≤ (4 - 2 * q 0) / 3 := by linarith
      nlinarith [hq0 0, sq_nonneg (q 0 - 1), mul_le_mul_of_nonneg_left hy0le (hq0 0)]
    · -- the provider of a linear link
      rw [hflowS, hpriceS]
      rcases (hy0 j.succ).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]; positivity
      obtain ⟨-, hleR⟩ := hused j.succ h0
      rw [hlatS] at hleR
      have hyle : y j.succ ≤ 2 * (1 - q j.succ) / (3 * m) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h1 : y j.succ * q j.succ ≤ 2 * (1 - q j.succ) / (3 * m) * q j.succ :=
        mul_le_mul_of_nonneg_right hyle (hq0 _)
      have h2 : 2 * (1 - q j.succ) / (3 * m) * q j.succ ≤ 1 / (3 * m) * (1 / 2) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [sq_nonneg (q j.succ - 1 / 2)]
      linarith
  · -- the equilibrium surplus is `5/6`
    simp only [pricedSocialSurplus]
    rw [Fin.sum_univ_succ, hflow0, hlat0]
    simp only [hflowS, hlatS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · -- no flow has surplus above `1`
    rintro y ⟨hy0, hys⟩
    simp only [pricedSocialSurplus]
    calc ∑ i, y i * (1 - tightLatency (m + 1) i (y i)) ≤ ∑ i, y i :=
          Finset.sum_le_sum fun i _ => by nlinarith [hlat_nonneg i (hy0 i), hy0 i]
      _ ≤ 1 := hys
  · -- routing all demand on the zero-latency link has surplus `1`
    refine ⟨fun i => if (i : ℕ) = 0 then 1 else 0, ⟨fun i => by dsimp only; split_ifs <;> norm_num,
      ?_⟩, ?_⟩
    · rw [Fin.sum_univ_succ]; simp
    · simp only [pricedSocialSurplus]
      rw [Fin.sum_univ_succ]
      simp [hlat0]

-- The latencies of Example 5.2 are convex on `[0, ∞)`, vanish at zero flow and are
-- differentiable.
theorem tightLatency_props (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ConvexOn ℝ (Set.Ici 0) (tightLatency n i) ∧ tightLatency n i 0 = 0 ∧
      ∀ t, DifferentiableAt ℝ (tightLatency n i) t := by
  have hc : (0 : ℝ) ≤ 3 / 2 * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  by_cases h : (i : ℕ) = 0
  · have he : tightLatency n i = fun _ => 0 := by funext t; simp [tightLatency, h]
    rw [he]
    exact ⟨convexOn_const 0 (convex_Ici 0), rfl, fun t => differentiableAt_const _⟩
  · have he : tightLatency n i = fun t => 3 / 2 * ((n : ℝ) - 1) * t := by
      funext t; simp [tightLatency, h]
    rw [he]
    refine ⟨?_, by simp, fun t => differentiableAt_id.const_mul _⟩
    simpa [smul_eq_mul] using (convexOn_id (convex_Ici (0 : ℝ))).smul hc

end Tight

/-! ### The theorem -/

/-- **Oligopoly pricing on parallel links achieves at least 5/6 of the optimal surplus.** Let
finitely many parallel links carry a demand $d$ of users with reservation utility $R$, link $i$
having a latency $\ell_i$ that is convex, nondecreasing and continuous on $[0, \infty)$ and
differentiable at every point of $[0, \infty)$, with $\ell_i(0) = 0$. Each link $i$ is owned by a
provider $\mathrm{owner}(i)$, which sets per-unit prices on its links. At a pure-strategy oligopoly
equilibrium (`IsOligopolyEquilibrium`), that is, flows $x$ forming a priced Wardrop equilibrium at
prices $p$ (`IsPricedWardrop`) such that no provider earns more at any priced Wardrop equilibrium
after changing the prices of its own links, suppose that each link carrying positive flow with
zero latency is the only link its owner owns. Then the social surplus
$\sum_i x_i (R - \ell_i(x_i))$ (`pricedSocialSurplus`) is at least $5/6$ of that of every flow
$y \ge 0$ with $\sum_i y_i \le d$ (`pricedFeasible`), hence at least $5/6$ of the optimal social
surplus, for any number of links and any ownership.

The bound is tight: for every $n \ge 2$, on $n$ links each owned by a different provider, with
$d = R = 1$ and latencies $\ell_0 = 0$ and $\ell_i(t) = \tfrac32 (n - 1) t$ for $i \ne 0$
(`tightLatency`), which satisfy the assumptions above, the prices $p_0 = 1$ and $p_i = 1/2$
(`tightPrice`) and the flows $x_0 = 2/3$ and $x_i = 1/(3(n - 1))$ (`tightFlow`) form an oligopoly
equilibrium of social surplus $5/6$, while the optimal social surplus is $1$.

The page's smooth latencies are taken here to be differentiable at every flow; their continuity and
monotonicity on $[0, \infty)$ are conditions of `IsPricedWardrop`. The assumption on links of zero
latency is the source's Assumption 4.1.

The source's version: Acemoglu and Ozdaglar state the bound for a reservation utility $R > 0$ and
the demand normalized to $d = 1$, for latencies satisfying their Assumption 2.1 (closed, convex
and nondecreasing, possibly infinite, with $\ell_i(0) = 0$), Assumption 4.1, and Assumption 4.2
(the latencies of some provider real-valued and continuously differentiable), at the pure-strategy
equilibria of the games that have one, comparing with the social optimum. They prove it through
their characterization of equilibrium prices (Proposition 4.4) and finite-dimensional relaxations;
this proof, which derives the needed half of that characterization by explicit deviations and
replaces the relaxations by a per-link quadratic bound, is derived here (see the module notes).
Their Example 5.2 is the tight instance.

Source: D. Acemoglu and A. Ozdaglar, "Competition and Efficiency in Congested Markets",
Mathematics of Operations Research 32(1) (2007), 1–31, read in the published version: Theorems 5.1
and 5.2, Example 5.2, Definition 4.1, Assumptions 2.1, 4.1 and 4.2, and Proposition 4.4. -/
theorem oligopoly_pricedSocialSurplus_five_sixths {ι σ : Type*} [Fintype ι] [DecidableEq σ]
    {owner : ι → σ} {ℓ : ι → ℝ → ℝ} {d R : ℝ}
    (hconv : ∀ i, ConvexOn ℝ (Set.Ici 0) (ℓ i)) (hzero : ∀ i, ℓ i 0 = 0)
    (hdiff : ∀ i t, 0 ≤ t → DifferentiableAt ℝ (ℓ i) t) {p x : ι → ℝ}
    (hOE : IsOligopolyEquilibrium owner ℓ d R p x)
    (h41 : ∀ i, 0 < x i → ℓ i (x i) = 0 → ∀ j, owner j = owner i → j = i) :
    (∀ y ∈ pricedFeasible d, 5 * pricedSocialSurplus ℓ R y ≤ 6 * pricedSocialSurplus ℓ R x) ∧
      ∀ n, 2 ≤ n →
        (∀ i, ConvexOn ℝ (Set.Ici 0) (tightLatency n i)) ∧ (∀ i, tightLatency n i 0 = 0) ∧
        (∀ i t, DifferentiableAt ℝ (tightLatency n i) t) ∧
        IsOligopolyEquilibrium id (tightLatency n) 1 1 (tightPrice n) (tightFlow n) ∧
        6 * pricedSocialSurplus (tightLatency n) 1 (tightFlow n) = 5 ∧
        (∀ y ∈ pricedFeasible 1, pricedSocialSurplus (tightLatency n) 1 y ≤ 1) ∧
        ∃ y ∈ pricedFeasible 1, pricedSocialSurplus (tightLatency n) 1 y = 1 :=
  ⟨fun _ hy => five_mul_pricedSocialSurplus_le_six_mul hconv hzero hdiff hOE h41 hy,
    fun n hn => ⟨fun i => (tightLatency_props n (by omega) i).1,
      fun i => (tightLatency_props n (by omega) i).2.1,
      fun i => (tightLatency_props n (by omega) i).2.2, tight_isOligopolyEquilibrium n hn⟩⟩

end MathlibExt.GameTheory.SelfishRouting
