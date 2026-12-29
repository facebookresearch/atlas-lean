/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.RobustScreening
public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# Separate sales are optimal for comonotonic values

In joint screening with known marginals (`RobustScreening`), the monopoly application has, for each
good `g`, the values `Θ^g = [0, θ̄^g]`, the allocations `X^g = {0, 1}` and the utility
`u^g(x, θ) = θ x` (`monopolyEnvironment`). For value distributions `π^g` with continuous positive
densities `f^g` whose virtual values cross zero once, the comonotonic joint distribution, the law
of `((F^1)⁻¹(V), …, (F^G)⁻¹(V))` for `V` uniform on `[0, 1]`, has the marginals `π^g`, and no
mechanism of the joint environment earns more than `R* = ∑_g R^{*g}` under it
(`comonotonic_mem_marginalSet_and_integral_le_separateOptimalRevenue`).

## Implementation notes

* `X^g = {0, 1}` is the subset `GoodAlloc` of `ℝ`, with the distance of `ℝ`. A random allocation
  is a probability distribution on it, and `probGood` is its probability of the good.
* The density hypothesis says that `π^g`, as a distribution on `ℝ`, is Lebesgue measure on
  `[0, θ̄^g]` with density `f^g`. It implies the normalisation `∫_0^θ̄ f^g = 1`
  (`integral_eq_one`), which the virtual valuation `SingleParameter.virtualValue`
  (`VirtualValuation`), with support `[0, θ̄^g]`, takes as an argument.
* The comonotonic distribution is stated with the quantile function
  `ProbabilityTheory.cdfQuantile` (`Quantile`) of each `π^g`, and its marginals come from inverse
  transform sampling (`map_cdfQuantile_restrict_Icc`). The proof uses the inverse of the
  distribution function `F^g(θ) = ∫_0^θ f^g` on `[0, 1]`, which is the quantile function on
  `(0, 1)` and has the derivative `1 / f^g((F^g)⁻¹(z))` there.
* The comonotonic distribution is stated through its image in `ℝ^G`: a distribution on
  `∏_g Θ^g` with that image exists, and every one has the marginals `π^g` and the bound. There is
  only one, as the inclusion of `∏_g Θ^g` in `ℝ^G` is a measurable embedding.
* The proof is Carroll's. Along `z ↦ ((F^g)⁻¹(z))_g`, incentive compatibility makes the payoff
  `U` of a mechanism Lipschitz. Where `U` is differentiable, its derivative is
  `∑_g x^g(z) / f^g((F^g)⁻¹(z))`, by Fermat's theorem at the minimum of
  `y ↦ U(y) - ∑_g (F^g)⁻¹(y) x^g(z)`, so the payment plus `U` minus `(1 - z) U'` is the virtual
  surplus `∑_g v^g x^g`. The fundamental theorem of calculus for the absolutely continuous
  `(1 - z) U(z)` and individual rationality bound the profit by `∫_0^1 ∑_g max(v^g, 0)`; for each
  `g`, this integral is the revenue `θ^{*g} (1 - F^g(θ^{*g}))` of the posted price `θ^{*g}`.
  The allocation rule of a mechanism need not be measurable: only the payment, `U` and `U'` are
  integrated.

## References

* G. Carroll, *Robustness and separation in multidimensional screening*, Econometrica 85(2)
  (2017), 453–488 (the published version, on the author's page, the version read).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace Domains.Economics.MechanismDesign.SeparateSalesComonotonic

open Domains.Economics.MechanismDesign.RobustScreening MathlibExt.GameTheory.MechanismDesign

/-! ### The monopoly environment -/

-- The allocations `{0, 1}` of one good: not getting it, or getting it.
@[nolint docBlame]
abbrev GoodAlloc : Type := ({0, 1} : Set ℝ)

-- Getting the good.
@[nolint docBlame]
def getGood : GoodAlloc := ⟨1, by simp⟩

-- Not getting the good.
@[nolint docBlame]
def noGood : GoodAlloc := ⟨0, by simp⟩

-- The probability that a random allocation `p` of one good gives the good.
@[nolint docBlame]
noncomputable def probGood (p : ProbabilityMeasure GoodAlloc) : ℝ :=
  (p : Measure GoodAlloc).real {getGood}

theorem probGood_nonneg (p : ProbabilityMeasure GoodAlloc) : 0 ≤ probGood p :=
  measureReal_nonneg

theorem probGood_le_one (p : ProbabilityMeasure GoodAlloc) : probGood p ≤ 1 :=
  measureReal_le_one

private theorem goodAlloc_cases (a : GoodAlloc) : (a : ℝ) = 0 ∨ (a : ℝ) = 1 := by
  have h := a.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  exact h

-- The utility `θ x` of a buyer of value `θ` for the allocation `x ∈ {0, 1}` of one good is
-- Lipschitz.
theorem lipschitzWith_utility (θb : ℝ) :
    LipschitzWith (⟨|θb|, abs_nonneg _⟩ + 1)
      fun p : GoodAlloc × Icc (0 : ℝ) θb => (p.2 : ℝ) * (p.1 : ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun p p' => ?_
  obtain ⟨a, θ⟩ := p
  obtain ⟨a', θ'⟩ := p'
  have ha : |(a : ℝ)| ≤ 1 := by rcases goodAlloc_cases a with h | h <;> simp [h]
  have hθ1 : |(θ' : ℝ)| ≤ |θb| := abs_le_abs_of_nonneg θ'.2.1 θ'.2.2
  have hda : |(a : ℝ) - a'| ≤ dist (a, θ) (a', θ') := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_left _ _
  have hdθ : |(θ : ℝ) - θ'| ≤ dist (a, θ) (a', θ') := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]; exact le_max_right _ _
  rw [Real.dist_eq]
  push_cast
  calc |(θ : ℝ) * a - θ' * a'| = |((θ : ℝ) - θ') * a + θ' * ((a : ℝ) - a')| := by ring_nf
    _ ≤ |(θ : ℝ) - θ'| * |(a : ℝ)| + |(θ' : ℝ)| * |(a : ℝ) - a'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ (|θb| + 1) * dist (a, θ) (a', θ') := by
        nlinarith [abs_nonneg ((θ : ℝ) - θ'), abs_nonneg ((a : ℝ) - a'), abs_nonneg θb,
          abs_nonneg (θ' : ℝ)]

-- The monopoly environment of one good of value in `[0, θ̄]`: allocations `{0, 1}` and the
-- utility `θ x`.
@[nolint docBlame]
noncomputable def monopolyEnvironment (θb : ℝ) :
    ScreeningEnvironment (Icc (0 : ℝ) θb) GoodAlloc where
  utility a θ := (θ : ℝ) * (a : ℝ)
  exists_lipschitzWith := ⟨_, lipschitzWith_utility θb⟩

-- The expected utility of a random allocation `p` at the value `θ` is `θ` times the probability
-- of the good.
theorem expectedUtility_monopolyEnvironment (θb : ℝ) (p : ProbabilityMeasure GoodAlloc)
    (θ : Icc (0 : ℝ) θb) :
    (monopolyEnvironment θb).expectedUtility p θ = (θ : ℝ) * probGood p := by
  have hset : MeasurableSet ({getGood} : Set GoodAlloc) := measurableSet_singleton _
  have heq : (fun a : GoodAlloc => (θ : ℝ) * (a : ℝ)) =
      ({getGood} : Set GoodAlloc).indicator (fun _ => (θ : ℝ)) := by
    funext a
    rcases goodAlloc_cases a with h | h
    · have hne : a ∉ ({getGood} : Set GoodAlloc) := by
        intro hm
        have : (a : ℝ) = 1 := by rw [Set.mem_singleton_iff.mp hm]; rfl
        linarith
      rw [Set.indicator_of_notMem hne, h, mul_zero]
    · have hm : a ∈ ({getGood} : Set GoodAlloc) := by
        rw [Set.mem_singleton_iff]; exact Subtype.ext h
      rw [Set.indicator_of_mem hm, h, mul_one]
  change ∫ a, (θ : ℝ) * (a : ℝ) ∂(p : Measure GoodAlloc) = _
  rw [heq, integral_indicator_const _ hset, smul_eq_mul, mul_comm, probGood]

/-! ### Posted prices -/

-- The allocation that gives the good exactly when the value is at least `r`.
private noncomputable def postedAllocation (θb r : ℝ) (θ : Icc (0 : ℝ) θb) :
    ProbabilityMeasure GoodAlloc :=
  ⟨Measure.dirac (if r ≤ (θ : ℝ) then getGood else noGood), inferInstance⟩

-- The payment `r` when the value is at least `r`, and `0` otherwise.
private noncomputable def postedPayment (θb r : ℝ) (θ : Icc (0 : ℝ) θb) : ℝ :=
  if r ≤ (θ : ℝ) then r else 0

private theorem probGood_postedAllocation (θb r : ℝ) (θ : Icc (0 : ℝ) θb) :
    probGood (postedAllocation θb r θ) = if r ≤ (θ : ℝ) then 1 else 0 := by
  simp only [probGood, postedAllocation, ProbabilityMeasure.coe_mk]
  split_ifs
  · simp [measureReal_def]
  · have hne : noGood ≠ getGood := fun h => by
      have := congrArg Subtype.val h
      simp [noGood, getGood] at this
    simp [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _), hne]

private theorem isMechanism_posted (θb r : ℝ) :
    (monopolyEnvironment θb).IsMechanism (postedAllocation θb r) (postedPayment θb r) := by
  refine ⟨?_, fun θ θ' => ?_, fun θ => ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const measurable_subtype_coe
  · simp only [expectedUtility_monopolyEnvironment, probGood_postedAllocation, postedPayment]
    split_ifs <;> nlinarith
  · simp only [expectedUtility_monopolyEnvironment, probGood_postedAllocation, postedPayment]
    split_ifs <;> nlinarith

-- Posting the price `r` earns `r` times the probability that the value is at least `r`, which
-- bounds the optimal revenue.
theorem mul_measureReal_le_optimalRevenue (θb r : ℝ) (π : ProbabilityMeasure (Icc (0 : ℝ) θb)) :
    r * (π : Measure (Icc (0 : ℝ) θb)).real {θ | r ≤ (θ : ℝ)} ≤
      (monopolyEnvironment θb).optimalRevenue π := by
  have h := (monopolyEnvironment θb).integral_le_optimalRevenue (isMechanism_posted θb r) π
  have hset : MeasurableSet {θ : Icc (0 : ℝ) θb | r ≤ (θ : ℝ)} :=
    measurableSet_le measurable_const measurable_subtype_coe
  have heq : (fun θ => postedPayment θb r θ) = {θ : Icc (0 : ℝ) θb | r ≤ (θ : ℝ)}.indicator
      (fun _ => r) := by
    funext θ
    simp only [postedPayment, Set.indicator, Set.mem_ofPred_eq]
  rw [heq, integral_indicator_const _ hset, smul_eq_mul, mul_comm] at h
  exact h

/-! ### A value distribution with a continuous positive density -/

-- The distribution function `F(θ) = ∫_0^θ f` of a density `f`.
private noncomputable def cumulative (f : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ s in (0 : ℝ)..θ, f s

-- The quantile `F⁻¹(z)` of the distribution function `F` of a density on `[0, θ̄]`: a value
-- `θ ∈ [0, θ̄]` with `F(θ) = z` when there is one, and `0` otherwise.
private noncomputable def quantile (θb : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  open scoped Classical in if h : ∃ θ ∈ Icc (0 : ℝ) θb, cumulative f θ = z then h.choose else 0

-- The virtual valuation `θ - (1 - F(θ)) / f(θ)` of a density `f` on `[0, θ̄]`, with
-- `F(θ) = ∫_0^θ f`.
private theorem virtualValue_eq {θb : ℝ} {f : ℝ → ℝ} (hf1 : ∫ t in (0 : ℝ)..θb, f t = 1) (θ : ℝ) :
    SingleParameter.virtualValue f 0 θb hf1 θ = θ - (1 - cumulative f θ) / f θ := rfl

section Density

variable {θb : ℝ} {π : ProbabilityMeasure (Icc (0 : ℝ) θb)} {f : ℝ → ℝ}
  (hf : ContinuousOn f (Icc 0 θb)) (hpos : ∀ θ ∈ Icc (0 : ℝ) θb, 0 < f θ)
  (hπ : (π : Measure (Icc (0 : ℝ) θb)).map Subtype.val =
    (volume.restrict (Icc 0 θb)).withDensity fun θ => ENNReal.ofReal (f θ))

include hf in
private theorem integrableOn_Icc : IntegrableOn f (Icc 0 θb) :=
  hf.integrableOn_compact isCompact_Icc

include hf in
private theorem intervalIntegrable_of_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) θb)
    (hb : b ∈ Icc (0 : ℝ) θb) : IntervalIntegrable f volume a b :=
  ((integrableOn_Icc hf).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

include hf hpos in
-- The density is at least some `c > 0` on `[0, θ̄]`.
private theorem exists_pos_le (hne : (Icc (0 : ℝ) θb).Nonempty) :
    ∃ c > 0, ∀ θ ∈ Icc (0 : ℝ) θb, c ≤ f θ := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  exact ⟨f θ₀, hpos θ₀ hθ₀, fun θ hθ => hmin hθ⟩

include hf hpos hπ in
-- The probability of the values in `[a, b] ⊆ [0, θ̄]` is `∫_a^b f`.
private theorem measure_Icc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ θb) :
    (π : Measure (Icc (0 : ℝ) θb)).real {θ | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} =
      ∫ s in a..b, f s := by
  have hset : {θ : Icc (0 : ℝ) θb | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} = Subtype.val ⁻¹' Icc a b := rfl
  have hsub : Icc a b ⊆ Icc 0 θb := Icc_subset_Icc ha hb
  rw [hset, measureReal_def, ← Measure.map_apply measurable_subtype_coe measurableSet_Icc, hπ,
    withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_Icc hf).mono_set hsub)
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => (hpos s (hsub hs)).le)]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => (hpos s (hsub hs)).le))

include hf hpos hπ in
-- `[0, θ̄]` is nonempty, and `∫_0^θ̄ f = 1`.
private theorem cumulative_top : 0 ≤ θb ∧ cumulative f θb = 1 := by
  have hne : Nonempty (Icc (0 : ℝ) θb) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : (π : Measure (Icc (0 : ℝ) θb)) univ = 1 := measure_univ
    rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨⟨θ, hθ⟩⟩ := hne
  have h0 : 0 ≤ θb := hθ.1.trans hθ.2
  refine ⟨h0, ?_⟩
  have h := measure_Icc_eq hf hpos hπ le_rfl h0 le_rfl
  have : {θ : Icc (0 : ℝ) θb | 0 ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ θb} = univ :=
    eq_univ_of_forall fun θ => θ.2
  rw [this, probReal_univ] at h
  rw [cumulative, ← h]

include hf hpos hπ in
-- The density integrates to `1` over `[0, θ̄]`.
theorem integral_eq_one : ∫ t in (0 : ℝ)..θb, f t = 1 :=
  (cumulative_top hf hpos hπ).2

include hf hpos hπ in
private theorem pos_top : 0 < θb := by
  obtain ⟨h0, h1⟩ := cumulative_top hf hpos hπ
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, cumulative, intervalIntegral.integral_same] at h1
    exact absurd h1 zero_ne_one

include hf in
-- `F` grows at rate at least `c` on `[0, θ̄]`.
private theorem mul_sub_le_cumulative_sub {c : ℝ} (hc : ∀ θ ∈ Icc (0 : ℝ) θb, c ≤ f θ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) θb) (hb : b ∈ Icc (0 : ℝ) θb) (hab : a ≤ b) :
    c * (b - a) ≤ cumulative f b - cumulative f a := by
  rw [cumulative, cumulative, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_mem hf ⟨le_rfl, ha.1.trans ha.2⟩ hb)
    (intervalIntegrable_of_mem hf ⟨le_rfl, ha.1.trans ha.2⟩ ha)]
  have := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_of_mem hf ha hb) fun s hs => hc s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  simpa [mul_comm] using this

include hf hpos in
private theorem strictMonoOn_cumulative : StrictMonoOn (cumulative f) (Icc 0 θb) := by
  intro a ha b hb hab
  obtain ⟨c, hc0, hc⟩ := exists_pos_le hf hpos ⟨a, ha⟩
  have := mul_sub_le_cumulative_sub hf hc ha hb hab.le
  nlinarith

include hf in
private theorem continuousOn_cumulative : ContinuousOn (cumulative f) (Icc 0 θb) := by
  rcases le_or_gt 0 θb with h0 | h0
  · have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := θb)
      (μ := volume) (f := f) (by rw [uIcc_of_le h0]; exact integrableOn_Icc hf)
    rwa [uIcc_of_le h0] at h
  · rw [Icc_eq_empty (not_le.mpr h0)]
    exact continuousOn_empty _

private theorem cumulative_zero : cumulative f 0 = 0 := intervalIntegral.integral_same

include hf hpos hπ in
private theorem exists_cumulative_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ θ ∈ Icc (0 : ℝ) θb, cumulative f θ = z := by
  obtain ⟨h0, h1⟩ := cumulative_top hf hpos hπ
  have := intermediate_value_Icc h0 (continuousOn_cumulative hf)
  rw [cumulative_zero, h1] at this
  exact this hz

include hf hpos hπ in
-- For `z ∈ [0, 1]`, `F⁻¹(z)` is a value in `[0, θ̄]` at which `F` equals `z`.
private theorem quantile_spec {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    quantile θb f z ∈ Icc (0 : ℝ) θb ∧ cumulative f (quantile θb f z) = z := by
  have h := exists_cumulative_eq hf hpos hπ hz
  rw [quantile]
  split_ifs
  exact h.choose_spec

include hf hpos hπ in
-- For `z ∈ [0, 1]` and `θ ∈ [0, θ̄]`, `F⁻¹(z) ≤ θ` exactly when `z ≤ F(θ)`.
private theorem quantile_le_iff {z θ : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) θb) :
    quantile θb f z ≤ θ ↔ z ≤ cumulative f θ := by
  obtain ⟨hmem, heq⟩ := quantile_spec hf hpos hπ hz
  constructor
  · intro h
    rw [← heq]
    exact (strictMonoOn_cumulative hf hpos).monotoneOn hmem hθ h
  · intro h
    by_contra hlt
    have := strictMonoOn_cumulative hf hpos hθ hmem (not_le.mp hlt)
    linarith

include hf hpos hπ in
-- `F⁻¹(F(θ)) = θ` for every value `θ ∈ [0, θ̄]`.
private theorem quantile_cumulative {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) θb) :
    quantile θb f (cumulative f θ) = θ := by
  have hz : cumulative f θ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := cumulative_top hf hpos hπ
    have hm := (strictMonoOn_cumulative hf hpos).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [← cumulative_zero (f := f)]; exact hm ⟨le_rfl, h0⟩ hθ hθ.1
    · rw [← h1]; exact hm hθ ⟨h0, le_rfl⟩ hθ.2
  obtain ⟨hmem, heq⟩ := quantile_spec hf hpos hπ hz
  exact (strictMonoOn_cumulative hf hpos).injOn hmem hθ heq

include hf hpos hπ in
-- The quantile is Lipschitz on `[0, 1]`.
private theorem exists_lipschitzOnWith_quantile :
    ∃ K, LipschitzOnWith K (quantile θb f) (Icc 0 1) := by
  obtain ⟨h0, -⟩ := cumulative_top hf hpos hπ
  obtain ⟨c, hc0, hc⟩ := exists_pos_le hf hpos ⟨0, le_rfl, h0⟩
  refine ⟨⟨c⁻¹, (inv_pos.mpr hc0).le⟩, LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_⟩
  obtain ⟨hm, he⟩ := quantile_spec hf hpos hπ hz
  obtain ⟨hm', he'⟩ := quantile_spec hf hpos hπ hz'
  rw [Real.dist_eq, Real.dist_eq]
  change |_| ≤ c⁻¹ * |_|
  rcases le_total (quantile θb f z) (quantile θb f z') with h | h
  · have := mul_sub_le_cumulative_sub hf hc hm hm' h
    rw [he, he'] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]
    rw [le_inv_mul_iff₀ hc0]
    linarith
  · have := mul_sub_le_cumulative_sub hf hc hm' hm h
    rw [he, he'] at this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
    rw [le_inv_mul_iff₀ hc0]
    linarith

include hf hpos hπ in
-- On `(0, 1)`, the quantile is the quantile function `ProbabilityTheory.cdfQuantile` of the value
-- distribution on `ℝ`.
private theorem cdfQuantile_eq_quantile {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.cdfQuantile ((π : Measure (Icc (0 : ℝ) θb)).map Subtype.val) z =
      quantile θb f z := by
  obtain ⟨hmem, heq⟩ := quantile_spec hf hpos hπ (Ioo_subset_Icc_self hz)
  set μ : Measure ℝ := (π : Measure (Icc (0 : ℝ) θb)).map Subtype.val with hμ
  have hcdf : ∀ x ∈ Icc (0 : ℝ) θb, ProbabilityTheory.cdf μ x = cumulative f x := by
    intro x hx
    have hset : Iic x ∩ Icc 0 θb = Icc 0 x := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, h2.trans hx.2⟩
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hπ, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset, cumulative,
      intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae ?_
        ((integrableOn_Icc hf).mono_set (Icc_subset_Icc_right hx.2)).aestronglyMeasurable]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (hpos y ⟨hy.1, hy.2.trans hx.2⟩).le
  have hneg : ∀ x < 0, ProbabilityTheory.cdf μ x = 0 := by
    intro x hx
    have hempty : (Subtype.val ⁻¹' Iic x : Set (Icc (0 : ℝ) θb)) = ∅ :=
      eq_empty_of_forall_notMem fun θ hθ =>
        absurd (θ.2.1.trans (show (θ : ℝ) ≤ x from hθ)) (not_le.mpr hx)
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hμ,
      Measure.map_apply measurable_subtype_coe measurableSet_Iic, hempty, measure_empty,
      ENNReal.toReal_zero]
  apply le_antisymm
  · exact (ProbabilityTheory.cdfQuantile_le_iff μ hz).mpr ((hcdf _ hmem).trans heq).ge
  · by_contra hlt
    rw [not_le] at hlt
    have hy := ProbabilityTheory.cdfQuantile_mem μ hz
    rcases lt_or_ge (ProbabilityTheory.cdfQuantile μ z) 0 with hy0 | hy0
    · rw [hneg _ hy0] at hy
      linarith [hz.1]
    · have hyI : ProbabilityTheory.cdfQuantile μ z ∈ Icc (0 : ℝ) θb := ⟨hy0, hlt.le.trans hmem.2⟩
      rw [hcdf _ hyI] at hy
      have := strictMonoOn_cumulative hf hpos hyI hmem hlt
      linarith

include hf hpos hπ in
private theorem continuousOn_quantile : ContinuousOn (quantile θb f) (Icc 0 1) :=
  (exists_lipschitzOnWith_quantile hf hpos hπ).choose_spec.continuousOn

-- The quantile at the point of `[0, 1]` nearest to `z`.
private noncomputable def clampedQuantile (θb : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  quantile θb f (projIcc 0 1 zero_le_one z)

include hf hpos hπ in
private theorem clampedQuantile_mem (z : ℝ) : clampedQuantile θb f z ∈ Icc (0 : ℝ) θb :=
  (quantile_spec hf hpos hπ (projIcc 0 1 zero_le_one z).2).1

private theorem clampedQuantile_eq {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    clampedQuantile θb f z = quantile θb f z := by
  rw [clampedQuantile, projIcc_of_mem _ hz]

include hf hpos hπ in
private theorem continuous_clampedQuantile : Continuous (clampedQuantile θb f) :=
  (continuousOn_quantile hf hpos hπ).comp_continuous continuous_projIcc.subtype_val
    fun z => (projIcc 0 1 zero_le_one z).2

include hf hpos hπ in
private theorem exists_lipschitzWith_clampedQuantile :
    ∃ K, LipschitzWith K (clampedQuantile θb f) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_quantile hf hpos hπ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have h1 := hK.dist_le_mul _ (projIcc 0 1 zero_le_one y).2 _ (projIcc 0 1 zero_le_one z).2
  have h2 : dist ((projIcc 0 1 zero_le_one y : ℝ)) (projIcc 0 1 zero_le_one z) ≤ dist y z := by
    have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul y z
    rwa [NNReal.coe_one, one_mul, Subtype.dist_eq] at this
  calc dist (clampedQuantile θb f y) (clampedQuantile θb f z)
      ≤ K * dist ((projIcc 0 1 zero_le_one y : ℝ)) (projIcc 0 1 zero_le_one z) := h1
    _ ≤ K * dist y z := by gcongr

include hf hpos hπ in
-- The quantile is differentiable on `(0, 1)`, with derivative `1 / f(F⁻¹(z))`.
private theorem hasDerivAt_clampedQuantile {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (clampedQuantile θb f) (f (quantile θb f z))⁻¹ z := by
  obtain ⟨h0, h1⟩ := cumulative_top hf hpos hπ
  obtain ⟨hmem, heq⟩ := quantile_spec hf hpos hπ (Ioo_subset_Icc_self hz)
  have hint : quantile θb f z ∈ Ioo (0 : ℝ) θb := by
    refine ⟨hmem.1.lt_of_ne fun h => ?_, hmem.2.lt_of_ne fun h => ?_⟩
    · rw [← h, cumulative_zero] at heq; linarith [hz.1]
    · rw [h, h1] at heq; linarith [hz.2]
  have hF : HasDerivAt (cumulative f) (f (quantile θb f z)) (quantile θb f z) :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_of_mem hf ⟨le_rfl, h0⟩ hmem)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hint)
      (hf.continuousAt (Icc_mem_nhds hint.1 hint.2))
  have hFq : HasDerivAt (cumulative f) (f (quantile θb f z)) (clampedQuantile θb f z) := by
    rwa [clampedQuantile_eq (Ioo_subset_Icc_self hz)]
  refine hFq.of_local_left_inverse (continuous_clampedQuantile hf hpos hπ).continuousAt
    (hpos _ hmem).ne' ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  rw [clampedQuantile_eq (Ioo_subset_Icc_self hy)]
  exact (quantile_spec hf hpos hπ (Ioo_subset_Icc_self hy)).2

include hf hpos hπ in
-- The virtual value along the quantile is continuous.
private theorem continuous_virtualValue_clampedQuantile :
    Continuous fun z => SingleParameter.virtualValue f 0 θb (integral_eq_one hf hpos hπ)
      (clampedQuantile θb f z) := by
  have hv : ContinuousOn (SingleParameter.virtualValue f 0 θb (integral_eq_one hf hpos hπ))
      (Icc 0 θb) :=
    continuousOn_id.sub ((continuousOn_const.sub (continuousOn_cumulative hf)).div hf
      fun θ hθ => (hpos θ hθ).ne')
  exact hv.comp_continuous (continuous_clampedQuantile hf hpos hπ)
    (clampedQuantile_mem hf hpos hπ)

include hf hpos hπ in
private theorem quantile_lt_iff {z θ : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) θb) :
    quantile θb f z < θ ↔ z < cumulative f θ := by
  rw [← not_le, ← not_le, not_iff_not]
  obtain ⟨hmem, heq⟩ := quantile_spec hf hpos hπ hz
  constructor
  · intro h
    rw [← heq]
    exact (strictMonoOn_cumulative hf hpos).monotoneOn hθ hmem h
  · intro h
    by_contra hlt
    have := strictMonoOn_cumulative hf hpos hmem hθ (not_le.mp hlt)
    linarith

include hf hpos hπ in
-- With a virtual value that crosses zero once, at `θ*`, the positive part of the virtual value
-- along the quantile integrates to at most the optimal revenue: it integrates to the revenue
-- `θ* (1 - F(θ*))` of the posted price `θ*`.
private theorem integral_max_virtualValue_le {θs : ℝ}
    (hs : ∀ θ ∈ Icc (0 : ℝ) θb,
      (θ < θs → SingleParameter.virtualValue f 0 θb (integral_eq_one hf hpos hπ) θ < 0) ∧
        (θs < θ → 0 < SingleParameter.virtualValue f 0 θb (integral_eq_one hf hpos hπ) θ)) :
    ∫ z in (0 : ℝ)..1,
        max (SingleParameter.virtualValue f 0 θb (integral_eq_one hf hpos hπ)
          (clampedQuantile θb f z)) 0 ≤
      (monopolyEnvironment θb).optimalRevenue π := by
  obtain ⟨h0, h1⟩ := cumulative_top hf hpos hπ
  have htop := pos_top hf hpos hπ
  -- The crossing point is a value.
  have hθs : θs ∈ Icc (0 : ℝ) θb := by
    refine ⟨not_lt.mp fun hlt => ?_, not_lt.mp fun hlt => ?_⟩
    · have := (hs 0 ⟨le_rfl, h0⟩).2 hlt
      rw [virtualValue_eq, cumulative_zero, sub_zero, zero_sub, neg_pos] at this
      exact absurd this (not_lt.mpr (one_div_nonneg.mpr (hpos 0 ⟨le_rfl, h0⟩).le))
    · have := (hs θb ⟨h0, le_rfl⟩).1 hlt
      rw [virtualValue_eq, h1, sub_self, zero_div, sub_zero] at this
      linarith
  set zs := cumulative f θs with hzs
  have hzs01 : zs ∈ Icc (0 : ℝ) 1 := by
    have hm := (strictMonoOn_cumulative hf hpos).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [hzs, ← cumulative_zero (f := f)]; exact hm ⟨le_rfl, h0⟩ hθs hθs.1
    · rw [hzs, ← h1]; exact hm hθs ⟨h0, le_rfl⟩ hθs.2
  have hf1 := integral_eq_one hf hpos hπ
  have hcont := continuous_virtualValue_clampedQuantile hf hpos hπ
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun z => max (SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z)) 0)
        volume a b :=
    fun a b => (hcont.max continuous_const).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 zs) (hint zs 1)]
  -- Below `F(θ*)` the virtual value is negative.
  have hlow : ∫ z in (0 : ℝ)..zs,
      max (SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z)) 0 = 0 := by
    have hae : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) zs →
        max (SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z)) 0 =
          (fun _ => (0 : ℝ)) z := by
      have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ zs := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp
          (measure_singleton (μ := (volume : Measure ℝ)) zs)] with z hz
        exact fun h => hz (Set.mem_singleton_iff.mpr h)
      filter_upwards [hne] with z hz hmem
      rw [uIoc_of_le hzs01.1] at hmem
      have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2.trans hzs01.2⟩
      have hlt : z < zs := lt_of_le_of_ne hmem.2 hz
      rw [clampedQuantile_eq hz01]
      have hq := (quantile_lt_iff hf hpos hπ hz01 hθs).mpr hlt
      exact max_eq_right ((hs _ (quantile_spec hf hpos hπ hz01).1).1 hq).le
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  -- Above `F(θ*)` it is positive, and it is the derivative of `(z - 1) F⁻¹(z)`.
  have hhigh : ∫ z in zs..1,
      max (SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z)) 0 =
      ∫ z in zs..1, SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hmem => ?_)
    rw [uIoc_of_le hzs01.2] at hmem
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨hzs01.1.trans hmem.1.le, hmem.2⟩
    rw [clampedQuantile_eq hz01]
    have hq : θs < quantile θb f z := by
      rw [← not_le, quantile_le_iff hf hpos hπ hz01 hθs, not_le]; exact hmem.1
    exact max_eq_left ((hs _ (quantile_spec hf hpos hπ hz01).1).2 hq).le
  have hftc : ∫ z in zs..1, SingleParameter.virtualValue f 0 θb hf1 (clampedQuantile θb f z) =
      (1 - 1) * clampedQuantile θb f 1 - (zs - 1) * clampedQuantile θb f zs := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzs01.2
      ((continuous_id.sub continuous_const).mul
        (continuous_clampedQuantile hf hpos hπ)).continuousOn (fun z hz => ?_)
      (hcont.intervalIntegrable _ _)
    have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨hzs01.1.trans_lt hz.1, hz.2⟩
    have hd := ((hasDerivAt_id z).sub_const 1).mul (hasDerivAt_clampedQuantile hf hpos hπ hz)
    convert hd using 1
    rw [virtualValue_eq, clampedQuantile_eq (Ioo_subset_Icc_self hz),
      (quantile_spec hf hpos hπ (Ioo_subset_Icc_self hz)).2]
    simp only [id]
    ring
  rw [hlow, hhigh, hftc, zero_add, sub_self, zero_mul, zero_sub, clampedQuantile_eq hzs01, hzs,
    quantile_cumulative hf hpos hπ hθs]
  -- The revenue of the posted price `θ*`.
  have hmeas := measure_Icc_eq hf hpos hπ hθs.1 hθs.2 le_rfl
  have hset : {θ : Icc (0 : ℝ) θb | θs ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ θb} =
      {θ : Icc (0 : ℝ) θb | θs ≤ (θ : ℝ)} :=
    Set.ext fun θ => ⟨fun h => h.1, fun h => ⟨h, θ.2.2⟩⟩
  rw [hset, ← intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_mem hf ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩)
    (intervalIntegrable_of_mem hf ⟨le_rfl, h0⟩ hθs)] at hmeas
  have hrev := mul_measureReal_le_optimalRevenue θb θs π
  rw [hmeas] at hrev
  change θs * (cumulative f θb - cumulative f θs) ≤ _ at hrev
  rw [h1] at hrev
  linarith

end Density

/-! ### The comonotonic joint distribution -/

section Joint

variable {G : Type*} [Fintype G] {θb : G → ℝ} {π : ∀ g, ProbabilityMeasure (Icc (0 : ℝ) (θb g))}
  {f : G → ℝ → ℝ} (hf : ∀ g, ContinuousOn (f g) (Icc 0 (θb g)))
  (hpos : ∀ g, ∀ θ ∈ Icc (0 : ℝ) (θb g), 0 < f g θ)
  (hπ : ∀ g, (π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val =
    (volume.restrict (Icc 0 (θb g))).withDensity fun θ => ENNReal.ofReal (f g θ))

-- The type `(F^g)⁻¹(z)` of the comonotonic distribution at the point of `[0, 1]` nearest to `z`.
private noncomputable def comonotonicPoint (z : ℝ) : (g : G) → Icc (0 : ℝ) (θb g) :=
  fun g => ⟨clampedQuantile (θb g) (f g) z, clampedQuantile_mem (hf g) (hpos g) (hπ g) z⟩

omit [Fintype G] in
private theorem continuous_comonotonicPoint : Continuous (comonotonicPoint hf hpos hπ) :=
  continuous_pi fun g => (continuous_clampedQuantile (hf g) (hpos g) (hπ g)).subtype_mk _

private theorem jointExpectedUtility_monopoly
    (p : (g : G) → ProbabilityMeasure GoodAlloc) (θ : (g : G) → Icc (0 : ℝ) (θb g)) :
    jointExpectedUtility (fun g => monopolyEnvironment (θb g)) p θ =
      ∑ g, (θ g : ℝ) * probGood (p g) := by
  simp only [jointExpectedUtility, expectedUtility_monopolyEnvironment]

include hf hpos hπ in
-- Along the comonotonic distribution, the expected payment of a mechanism of the joint
-- environment is at most `R*` (the proof of Proposition 3.1 of Carroll).
private theorem integral_payment_comonotonicPoint_le
    {x : ((g : G) → Icc (0 : ℝ) (θb g)) → (g : G) → ProbabilityMeasure GoodAlloc}
    {t : ((g : G) → Icc (0 : ℝ) (θb g)) → ℝ}
    (h : IsJointMechanism (fun g => monopolyEnvironment (θb g)) x t)
    (hs : ∀ g, ∃ θs, ∀ θ ∈ Icc (0 : ℝ) (θb g),
      (θ < θs → SingleParameter.virtualValue (f g) 0 (θb g)
        (integral_eq_one (hf g) (hpos g) (hπ g)) θ < 0) ∧
        (θs < θ → 0 < SingleParameter.virtualValue (f g) 0 (θb g)
          (integral_eq_one (hf g) (hpos g) (hπ g)) θ)) :
    ∫ z in (0 : ℝ)..1, t (comonotonicPoint hf hpos hπ z) ≤
      separateOptimalRevenue (fun g => monopolyEnvironment (θb g)) π := by
  have hf1 : ∀ g, ∫ t in (0 : ℝ)..θb g, f g t = 1 := fun g => integral_eq_one (hf g) (hpos g) (hπ g)
  set Q := comonotonicPoint hf hpos hπ with hQ
  set q : G → ℝ → ℝ := fun g => clampedQuantile (θb g) (f g) with hq
  set a : G → ℝ → ℝ := fun g z => probGood (x (Q z) g) with ha
  set U : ℝ → ℝ := fun z => ∑ g, q g z * a g z - t (Q z) with hU
  have hQq : ∀ z g, ((Q z g : Icc (0 : ℝ) (θb g)) : ℝ) = q g z := fun _ _ => rfl
  have ha0 : ∀ g z, 0 ≤ a g z := fun g z => probGood_nonneg _
  have ha1 : ∀ g z, a g z ≤ 1 := fun g z => probGood_le_one _
  have hqmem : ∀ g z, q g z ∈ Icc (0 : ℝ) (θb g) := fun g z => (Q z g).2
  -- Incentive compatibility and individual rationality along the curve.
  have hIC : ∀ y z, ∑ g, q g y * a g z - t (Q z) ≤ U y := fun y z => by
    have := h.2.1 (Q y) (Q z)
    simpa only [jointExpectedUtility_monopoly, hQq] using this
  have hIR : ∀ z, 0 ≤ U z := fun z => by
    have := h.2.2 (Q z)
    simpa only [jointExpectedUtility_monopoly, hQq] using this
  have hshift : ∀ y z, ∑ g, q g y * a g z - t (Q z) = U z + ∑ g, (q g y - q g z) * a g z :=
    fun y z => by simp only [hU, sub_mul, Finset.sum_sub_distrib]; ring
  -- The payoff is Lipschitz.
  choose K hK using fun g => exists_lipschitzWith_clampedQuantile (hf g) (hpos g) (hπ g)
  have hstep : ∀ y z, U z - U y ≤ ∑ g, |q g y - q g z| := fun y z => by
    have h1 := hIC y z
    rw [hshift] at h1
    have h2 : ∑ g, -((q g y - q g z) * a g z) ≤ ∑ g, |q g y - q g z| :=
      Finset.sum_le_sum fun g _ => by
        have := ha0 g z
        have := ha1 g z
        have := neg_abs_le (q g y - q g z)
        have := le_abs_self (q g y - q g z)
        nlinarith
    rw [Finset.sum_neg_distrib] at h2
    linarith
  have hULip : LipschitzWith (∑ g, K g) U := LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq, NNReal.coe_sum, Finset.sum_mul]
    have hb : ∑ g, |q g y - q g z| ≤ ∑ g, (K g : ℝ) * dist y z :=
      Finset.sum_le_sum fun g _ => by rw [← Real.dist_eq]; exact (hK g).dist_le_mul y z
    have h1 := hstep y z
    have h2 := hstep z y
    have h3 : ∑ g, |q g z - q g y| = ∑ g, |q g y - q g z| :=
      Finset.sum_congr rfl fun g _ => abs_sub_comm _ _
    rw [abs_le]
    constructor <;> linarith
  -- The envelope theorem: where the payoff is differentiable, its derivative is `∑ q' a`.
  have henv : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ U z →
      deriv U z = ∑ g, (f g (quantile (θb g) (f g) z))⁻¹ * a g z := by
    intro z hz hd
    have hmin : IsMinOn (fun y => U y - ∑ g, q g y * a g z) univ z := fun y _ => by
      have h1 := hIC y z
      have h2 : U z - ∑ g, q g z * a g z = -t (Q z) := by simp only [hU]; ring
      change U z - ∑ g, q g z * a g z ≤ U y - ∑ g, q g y * a g z
      linarith
    have hderiv : HasDerivAt (fun y => U y - ∑ g, q g y * a g z)
        (deriv U z - ∑ g, (f g (quantile (θb g) (f g) z))⁻¹ * a g z) z :=
      hd.hasDerivAt.sub (HasDerivAt.fun_sum fun g _ =>
        (hasDerivAt_clampedQuantile (hf g) (hpos g) (hπ g) hz).mul_const (a g z))
    have := (hmin.isLocalMin univ_mem).hasDerivAt_eq_zero hderiv
    linarith
  -- There, the payment plus the payoff minus `(1 - z) U'` is the virtual surplus, which is at
  -- most the sum of the positive parts of the virtual values.
  set V : ℝ → ℝ := fun z =>
    ∑ g, max (SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z)) 0 with hV
  have hbound : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ U z →
      t (Q z) + U z - (1 - z) * deriv U z ≤ V z := by
    intro z hz hd
    rw [henv z hz hd]
    have hvs : t (Q z) + U z - (1 - z) * ∑ g, (f g (quantile (θb g) (f g) z))⁻¹ * a g z =
        ∑ g, SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z) * a g z := by
      have hvv : ∀ g, SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z) =
          q g z - (1 - z) * (f g (quantile (θb g) (f g) z))⁻¹ := fun g => by
        have hq' : q g z = quantile (θb g) (f g) z := clampedQuantile_eq (Ioo_subset_Icc_self hz)
        rw [virtualValue_eq, hq', (quantile_spec (hf g) (hpos g) (hπ g) (Ioo_subset_Icc_self hz)).2,
          div_eq_mul_inv]
      simp only [hvv, hU, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    rw [hvs]
    refine Finset.sum_le_sum fun g _ => ?_
    have := ha0 g z
    have := ha1 g z
    have := le_max_left (SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z)) 0
    have := le_max_right (SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z)) 0
    nlinarith
  -- Integrability: the payment is measurable and bounded along the curve, the payoff is
  -- Lipschitz, and its derivative is measurable and bounded.
  have hUz : ∀ z, U z = ∑ g, q g z * a g z - t (Q z) := fun _ => rfl
  have htmeas : Measurable fun z => t (Q z) :=
    h.1.comp (continuous_comonotonicPoint hf hpos hπ).measurable
  have hθ0 : 0 ≤ ∑ g, θb g := Finset.sum_nonneg fun g _ => (hqmem g 0).1.trans (hqmem g 0).2
  have hbd : ∀ z, |t (Q z)| ≤ U 0 + ∑ g, θb g := fun z => by
    have h1 := hIC 0 z
    have h2 : 0 ≤ ∑ g, q g 0 * a g z :=
      Finset.sum_nonneg fun g _ => mul_nonneg (hqmem g 0).1 (ha0 g z)
    have h3 : ∑ g, q g z * a g z ≤ ∑ g, θb g := Finset.sum_le_sum fun g _ =>
      calc q g z * a g z ≤ q g z * 1 := mul_le_mul_of_nonneg_left (ha1 g z) (hqmem g z).1
        _ ≤ θb g := by rw [mul_one]; exact (hqmem g z).2
    have h4 := hIR z
    have h5 := hIR 0
    rw [hUz z] at h4
    rw [abs_le]
    constructor <;> linarith
  have htint : IntervalIntegrable (fun z => t (Q z)) volume 0 1 :=
    (intervalIntegrable_const (c := U 0 + ∑ g, θb g)).mono_fun' htmeas.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hbd z)
  have hUcont : Continuous U := hULip.continuous
  have hdUint : IntervalIntegrable (deriv U) volume 0 1 :=
    (intervalIntegrable_const (c := ((∑ g, K g : ℝ≥0) : ℝ))).mono_fun'
      (measurable_deriv U).aestronglyMeasurable
      (ae_of_all _ fun z => norm_deriv_le_of_lipschitz hULip)
  have hmulint : IntervalIntegrable (fun z => (1 - z) * deriv U z) volume 0 1 :=
    hdUint.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hAint : IntervalIntegrable (fun z => t (Q z) + U z - (1 - z) * deriv U z) volume 0 1 :=
    (htint.add (hUcont.intervalIntegrable 0 1)).sub hmulint
  have hBint : IntervalIntegrable (fun z => (1 - z) * deriv U z - U z) volume 0 1 :=
    hmulint.sub (hUcont.intervalIntegrable 0 1)
  have hVcont : ∀ g, Continuous fun z =>
      max (SingleParameter.virtualValue (f g) 0 (θb g) (hf1 g) (q g z)) 0 := fun g =>
    (continuous_virtualValue_clampedQuantile (hf g) (hpos g) (hπ g)).max continuous_const
  have hsplit : ∫ z in (0 : ℝ)..1, t (Q z) =
      (∫ z in (0 : ℝ)..1, (t (Q z) + U z - (1 - z) * deriv U z)) +
        ∫ z in (0 : ℝ)..1, ((1 - z) * deriv U z - U z) := by
    rw [← intervalIntegral.integral_add hAint hBint]
    congr 1
    funext z
    ring
  -- `∫_0^1 ((1 - z) U' - U) = -U(0)`, the fundamental theorem of calculus for the absolutely
  -- continuous `(1 - z) U(z)`.
  have hB : ∫ z in (0 : ℝ)..1, ((1 - z) * deriv U z - U z) = -U 0 := by
    have hlin : LipschitzWith 1 fun z : ℝ => 1 - z := LipschitzWith.of_dist_le_mul fun y z => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show (1 - y) - (1 - z) = -(y - z) by ring, abs_neg]
    have hψ : AbsolutelyContinuousOnInterval (fun z => (1 - z) * U z) 0 1 :=
      (hlin.lipschitzOnWith.absolutelyContinuousOnInterval).mul
        hULip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hae : ∀ᵐ z ∂volume, z ∈ Ι (0 : ℝ) 1 →
        deriv (fun z => (1 - z) * U z) z = (1 - z) * deriv U z - U z := by
      filter_upwards [hULip.ae_differentiableAt_real] with z hz _
      rw [(((hasDerivAt_id' z).const_sub 1).fun_mul hz.hasDerivAt).deriv]
      ring
    rw [← intervalIntegral.integral_congr_ae hae, hψ.integral_deriv_eq_sub]
    ring
  -- `∫_0^1 (t + U - (1 - z) U') ≤ ∫_0^1 V`.
  have hA : ∫ z in (0 : ℝ)..1, (t (Q z) + U z - (1 - z) * deriv U z) ≤ ∫ z in (0 : ℝ)..1, V z := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hAint
      ((continuous_finsetSum _ fun g _ => hVcont g).intervalIntegrable 0 1) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hULip.ae_differentiableAt_real] with z hz hd
    exact hbound z hz hd
  -- `∫_0^1 V ≤ R*`, component by component.
  have hVle : ∫ z in (0 : ℝ)..1, V z ≤
      separateOptimalRevenue (fun g => monopolyEnvironment (θb g)) π := by
    simp only [hV]
    rw [intervalIntegral.integral_finsetSum fun g _ => (hVcont g).intervalIntegrable 0 1,
      separateOptimalRevenue]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨θs, hθs⟩ := hs g
    exact integral_max_virtualValue_le (hf g) (hpos g) (hπ g) hθs
  rw [hsplit, hB]
  have := hIR 0
  linarith

omit [Fintype G] in
private theorem measurableEmbedding_coe [Countable G] :
    MeasurableEmbedding fun (θ : (g : G) → Icc (0 : ℝ) (θb g)) (g : G) => (θ g : ℝ) :=
  (Topology.IsClosedEmbedding.piMap fun _ =>
    isClosed_Icc.isClosedEmbedding_subtypeVal).measurableEmbedding

private instance isProbabilityMeasure_restrict_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

include hf hpos hπ in
omit [Fintype G] in
-- On `(0, 1)`, the coordinates of the curve are the quantile functions of the `π^g`.
private theorem clampedQuantile_ae_eq_cdfQuantile (g : G) :
    (fun z => clampedQuantile (θb g) (f g) z) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      ProbabilityTheory.cdfQuantile ((π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [clampedQuantile_eq (Ioo_subset_Icc_self hz),
    cdfQuantile_eq_quantile (hf g) (hpos g) (hπ g) hz]

omit [Fintype G] in
-- The comonotonic distribution has the marginal `π^g` on each `Θ^g`, by inverse transform
-- sampling.
private theorem map_comonotonicPoint_eval [Countable G] (g : G) :
    ((volume.restrict (Icc (0 : ℝ) 1)).map (comonotonicPoint hf hpos hπ)).map (fun θ => θ g) =
      (π g : Measure (Icc (0 : ℝ) (θb g))) := by
  have hQ := (continuous_comonotonicPoint hf hpos hπ).measurable
  have hemb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) (θb g) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hval : ((volume.restrict (Icc (0 : ℝ) 1)).map
      (fun z => comonotonicPoint hf hpos hπ z g)).map Subtype.val =
        (π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val := by
    rw [Measure.map_map hemb.measurable (measurable_pi_iff.mp hQ g)]
    calc _ = (volume.restrict (Icc (0 : ℝ) 1)).map (ProbabilityTheory.cdfQuantile
            ((π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val)) :=
          Measure.map_congr (clampedQuantile_ae_eq_cdfQuantile hf hpos hπ g)
      _ = _ := ProbabilityTheory.map_cdfQuantile_restrict_Icc _
  rw [Measure.map_map (measurable_pi_apply g) hQ,
    ← hemb.comap_map (π g : Measure (Icc (0 : ℝ) (θb g))), ← hval, hemb.comap_map]
  rfl

include hf hpos hπ in
/-- **Separate sales are optimal for comonotonic values.** Let $G$ be a finite set of goods, and
for each good $g$ consider the monopoly application of joint screening with known marginals:
values $\theta^g \in \Theta^g = [0, \bar\theta^g]$, allocations $x^g \in X^g = \{0, 1\}$ and the
utility $u^g(x^g, \theta^g) = \theta^g x^g$. Let $\pi^g$ be a probability distribution on
$\Theta^g$ with a density $f^g$ that is continuous and positive on $[0, \bar\theta^g]$, with
distribution function $F^g(\theta) = \int_0^\theta f^g$, and suppose that there is
$\theta^{\ast g}$ such that the virtual value $\theta^g - (1 - F^g(\theta^g))/f^g(\theta^g)$ is
negative for $\theta^g < \theta^{\ast g}$ and positive for $\theta^g > \theta^{\ast g}$. Let $\Pi$
be the set of probability distributions on $\Theta = \prod_g \Theta^g$ with marginal $\pi^g$ on
each $\Theta^g$, and $R^\ast = \sum_g R^{\ast g}$, where $R^{\ast g}$ is the supremum of the
expected payments of the mechanisms of the problem $(\Theta^g, X^g, u^g, \pi^g)$. A mechanism of
the joint environment is a pair $(x, t)$ of an allocation rule $x$, which gives each type
$\theta \in \Theta$ a probability distribution on $X^g$ for each good $g$, and a measurable
payment rule $t$, with incentive compatibility and individual rationality for the utility
$\sum_g u^g(x^g, \theta^g)$; it earns $\mathbb{E}_\pi[t(\theta)]$ under $\pi$.

Then under the comonotonic joint distribution $\pi \in \Pi$, the distribution of
$((F^1)^{-1}(V), \dots, (F^G)^{-1}(V))$ for $V$ uniform on $[0, 1]$, with
$(F^g)^{-1}(V) = \inf \{\theta : V \le F^g(\theta)\}$, no mechanism of the joint environment earns
more than $R^\ast$. Here $\pi$ is the probability distribution on $\Theta$ whose
image in $\mathbb{R}^G$ is that distribution: one exists, and each one lies in $\Pi$ and satisfies
the bound.

Source: G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica*
85(2) (2017), 453–488 (the version read: the published version, on the author's page),
Section 2.3, the benchmark monopoly application, and Section 3.2, the comonotonic distribution and
Proposition 3.1, with its proof in the Appendix, which is stated there for that application,
with continuous positive densities
and virtual values that cross zero once. -/
theorem comonotonic_mem_marginalSet_and_integral_le_separateOptimalRevenue
    (hs : ∀ g, ∃ θs, ∀ θ ∈ Icc (0 : ℝ) (θb g),
      (θ < θs → SingleParameter.virtualValue (f g) 0 (θb g)
        (integral_eq_one (hf g) (hpos g) (hπ g)) θ < 0) ∧
        (θs < θ → 0 < SingleParameter.virtualValue (f g) 0 (θb g)
          (integral_eq_one (hf g) (hpos g) (hπ g)) θ)) :
    (∃ μ : ProbabilityMeasure ((g : G) → Icc (0 : ℝ) (θb g)),
        (μ : Measure ((g : G) → Icc (0 : ℝ) (θb g))).map (fun θ g => (θ g : ℝ)) =
          (volume.restrict (Icc (0 : ℝ) 1)).map fun z g => ProbabilityTheory.cdfQuantile
            ((π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val) z) ∧
    ∀ μ : ProbabilityMeasure ((g : G) → Icc (0 : ℝ) (θb g)),
      (μ : Measure ((g : G) → Icc (0 : ℝ) (θb g))).map (fun θ g => (θ g : ℝ)) =
          (volume.restrict (Icc (0 : ℝ) 1)).map (fun z g => ProbabilityTheory.cdfQuantile
            ((π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val) z) →
        μ ∈ marginalSet π ∧
        ∀ x t, IsJointMechanism (fun g => monopolyEnvironment (θb g)) x t →
          ∫ θ, t θ ∂(μ : Measure ((g : G) → Icc (0 : ℝ) (θb g))) ≤
            separateOptimalRevenue (fun g => monopolyEnvironment (θb g)) π := by
  have hQ := (continuous_comonotonicPoint hf hpos hπ).measurable
  set μ₀ : Measure ((g : G) → Icc (0 : ℝ) (θb g)) :=
    (volume.restrict (Icc (0 : ℝ) 1)).map (comonotonicPoint hf hpos hπ) with hμ₀
  have hprob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hlaw : μ₀.map (fun θ g => (θ g : ℝ)) =
      (volume.restrict (Icc (0 : ℝ) 1)).map fun z g =>
        ProbabilityTheory.cdfQuantile ((π g : Measure (Icc (0 : ℝ) (θb g))).map Subtype.val) z := by
    rw [hμ₀, Measure.map_map measurableEmbedding_coe.measurable hQ]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.mpr fun g => clampedQuantile_ae_eq_cdfQuantile hf hpos hπ g]
      with z hz
    funext g
    exact hz g
  refine ⟨⟨⟨μ₀, hprob⟩, hlaw⟩, fun μ hμ => ?_⟩
  have heq : (μ : Measure ((g : G) → Icc (0 : ℝ) (θb g))) = μ₀ := by
    rw [← measurableEmbedding_coe.comap_map (μ : Measure ((g : G) → Icc (0 : ℝ) (θb g))), hμ,
      ← hlaw, measurableEmbedding_coe.comap_map]
  refine ⟨fun g => ?_, fun x t h => ?_⟩
  · rw [heq]
    exact map_comonotonicPoint_eval hf hpos hπ g
  · have h1 : ∫ θ, t θ ∂μ₀ = ∫ z, t (comonotonicPoint hf hpos hπ z)
        ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
      integral_map hQ.aemeasurable h.1.aestronglyMeasurable
    have h2 : ∫ z, t (comonotonicPoint hf hpos hπ z) ∂(volume.restrict (Icc (0 : ℝ) 1)) =
        ∫ z in (0 : ℝ)..1, t (comonotonicPoint hf hpos hπ z) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    rw [heq, h1, h2]
    exact integral_payment_comonotonicPoint_le hf hpos hπ h hs

end Joint

end Domains.Economics.MechanismDesign.SeparateSalesComonotonic
