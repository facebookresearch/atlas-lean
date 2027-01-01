/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.QuantileFixedPoint
import Mathlib.Tactic

/-!
# Quantile dynamic programming: tests

For the real bounds below, take `r₀ ≤ r₁`, `0 ≤ γ < 1` and `N ≥ 1`. Unless specified otherwise, `η⋆`
denotes a fixed point of the distributional Bellman operator carried by `[r₀/(1 - γ), r₁/(1 - γ)]`
for rewards in `[r₀, r₁]`.

* A Bernoulli law on `{0, 1}` and `N = 1`: its distance to its quantile projection is at most
  `1/2`.
* `γ = 0` and any kernel with rewards in `[r₀, r₁]`: the operator does not depend on its argument,
  so `𝒯η₀` is a fixed point `η⋆` and `Π_N 𝒯η₀` a fixed point `η̂` of the projected operator,
  given explicitly; they are within `(r₁ - r₀)/(2N)`.
* Constant rewards (`r₀ = r₁`): every fixed point of the projected operator is `η⋆`, so the
  projection loses nothing.
* One projected step from `η⋆` moves it by at most `(r₁ - r₀)/(2N(1 - γ))`.
* A concrete fixed point with `γ = 1/2`: with one state, one action and fair coin rewards in `{0,
  1}`, the uniform law on `[0, 2]` is a fixed point of `𝒯^π`. For `G` uniform on `[0, 2]`
  independently of `R`, the conditional laws of `R + G/2` given `R = 0` and `R = 1` are uniform on
  `[0, 1]` and `[1, 2]`, respectively. Their equal mixture is uniform on `[0, 2]`. Every fixed point
  of `Π_N 𝒯^π` is within `2/N` of it.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.QuantileFixedPointTests

open MeasureTheory Set Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.QuantileFixedPoint
  Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
  MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
  MathlibExt.Probability.QuantileProjection
open scoped ENNReal NNReal

/-! ### A Bernoulli law -/

-- The law giving `0` and `1` the probability `1/2` each.
private noncomputable def bernoulliHalf : ProbabilityMeasure ℝ :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1, ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩⟩

example : wasserstein 1 (quantileProj 1 bernoulliHalf) bernoulliHalf ≤ ENNReal.ofReal (1 / 2) := by
  have hν : ∀ᵐ t ∂(bernoulliHalf : Measure ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) :
      Measure ℝ) {t | t ∉ Icc (0 : ℝ) 1} = 0
    simp
  have h := (wasserstein_quantileProj_le 1 hν).1
  norm_num at h ⊢
  exact h

/-! ### The case `γ = 0`: explicit fixed points -/

variable {X A : Type*} [MeasurableSpace X] [Fintype X] [Fintype A] [MeasurableSingletonClass X]

-- With `γ = 0` the operator does not depend on its argument.
private theorem distBellman_zero (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A)
    (η η' : ReturnDistribution X A) : distBellman κ π 0 η = distBellman κ π 0 η' := by
  have h : ∀ ν : ProbabilityMeasure ℝ, ν.map (0 * ·) = ⟨Measure.dirac 0, inferInstance⟩ := by
    intro ν
    apply Subtype.ext
    change Measure.map (fun x : ℝ ↦ 0 * x) (ν : Measure ℝ) = Measure.dirac 0
    simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
  unfold distBellman
  simp only [h]

example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A) {r₀ r₁ : ℝ}
    (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁) (N : ℕ) [NeZero N]
    (η₀ : ReturnDistribution X A) (h₀ : IsCarriedBy η₀ r₀ r₁) :
    maximalWasserstein 1 ((distBellman κ π 0 η₀).quantileProjection N) (distBellman κ π 0 η₀) ≤
      ENNReal.ofReal ((r₁ - r₀) / (2 * N)) := by
  have h₀' : IsCarriedBy η₀ (r₀ / (1 - 0)) (r₁ / (1 - 0)) := by simpa using h₀
  have hfix : distBellman κ π 0 (distBellman κ π 0 η₀) = distBellman κ π 0 η₀ :=
    distBellman_zero κ π _ η₀
  have hs := isCarriedBy_distBellman κ π le_rfl zero_lt_one hr h₀'
  have hTh : (distBellman κ π 0 ((distBellman κ π 0 η₀).quantileProjection N)).quantileProjection
      N = (distBellman κ π 0 η₀).quantileProjection N := by
    rw [distBellman_zero κ π _ η₀]
  have h := ((maximalWasserstein_quantile_le κ π le_rfl zero_lt_one hr N hfix hs).2.1 _ hTh).2.1
  simpa using h

/-! ### Constant rewards: the projection loses nothing -/

example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A) {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc c c) (N : ℕ) [NeZero N]
    {ηs : ReturnDistribution X A} (hfix : distBellman κ π γ ηs = ηs)
    (hs : IsCarriedBy ηs (c / (1 - γ)) (c / (1 - γ))) (ηh : ReturnDistribution X A)
    (hTh : (distBellman κ π γ ηh).quantileProjection N = ηh) : ηh = ηs := by
  have h := ((maximalWasserstein_quantile_le κ π hγ0 hγ1 hr N hfix hs).2.1 ηh hTh).2.1
  rw [sub_self, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  exact eq_of_maximalWasserstein_eq_zero le_rfl h

/-! ### One projected step from the fixed point -/

example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A) {γ r₀ r₁ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁) (N : ℕ)
    [NeZero N] {ηs : ReturnDistribution X A} (hfix : distBellman κ π γ ηs = ηs)
    (hs : IsCarriedBy ηs (r₀ / (1 - γ)) (r₁ / (1 - γ))) :
    maximalWasserstein 1 ((distBellman κ π γ ηs).quantileProjection N) ηs ≤
      ENNReal.ofReal ((r₁ - r₀) / (2 * N * (1 - γ))) := by
  have h := (maximalWasserstein_quantile_le κ π hγ0 hγ1 hr N hfix hs).1 ηs hs 1
  simp only [Function.iterate_one, pow_one, maximalWasserstein_self one_pos, mul_zero,
    zero_add] at h
  refine h.trans (le_of_eq ?_)
  have h1γ : 1 - γ ≠ 0 := by linarith
  congr 1
  field_simp

/-! ### A concrete fixed point with `γ = 1/2`: fair coin rewards -/

-- One state, one action, and a fair coin reward in `{0, 1}`.
private noncomputable def coinKernel : RewardTransitionKernel Unit Unit where
  law _ _ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ()) + (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), ())
  isProbabilityMeasure_law _ _ := ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private theorem coinKernel_law (x a : Unit) : coinKernel.law x a =
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ()) + (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), ()) :=
  rfl

private noncomputable def coinPolicy : Simplex.StochasticPolicy Unit Unit :=
  Simplex.StochasticPolicy.ofDet fun _ ↦ ()

-- The uniform law on `[0, 2]`.
private noncomputable def uniform02 : ProbabilityMeasure ℝ :=
  ⟨(1 / 2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 2), ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ENNReal.ofReal_ofNat]
    exact ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩⟩

private theorem pairWeight_coin :
    pairWeight coinKernel coinPolicy () () ((), ()) = 1 := by
  have h1 := (coinKernel.transitionProb_stochastic (fun _ _ ↦ 0)).2 () ()
  have h2 := coinPolicy.sum_prob ()
  simp only [Fintype.sum_unique] at h1 h2
  apply NNReal.eq
  change coinKernel.transitionProb () () () * coinPolicy.prob () () = 1
  rw [show coinKernel.transitionProb () () () = 1 from h1, h2, mul_one]

private theorem nextRewardLaw_coin :
    (nextRewardLaw coinKernel () () () : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  have h1 := (coinKernel.transitionProb_stochastic (fun _ _ ↦ 0)).2 () ()
  simp only [Fintype.sum_unique] at h1
  have hP : coinKernel.transitionProb () () () ≠ 0 := by
    change coinKernel.transitionProb () () () = 1 at h1
    rw [h1]
    exact one_ne_zero
  simp only [nextRewardLaw, hP, ↓reduceDIte]
  have hU : Prod.snd ⁻¹' ({()} : Set Unit) = (univ : Set (ℝ × Unit)) :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  change (ProbabilityTheory.cond (coinKernel.law () ()) (Prod.snd ⁻¹' ({()} : Set Unit))).fst = _
  rw [hU, ProbabilityTheory.cond_univ]
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ()) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), ())).fst = _
  rw [Measure.fst_add, Measure.fst, Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac, Measure.map_dirac]

-- `(S_{1/2})_#` of the uniform law on `[0, 2]` is the uniform law on `[0, 1]`.
private theorem map_half_uniform02 :
    Measure.map (fun x : ℝ ↦ 1 / 2 * x) (uniform02 : Measure ℝ) = volume.restrict (Icc 0 1) := by
  have hf : Measurable fun x : ℝ ↦ 1 / 2 * x := measurable_const_mul _
  have hpre : (fun x : ℝ ↦ 1 / 2 * x) ⁻¹' Icc 0 1 = Icc 0 2 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  change Measure.map _ ((1 / 2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 2)) = _
  rw [Measure.map_smul _ hf.aemeasurable, ← hpre, ← Measure.restrict_map hf measurableSet_Icc,
    Real.map_volume_mul_left (by norm_num), Measure.restrict_smul, smul_smul]
  norm_num
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

-- For `G` uniform on `[0, 2]` independently of the fair coin `R`, the law of `R + G/2` is the equal
-- mixture of the uniform laws on `[0, 1]` and `[1, 2]`, hence uniform on `[0, 2]`.
private theorem distBellman_coin :
    distBellman coinKernel coinPolicy (1 / 2) (fun _ _ ↦ uniform02) = fun _ _ ↦ uniform02 := by
  funext x a
  apply Subtype.ext
  change ∑ p : Unit × Unit, (pairWeight coinKernel coinPolicy x a p) •
    ((nextRewardLaw coinKernel x a p.1 : Measure ℝ) ∗
      Measure.map (fun t ↦ 1 / 2 * t) (uniform02 : Measure ℝ)) = (uniform02 : Measure ℝ)
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  change pairWeight coinKernel coinPolicy () () ((), ()) • ((nextRewardLaw coinKernel () () () :
    Measure ℝ) ∗ Measure.map (fun t ↦ 1 / 2 * t) (uniform02 : Measure ℝ)) = _
  rw [pairWeight_coin, one_smul, nextRewardLaw_coin, map_half_uniform02, Measure.add_conv,
    Measure.conv_smul_left, Measure.conv_smul_left, Measure.dirac_conv, Measure.dirac_conv]
  have h0 : Measure.map (fun y : ℝ ↦ 0 + y) (volume.restrict (Icc 0 1)) =
      volume.restrict (Icc 0 1) := by simp
  have hg : Measurable fun y : ℝ ↦ 1 + y := measurable_const_add 1
  have hpre : (fun y : ℝ ↦ 1 + y) ⁻¹' Icc 1 2 = Icc 0 1 := by
    ext y
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 : Measure.map (fun y : ℝ ↦ 1 + y) (volume.restrict (Icc 0 1)) =
      volume.restrict (Icc 1 2) := by
    rw [← hpre, ← Measure.restrict_map hg measurableSet_Icc,
      (measurePreserving_add_left volume (1 : ℝ)).map_eq]
  have hu := Measure.restrict_union_add_inter (μ := (volume : Measure ℝ)) (Icc (0 : ℝ) 1)
    (measurableSet_Icc (a := (1 : ℝ)) (b := 2))
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), Icc_inter_Icc, max_eq_right zero_le_one,
    min_eq_left one_le_two, Icc_self, Measure.restrict_eq_zero.2 Real.volume_singleton,
    add_zero] at hu
  rw [h0, h1, ← smul_add, ← hu]
  rfl

example (N : ℕ) [NeZero N] (ηh : ReturnDistribution Unit Unit)
    (hTh : (distBellman coinKernel coinPolicy (1 / 2) ηh).quantileProjection N = ηh) :
    maximalWasserstein 1 ηh (fun _ _ ↦ uniform02) ≤ ENNReal.ofReal (2 / N) := by
  have hr : ∀ x a, ∀ᵐ z ∂(coinKernel.law x a), z.1 ∈ Icc (0 : ℝ) 1 := fun x a ↦ by
    rw [coinKernel_law]
    have hm : MeasurableSet {z : ℝ × Unit | z.1 ∈ Icc (0 : ℝ) 1} := measurable_fst measurableSet_Icc
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ((ae_dirac_iff hm).2 ?_) _,
      Measure.ae_smul_measure ((ae_dirac_iff hm).2 ?_) _⟩ <;> norm_num
  have hs : IsCarriedBy (fun _ _ ↦ uniform02 : ReturnDistribution Unit Unit)
      (0 / (1 - 1 / 2)) (1 / (1 - 1 / 2)) := fun _ _ ↦ by
    change ∀ᵐ t ∂((1 / 2 : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) 2)), t ∈ _
    rw [show (0 : ℝ) / (1 - 1 / 2) = 0 by norm_num, show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have h := ((maximalWasserstein_quantile_le coinKernel coinPolicy (by norm_num) (by norm_num) hr
    N distBellman_coin hs).2.1 ηh hTh).2.1
  refine h.trans (le_of_eq ?_)
  congr 1
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

end CSLibExtTest.Algorithms.Lean.MDP.QuantileFixedPointTests
