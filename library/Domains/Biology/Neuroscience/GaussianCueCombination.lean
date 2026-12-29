/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.MetaAnalysis
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-likelihood combination of independent Gaussian cues

## Main results

* `WantedExt.Biology.GaussianCueCombinationWanted.maximum_likelihood_gaussian_cue_combination`
  proves pointwise likelihood uniqueness, the Gaussian law and unbiasedness, and optimal variance
  for independent Gaussian cues with positive standard deviations.

## References

M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a
statistically optimal fashion", Nature 415 (2002), 429–433,
https://doi.org/10.1038/415429a, Equations 1–3, pp. 429–430, and the lowest-variance
property on p. 430.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.GaussianCueCombination

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis

private theorem likelihood_maximum {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (x : Fin n → ℝ) (s : ℝ) :
    let m := ∑ i, inverseVarianceWeights v i * x i
    (∏ i, gaussianPDFReal s (Real.toNNReal (v i)) (x i)) ≤
        ∏ i, gaussianPDFReal m (Real.toNNReal (v i)) (x i) ∧
      ((∏ i, gaussianPDFReal s (Real.toNNReal (v i)) (x i)) =
        ∏ i, gaussianPDFReal m (Real.toNNReal (v i)) (x i) ↔ s = m) := by
  classical
  let T := ∑ i, (v i)⁻¹
  let m := ∑ i, inverseVarianceWeights v i * x i
  let Q := fun t : ℝ => ∑ i, (v i)⁻¹ * (x i - t) ^ 2
  have hT : 0 < T := Finset.sum_pos' (fun i _ => (inv_pos.mpr (hv i)).le)
    ⟨⟨0, hn⟩, Finset.mem_univ _, inv_pos.mpr (hv _)⟩
  have hm : (∑ i, (v i)⁻¹ * x i) = T * m := by
    dsimp [m]
    rw [sum_inverseVarianceWeights_mul]
    change (∑ i, (v i)⁻¹ * x i) = T * ((∑ i, (v i)⁻¹ * x i) / T)
    field_simp [hT.ne']
  have hcenter : (∑ i, (v i)⁻¹ * (x i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ i, (v i)⁻¹ * x i) - T * m = 0
    rw [hm, sub_self]
  have hgap : Q s = Q m + T * (s - m) ^ 2 := by
    have hterm : ∀ i, (v i)⁻¹ * (x i - s) ^ 2 =
        (v i)⁻¹ * (x i - m) ^ 2 + (v i)⁻¹ * (s - m) ^ 2 -
          2 * (s - m) * ((v i)⁻¹ * (x i - m)) := fun i => by ring
    simp only [Q, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hcenter, mul_zero, sub_zero, T]
  let C := ∏ i, (Real.sqrt (2 * Real.pi * v i))⁻¹
  have hC : 0 < C := by
    apply Finset.prod_pos
    intro i _
    exact inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (mul_pos (by positivity) Real.pi_pos) (hv i)))
  have hL : ∀ t : ℝ, (∏ i, gaussianPDFReal t (Real.toNNReal (v i)) (x i)) =
      C * Real.exp (-Q t / 2) := by
    intro t
    simp only [gaussianPDFReal, Real.coe_toNNReal _ (hv _).le,
      Finset.prod_mul_distrib]
    congr 1
    rw [← Real.exp_sum]
    congr 1
    calc
      (∑ i, -(x i - t) ^ 2 / (2 * v i)) =
          ∑ i, -((v i)⁻¹ * (x i - t) ^ 2) / 2 := by
            apply Finset.sum_congr rfl
            intro i _
            field_simp
      _ = -Q t / 2 := by rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  dsimp only
  change (∏ i, gaussianPDFReal s (Real.toNNReal (v i)) (x i)) ≤
      (∏ i, gaussianPDFReal m (Real.toNNReal (v i)) (x i)) ∧ _
  rw [hL s, hL m]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hT.le (sq_nonneg (s - m))]
  · constructor
    · intro h
      have he := Real.exp_injective (mul_left_cancel₀ hC.ne' h)
      have hz : (s - m) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro h
      change s = m at h
      rw [h]

end Domains.Biology.Neuroscience.GaussianCueCombination

namespace WantedExt.Biology.GaussianCueCombinationWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open Domains.Biology.Neuroscience.GaussianCueCombination

/-- Maximum-likelihood combination of independent Gaussian cues. On a probability space,
let `n ≥ 1`, let `S` be the true environmental parameter, and let the independent errors
`ε i` have laws `N(0, σ i ^ 2)` with `σ i > 0`. Set `X i = S + ε i`, use the normalized
inverse-variance weights, and form their weighted estimate. For each observation outcome,
this estimate uniquely maximizes the product of the Gaussian densities over all real
candidate parameters. It is unbiased and Gaussian with variance `(∑ i, (σ i ^ 2)⁻¹)⁻¹`.
For `n ≥ 2`, this variance is strictly smaller than every cue variance; for two distinct
cues `V` and `H` when `n = 2`, it equals
`σ V ^ 2 * σ H ^ 2 / (σ V ^ 2 + σ H ^ 2)`. Every real coefficient vector summing to one
gives an unbiased linear estimate with variance at least that of this estimate.
`HasLaw` includes almost-everywhere measurability; the second parameter of `gaussianReal`
and `gaussianPDFReal` is the nonnegative variance.

Source: M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a
statistically optimal fashion", Nature 415 (2002), 429–433,
https://doi.org/10.1038/415429a, Equations 1–3, pp. 429–430, and the lowest-variance
property on p. 430. -/
public theorem maximum_likelihood_gaussian_cue_combination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 0 < n) (S : ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (ε : Fin n → Ω → ℝ)
    (hlaw : ∀ i, HasLaw (ε i) (gaussianReal 0 (Real.toNNReal (σ i ^ 2))) P)
    (hind : iIndepFun ε P) :
    let X : Fin n → Ω → ℝ := fun i ω => S + ε i ω
    let w := inverseVarianceWeights (fun i => σ i ^ 2)
    let estimate : Ω → ℝ := fun ω => ∑ i, w i * X i ω
    let combinedVariance : ℝ := (∑ i, (σ i ^ 2)⁻¹)⁻¹
    let likelihood : (Fin n → ℝ) → ℝ → ℝ :=
      fun x s => ∏ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i)
    (∀ ω s,
      likelihood (fun i => X i ω) s ≤ likelihood (fun i => X i ω) (estimate ω) ∧
      (likelihood (fun i => X i ω) s = likelihood (fun i => X i ω) (estimate ω) ↔
        s = estimate ω)) ∧
    (∫ ω, estimate ω ∂P) = S ∧
    HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P ∧
    Var[estimate; P] = combinedVariance ∧
    (2 ≤ n → ∀ i, combinedVariance < σ i ^ 2) ∧
    (n = 2 → ∀ V H : Fin n, V ≠ H →
      combinedVariance = (σ V ^ 2 * σ H ^ 2) / (σ V ^ 2 + σ H ^ 2)) ∧
    (∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      let linearEstimate : Ω → ℝ := fun ω => ∑ i, a i * X i ω
      (∫ ω, linearEstimate ω ∂P) = S ∧ Var[estimate; P] ≤ Var[linearEstimate; P])
    := by
  classical
  let X : Fin n → Ω → ℝ := fun i ω => S + ε i ω
  let w := inverseVarianceWeights (fun i => σ i ^ 2)
  let estimate : Ω → ℝ := fun ω => ∑ i, w i * X i ω
  let combinedVariance : ℝ := (∑ i, (σ i ^ 2)⁻¹)⁻¹
  let likelihood : (Fin n → ℝ) → ℝ → ℝ :=
    fun x s => ∏ i, gaussianPDFReal s (Real.toNNReal (σ i ^ 2)) (x i)
  change (∀ ω s, likelihood (fun i => X i ω) s ≤
      likelihood (fun i => X i ω) (estimate ω) ∧
      (likelihood (fun i => X i ω) s = likelihood (fun i => X i ω) (estimate ω) ↔
        s = estimate ω)) ∧
    (∫ ω, estimate ω ∂P) = S ∧
    HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P ∧
    Var[estimate; P] = combinedVariance ∧
    (2 ≤ n → ∀ i, combinedVariance < σ i ^ 2) ∧
    (n = 2 → ∀ V H : Fin n, V ≠ H →
      combinedVariance = (σ V ^ 2 * σ H ^ 2) / (σ V ^ 2 + σ H ^ 2)) ∧
    (∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      (∫ ω, (∑ i, a i * X i ω) ∂P) = S ∧
        Var[estimate; P] ≤ Var[fun ω => ∑ i, a i * X i ω; P])
  have hv : ∀ i, 0 < σ i ^ 2 := fun i => pow_pos (hσ i) 2
  have hXlaw : ∀ i, HasLaw (X i) (gaussianReal S (Real.toNNReal (σ i ^ 2))) P :=
    fun i => by simpa [X] using gaussianReal_const_add (hlaw i) S
  have hXmem : ∀ i, MemLp (X i) 2 P :=
    fun i => (hXlaw i).memLp (memLp_id_gaussianReal 2)
  have hXind : iIndepFun X P :=
    hind.comp (fun _ x => S + x) fun _ => measurable_const_add S
  have hXmean : ∀ i, (∫ ω, X i ω ∂P) = S := fun i => by
    rw [(hXlaw i).integral_eq, integral_id_gaussianReal]
  have hXvar : ∀ i, Var[X i; P] = σ i ^ 2 := fun i => by
    rw [(hXlaw i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (hv i).le]
  have hw : (∑ i, w i) = 1 := sum_inverseVarianceWeights hv hn
  have hmean : ∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      (∫ ω, (∑ i, a i * X i ω) ∂P) = S := by
    intro a ha
    rw [integral_finsetSum _ fun i _ => ((hXmem i).integrable one_le_two).const_mul (a i)]
    simp_rw [integral_const_mul, hXmean]
    rw [← Finset.sum_mul, ha, one_mul]
  have hopt : ∀ a : Fin n → ℝ, (∑ i, a i) = 1 →
      Var[estimate; P] = combinedVariance ∧
        combinedVariance ≤ Var[fun ω => ∑ i, a i * X i ω; P] := by
    intro a ha
    have h := variance_inverseVariance_le hXmem (fun i j hij => hXind.indepFun hij)
      (fun i => (hXvar i).symm ▸ hv i) ha
    simpa only [hXvar] using h
  have hvar : Var[estimate; P] = combinedVariance := (hopt w hw).1
  have hG : HasGaussianLaw estimate P :=
    (hXind.comp (fun i x => w i * x) fun i => measurable_const_mul _).hasGaussianLaw_fun_sum
      (fun i => (gaussianReal_const_mul (hXlaw i) (w i)).hasGaussianLaw)
  have hestlaw : HasLaw estimate (gaussianReal S (Real.toNNReal combinedVariance)) P := by
    refine ⟨Finset.aemeasurable_fun_sum _ fun i _ =>
      (hXlaw i).aemeasurable.const_mul (w i), ?_⟩
    rw [hG.map_eq_gaussianReal, hmean w hw, hvar]
  refine ⟨?_, hmean w hw, hestlaw, hvar, ?_, ?_, ?_⟩
  · intro ω s
    exact likelihood_maximum hn (fun i => σ i ^ 2) hv (fun i => X i ω) s
  · intro hn2 i
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    obtain ⟨j, hji⟩ := exists_ne i
    have hsum : (σ i ^ 2)⁻¹ < ∑ k, (σ k ^ 2)⁻¹ :=
      Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (inv_pos.mpr (hv j)) (fun k _ _ => (inv_pos.mpr (hv k)).le)
    have hpos : 0 < ∑ k, (σ k ^ 2)⁻¹ := lt_trans (inv_pos.mpr (hv i)) hsum
    exact (inv_lt_inv₀ hpos (inv_pos.mpr (hv i))).mpr hsum |>.trans_eq (inv_inv _)
  · intro hn2 V H hVH
    have huniv : ({V, H} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hVH, Fintype.card_fin, hn2])
    change (∑ i, (σ i ^ 2)⁻¹)⁻¹ = _
    rw [← huniv, Finset.sum_pair hVH]
    rw [inv_add_inv (hv V).ne' (hv H).ne', inv_div]
  · intro a ha
    exact ⟨hmean a ha, hvar ▸ (hopt a ha).2⟩

end WantedExt.Biology.GaussianCueCombinationWanted
