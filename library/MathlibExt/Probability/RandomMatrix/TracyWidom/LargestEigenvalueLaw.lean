/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.WishartUpdate

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.RandomMatrix.TracyWidom.WishartSpectrum

/-!
# The law of the largest eigenvalue of the real Wishart matrix

## Main definitions

* `largestEigCdf` : the distribution function of the largest eigenvalue of
  `c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`, for independent standard Gaussian vectors `cⱼ` in `ℝⁿ`.

## Main results

* `exists_largestEigCdf_eq` : for `n = p + 2b + 1` it is proportional to a truncated Selberg-type
  integral.
* `tendsto_largestEigCdf` : it tends to `1` at `+∞`.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The real `n × n` matrices `M` with `wᵀ M w ≤ t wᵀ w` for every `w ∈ ℝⁿ`. -/
def quadFormLE (n : ℕ) (t : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∀ w : Fin n → ℝ, w ⬝ᵥ (M *ᵥ w) ≤ t * (w ⬝ᵥ w)}

private lemma indicator_const_congr {α β : Type*} {S : Set α} {T : Set β} {a : α} {b : β}
    (h : a ∈ S ↔ b ∈ T) (c : ℝ≥0∞) : S.indicator (fun _ => c) a = T.indicator (fun _ => c) b := by
  by_cases ha : a ∈ S
  · rw [indicator_of_mem ha, indicator_of_mem (h.1 ha)]
  · rw [indicator_of_notMem ha, indicator_of_notMem fun hb => ha (h.2 hb)]

private lemma measurableSet_quadFormLE (n : ℕ) (t : ℝ) : MeasurableSet (quadFormLE n t) := by
  have h : IsClosed (quadFormLE n t) := by
    have : quadFormLE n t = ⋂ w : Fin n → ℝ, {M | w ⬝ᵥ (M *ᵥ w) ≤ t * (w ⬝ᵥ w)} := by
      ext; simp [quadFormLE]
    rw [this]
    refine isClosed_iInter fun w => isClosed_le ?_ continuous_const
    exact Continuous.dotProduct continuous_const
      (Continuous.matrix_mulVec continuous_id continuous_const)
  exact h.measurableSet

private lemma orthoInvariant_quadFormLE (n : ℕ) (t : ℝ) :
    OrthoInvariant ((quadFormLE n t).indicator fun _ => (1 : ℝ≥0∞)) := by
  intro U hU M
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hU
    simpa [star_eq_conjTranspose] using this
  have hUU' : U * Uᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hU
    simpa [star_eq_conjTranspose] using this
  have h1 : ∀ w : Fin n → ℝ, w ⬝ᵥ ((U * M * Uᵀ) *ᵥ w) = (Uᵀ *ᵥ w) ⬝ᵥ (M *ᵥ (Uᵀ *ᵥ w)) := by
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have h2 : ∀ w : Fin n → ℝ, (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hUU', one_mulVec]
  have h3 : U * M * Uᵀ ∈ quadFormLE n t ↔ M ∈ quadFormLE n t := by
    constructor
    · intro h w
      have h4 := h (U *ᵥ w)
      rw [h1, mulVec_mulVec, hUU, one_mulVec] at h4
      have h5 := h2 (U *ᵥ w)
      rw [mulVec_mulVec, hUU, one_mulVec] at h5
      rwa [← h5] at h4
    · intro h w
      rw [h1, ← h2 w]
      exact h _
  exact indicator_const_congr h3 1

private lemma diagonal_zeroExt_mem_quadFormLE {n p : ℕ} (hp : p ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (x : Fin p → ℝ) :
    diagonal (zeroExt n x) ∈ quadFormLE n t ↔ ∀ i, x i ≤ t := by
  constructor
  · intro h i
    have h1 := h (Pi.single (Fin.castLE hp i) 1)
    have h2 : zeroExt n x (Fin.castLE hp i) = x i := by simp [zeroExt]
    simpa [mulVec_diagonal, h2] using h1
  · intro h w
    have h1 : ∀ i, zeroExt n x i ≤ t := by
      intro i
      unfold zeroExt
      split_ifs
      · exact h _
      · exact ht
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [h1 i, mul_self_nonneg (w i)]

-- Exactly one permutation sorts an injective tuple decreasingly.
private lemma sum_perm_strictAnti {N : ℕ} {y : Fin N → ℝ} (hy : Function.Injective y) (g : ℝ≥0∞) :
    ∑ σ : Equiv.Perm (Fin N), {z : Fin N → ℝ | StrictAnti z}.indicator (fun _ => g)
      (fun i => y (σ i)) = g := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), StrictAnti fun i => y (σ i) := by
    refine ⟨Tuple.sort fun i => -y i, fun i j hij => ?_⟩
    have h1 := Tuple.monotone_sort (fun i => -y i) hij.le
    simp only [Function.comp] at h1
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    exact hij.ne ((Tuple.sort fun i => -y i).injective (hy h)).symm
  rw [Finset.sum_eq_single σ]
  · rw [indicator_of_mem]; exact hσ
  · intro τ _ hτ
    rw [indicator_of_notMem]
    intro hτ'
    apply hτ
    have h1 : (fun i => y (τ i)) = fun i => y (σ i) := by
      refine Set.range_injOn_strictAnti_of_wellFoundedGT hτ' hσ ?_
      rw [show (fun i => y (τ i)) = y ∘ τ from rfl, show (fun i => y (σ i)) = y ∘ σ from rfl,
        EquivLike.range_comp, EquivLike.range_comp]
    ext i
    exact congrArg Fin.val (hy (congrFun h1 i))
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma measurableSet_strictAnti (N : ℕ) : MeasurableSet {z : Fin N → ℝ | StrictAnti z} := by
  have : {z : Fin N → ℝ | StrictAnti z} = ⋂ i : Fin N, ⋂ j : Fin N, {x | i < j → x j < x i} := by
    ext x; simp only [StrictAnti, mem_ofPred_eq, mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp [h]

-- The full integral of `|vdm|` is `N!` times the integral over decreasing configurations.
private lemma lintegral_abs_vdm_eq_factorial {N : ℕ} (ν : Measure ℝ) [SigmaFinite ν] :
    ∫⁻ y : Fin N → ℝ, ENNReal.ofReal |vdm y| ∂(Measure.pi fun _ => ν)
      = (N.factorial : ℝ≥0∞) * ∫⁻ y in {z : Fin N → ℝ | StrictAnti z}, ENNReal.ofReal |vdm y|
        ∂(Measure.pi fun _ => ν) := by
  classical
  have hm : Measurable fun y : Fin N → ℝ => ENNReal.ofReal |vdm y| :=
    continuous_vdm.abs.measurable.ennreal_ofReal
  have h1 : ∀ y : Fin N → ℝ, ENNReal.ofReal |vdm y| = ∑ σ : Equiv.Perm (Fin N),
      {z : Fin N → ℝ | StrictAnti z}.indicator (fun z => ENNReal.ofReal |vdm z|)
        (fun i => y (σ i)) := by
    intro y
    by_cases hy : Function.Injective y
    · conv_lhs => rw [← sum_perm_strictAnti hy (ENNReal.ofReal |vdm y|)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Set.indicator, abs_vdm_comp_perm]
    · rw [vdm_eq_zero_of_not_injective hy]
      simp only [abs_zero, ENNReal.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp only [Set.indicator, abs_vdm_comp_perm, vdm_eq_zero_of_not_injective hy, abs_zero,
        ENNReal.ofReal_zero, ite_self]
  have hmi : Measurable ({z : Fin N → ℝ | StrictAnti z}.indicator
      fun z => ENNReal.ofReal |vdm z|) := hm.indicator (measurableSet_strictAnti N)
  rw [lintegral_congr h1, lintegral_finsetSum]
  · have h2 : ∀ σ : Equiv.Perm (Fin N), ∫⁻ y : Fin N → ℝ, {z : Fin N → ℝ | StrictAnti z}.indicator
        (fun z => ENNReal.ofReal |vdm z|) (fun i => y (σ i)) ∂(Measure.pi fun _ => ν)
        = ∫⁻ y in {z : Fin N → ℝ | StrictAnti z}, ENNReal.ofReal |vdm y|
          ∂(Measure.pi fun _ => ν) := by
      intro σ
      rw [← lintegral_indicator (measurableSet_strictAnti N)]
      have h3 := (measurePreserving_perm ν σ).lintegral_comp hmi
      simpa only [permEquiv_apply] using h3
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  · intro σ _
    have h3 := hmi.comp (permEquiv σ).measurable
    simpa only [Function.comp_def, permEquiv_apply] using h3

private lemma ofReal_absVdmInt {N : ℕ} (b : ℕ) (t : ℝ) :
    ENNReal.ofReal (absVdmInt N (halfMeasure b t))
    = ∫⁻ y : Fin N → ℝ, ENNReal.ofReal |vdm y| ∂(Measure.pi fun _ => halfMeasure b t) := by
  rw [absVdmInt, ofReal_integral_eq_lintegral_ofReal
    (integrable_pi_of_continuous _ (ae_halfMeasure_mem' b t) continuous_vdm.abs)
    (ae_of_all _ fun _ => abs_nonneg _)]

-- Integral over decreasing configurations in terms of the density.
private lemma lintegral_strictAnti_halfMeasure {N : ℕ} (b : ℕ) (t : ℝ) :
    ∫⁻ y in {z : Fin N → ℝ | StrictAnti z}, ENNReal.ofReal |vdm y|
        ∂(Measure.pi fun _ => halfMeasure b t)
      = ∫⁻ x in decreasingPos N, ENNReal.ofReal (eigDensity (b : ℝ) x)
        * {z : Fin N → ℝ | ∀ i, z i ≤ t}.indicator (fun _ => 1) x := by
  have : ∀ _ : Fin N, SigmaFinite ((volume.restrict (Ioo 0 t)).withDensity
      fun x => ENNReal.ofReal (halfWeight b x)) := fun _ => by
    change SigmaFinite (halfMeasure b t); infer_instance
  have h1 : (Measure.pi fun _ : Fin N => halfMeasure b t)
      = ((volume : Measure (Fin N → ℝ)).restrict (univ.pi fun _ => Ioo 0 t)).withDensity
        fun y => ∏ i, ENNReal.ofReal (halfWeight b (y i)) := by
    have h2 := Measure.pi_withDensity
        (μ := fun _ : Fin N => (volume : Measure ℝ).restrict (Ioo 0 t))
      (f := fun _ x => ENNReal.ofReal (halfWeight b x)) fun _ => by fun_prop
    rw [← Measure.restrict_pi_pi] at h2
    exact h2
  have hmw : Measurable fun y : Fin N → ℝ => ∏ i, ENNReal.ofReal (halfWeight b (y i)) :=
    Finset.measurable_prod _ fun i _ => by fun_prop
  have hmv : Measurable fun y : Fin N → ℝ => ENNReal.ofReal |vdm y| :=
    continuous_vdm.abs.measurable.ennreal_ofReal
  have hbox : MeasurableSet (univ.pi fun _ : Fin N => Ioo (0:ℝ) t) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [h1, restrict_withDensity (measurableSet_strictAnti N),
    lintegral_withDensity_eq_lintegral_mul _ hmw hmv,
    Measure.restrict_restrict (measurableSet_strictAnti N),
    ← lintegral_indicator ((measurableSet_strictAnti N).inter hbox),
    ← lintegral_indicator (measurableSet_decreasingPos N)]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ y ∂(volume : Measure (Fin N → ℝ)), ∀ i, y i ≠ t :=
    ae_all_iff.2 fun i => Measure.ae_eval_ne (μ := fun _ : Fin N => (volume : Measure ℝ)) i t
  filter_upwards [hne] with y hy
  by_cases hO : y ∈ decreasingPos N
  · by_cases ht : ∀ i, y i ≤ t
    · have hmem : y ∈ {z : Fin N → ℝ | StrictAnti z} ∩ univ.pi fun _ => Ioo 0 t :=
        ⟨hO.1, fun i _ => ⟨hO.2 i, lt_of_le_of_ne (ht i) (hy i)⟩⟩
      rw [indicator_of_mem hmem, indicator_of_mem hO, indicator_of_mem (by exact ht), mul_one,
        Pi.mul_apply, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (halfWeight_pos b (hO.2 i)).le,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (halfWeight_pos b (hO.2 i)).le)]
      congr 1
      rw [eigDensity, mul_comm]
      congr 1
      simp only [halfWeight_apply, Finset.prod_mul_distrib, Finset.prod_pow]
      rw [← Real.exp_sum, Real.rpow_natCast, ← Finset.sum_div, Finset.sum_neg_distrib]
    · have hnm : y ∉ {z : Fin N → ℝ | StrictAnti z} ∩ univ.pi fun _ => Ioo 0 t := by
        rintro ⟨-, h2⟩; exact ht fun i => (h2 i (mem_univ i)).2.le
      rw [indicator_of_notMem hnm, indicator_of_mem hO, indicator_of_notMem (by exact ht), mul_zero]
  · have hnm : y ∉ {z : Fin N → ℝ | StrictAnti z} ∩ univ.pi fun _ => Ioo 0 t := by
      rintro ⟨h1, h2⟩; exact hO ⟨h1, fun i => (h2 i (mem_univ i)).1⟩
    rw [indicator_of_notMem hnm, indicator_of_notMem hO]

/-- The probability that `wᵀ (c₁ c₁ᵀ + ⋯ + c_p c_pᵀ) w ≤ t wᵀ w` for every `w ∈ ℝⁿ`, where the `cⱼ`
are independent standard Gaussian vectors in `ℝⁿ`: for `n ≥ 1`, the distribution function at `t` of
the largest eigenvalue of `c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`. -/
def largestEigCdf (n p : ℕ) (t : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin p => gaussianVec n).real {c | ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t}

/-- Let `n = p + 2b + 1`. There is a constant `K` such that, for every `t ≥ 0`, the distribution
function at `t` of the largest eigenvalue of `c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`, for independent standard
Gaussian vectors `cⱼ` in `ℝⁿ`, is `K` times the integral of `|Δ(y)| ∏ᵢ yᵢ^b e^{-yᵢ/2}` over
`y ∈ (0, t)^p`, where `Δ = vdm` is the Vandermonde determinant. -/
lemma exists_largestEigCdf_eq (p b : ℕ) : ∃ K : ℝ, ∀ t, 0 ≤ t →
    largestEigCdf (p + (2 * b + 1)) p t = K * absVdmInt p (halfMeasure b t) := by
  obtain ⟨C, hC⟩ := exists_lintegral_wishart_eq (p + (2 * b + 1)) p (2 * b + 1) rfl
  set n := p + (2 * b + 1) with hn
  have hsum : Measurable fun c : Fin p → Fin n → ℝ => ∑ j, vecMulVec (c j) (c j) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    simp only [Matrix.sum_apply, vecMulVec_apply]
    refine Finset.measurable_sum _ fun k _ => ?_
    have h1 : ∀ i, Measurable fun c : Fin p → Fin n → ℝ => c k i := fun i =>
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    exact (h1 i).mul (h1 j)
  refine ⟨(C / (p.factorial : ℝ≥0∞)).toReal, fun t ht => ?_⟩
  have h1 := hC _ (measurable_const.indicator (measurableSet_quadFormLE n t))
      (orthoInvariant_quadFormLE n t)
  have h2 : ∫⁻ c : Fin p → Fin n → ℝ, (quadFormLE n t).indicator (fun _ => (1 : ℝ≥0∞))
      (∑ j, vecMulVec (c j) (c j)) ∂(Measure.pi fun _ => gaussianVec n)
      = (Measure.pi fun _ : Fin p => gaussianVec n)
          {c | ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t} := by
    refine Eq.trans (lintegral_congr fun c => ?_)
      (lintegral_indicator_one (hsum (measurableSet_quadFormLE n t)))
    exact indicator_const_congr Iff.rfl 1
  have h3 : ∫⁻ x in decreasingPos p, ENNReal.ofReal (eigDensity ((((2 * b + 1 : ℕ) : ℝ) - 1) / 2) x)
      * (quadFormLE n t).indicator (fun _ => (1 : ℝ≥0∞)) (diagonal (zeroExt n x))
      = ENNReal.ofReal (absVdmInt p (halfMeasure b t)) / (p.factorial : ℝ≥0∞) := by
    rw [ofReal_absVdmInt, lintegral_abs_vdm_eq_factorial, lintegral_strictAnti_halfMeasure]
    have h4 : (((2 * b + 1 : ℕ) : ℝ) - 1) / 2 = b := by push_cast; ring
    rw [h4, ENNReal.mul_div_right_comm,
      ENNReal.div_self (by exact_mod_cast p.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
    refine lintegral_congr fun x => ?_
    congr 1
    exact indicator_const_congr (diagonal_zeroExt_mem_quadFormLE (by omega) ht x) 1
  rw [h2, h3] at h1
  have hz : 0 ≤ absVdmInt p (halfMeasure b t) := integral_nonneg fun _ => abs_nonneg _
  rw [largestEigCdf, measureReal_def, h1, ← mul_div_assoc, ENNReal.mul_div_right_comm,
      ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hz]

/-- For all natural numbers `n`, `p` and every real `t`, `largestEigCdf n p t ≤ 1`. -/
lemma largestEigCdf_le_one (n p : ℕ) (t : ℝ) : largestEigCdf n p t ≤ 1 := measureReal_le_one

/-- For all natural numbers `n` and `p`, `largestEigCdf n p t → 1` as `t → +∞`. -/
lemma tendsto_largestEigCdf (n p : ℕ) : Tendsto (largestEigCdf n p) atTop (𝓝 1) := by
  have hmono : Monotone fun t : ℝ => {c : Fin p → Fin n → ℝ | ∑ j, vecMulVec (c j) (c j) ∈
      quadFormLE n t} := by
    intro s t hst c hc w
    refine (hc w).trans (mul_le_mul_of_nonneg_right hst ?_)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hU : ⋃ t : ℝ, {c : Fin p → Fin n → ℝ | ∑ j, vecMulVec (c j) (c j) ∈ quadFormLE n t}
      = univ := by
    refine eq_univ_of_forall fun c => mem_iUnion.2 ?_
    obtain ⟨M, hM⟩ : ∃ M, M = ∑ j, vecMulVec (c j) (c j) := ⟨_, rfl⟩
    refine ⟨∑ i, ∑ k, |M i k|, ?_⟩
    rw [mem_ofPred_eq, ← hM]
    intro w
    have hw : ∀ i, w i * w i ≤ w ⬝ᵥ w := fun i =>
      Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have e1 : w ⬝ᵥ (M *ᵥ w) = ∑ i, ∑ k, w i * (M i k * w k) := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    have e2 : (∑ i, ∑ k, |M i k|) * (w ⬝ᵥ w) = ∑ i, ∑ k, |M i k| * (w ⬝ᵥ w) := by
      simp [Finset.sum_mul]
    rw [e1, e2]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    have h1 : |w i * w k| ≤ w ⬝ᵥ w := by
      rw [abs_le]; constructor <;> nlinarith [hw i, hw k, sq_nonneg (w i + w k),
          sq_nonneg (w i - w k)]
    calc w i * (M i k * w k) = M i k * (w i * w k) := by ring
      _ ≤ |M i k| * |w i * w k| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |M i k| * (w ⬝ᵥ w) := by gcongr
  have h1 := tendsto_measure_iUnion_atTop (μ := Measure.pi fun _ : Fin p => gaussianVec n) hmono
  rw [hU, measure_univ] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  exact h2

end

end MathlibExt.Probability.TracyWidom
