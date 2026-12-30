/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import MathlibExt.Probability.RandomMatrix.TracyWidom.WishartUpdate

import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# The eigenvalue density of the real Wishart matrix

## Main results

* `exists_lintegral_wishart_eq` : up to a constant factor, the joint density of the nonzero
  eigenvalues of `c₁ c₁ᵀ + ⋯ + c_p c_pᵀ`, for independent standard Gaussian vectors `cⱼ` in `ℝⁿ`
  and `p ≤ n`, stated for the expectations of the functions invariant under orthogonal
  conjugation.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal

namespace MathlibExt.Probability.TracyWidom

noncomputable section

private lemma lintegral_gaussianVec {n : ℕ} {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, g v ∂(gaussianVec n) = ∫⁻ v, ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n
      * Real.exp (-(∑ i, v i ^ 2) / 2)) * g v := by
  have h0 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← h0]; infer_instance
  have h1 : gaussianVec n = (volume : Measure (Fin n → ℝ)).withDensity
      fun v => ∏ i, gaussianPDF 0 1 (v i) := by
    rw [gaussianVec, h0]
    exact Measure.pi_withDensity (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ => gaussianPDF 0 1) fun _ => measurable_gaussianPDF 0 1
  have hm : Measurable fun v : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (v i) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  rw [h1, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

-- Rotation invariance of the standard Gaussian law.
private lemma lintegral_gaussianVec_mulVec {n : ℕ} {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∫⁻ v, g (U *ᵥ v) ∂(gaussianVec n) = ∫⁻ v, g v ∂(gaussianVec n) := by
  have hUU : Uᵀ * U = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hU
    simpa [star_eq_conjTranspose] using this
  have hdet : U.det ^ 2 = 1 := by
    have := congrArg Matrix.det hUU
    rw [det_mul, det_transpose, det_one] at this
    rw [sq]; exact this
  have hdet0 : U.det ≠ 0 := by intro h; rw [h] at hdet; norm_num at hdet
  have habs : |(U.det)⁻¹| = 1 := by
    have h1 : |U.det| = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs, hdet]
    rw [abs_inv, h1, inv_one]
  have hvol := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0
  rw [habs, ENNReal.ofReal_one, one_smul] at hvol
  have hsq : ∀ v : Fin n → ℝ, ∑ i, (U *ᵥ v) i ^ 2 = ∑ i, v i ^ 2 := by
    intro v
    have h1 : ∀ w : Fin n → ℝ, ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => by simp [dotProduct, sq]
    rw [h1, h1, dotProduct_mulVec, vecMul_mulVec, hUU, vecMul_one]
  have hmU : Measurable fun v : Fin n → ℝ => U *ᵥ v :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hG : Measurable fun v : Fin n → ℝ => ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n
      * Real.exp (-(∑ i, v i ^ 2) / 2)) * g v :=
    Measurable.mul (by fun_prop) hg
  rw [lintegral_gaussianVec (g := fun v => g (U *ᵥ v)) (hg.comp hmU), lintegral_gaussianVec hg]
  conv_rhs => rw [← hvol]
  have hfun : ⇑(Matrix.toLin' U) = fun v => U *ᵥ v := by funext v; exact Matrix.toLin'_apply U v
  rw [hfun, lintegral_map hG hmU]
  refine lintegral_congr fun v => ?_
  simp only [hsq]

/-- The vector `(√r₀, …, √r_{p-1}, 0, …, 0)` of `ℝⁿ`. -/
private def rootVec (n : ℕ) {p : ℕ} (r : Fin p → ℝ) : Fin n → ℝ := zeroExt n fun i => √(r i)

private lemma blockMass_rootVec {p q : ℕ} {r : Fin (p + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) :
    blockMass (rootVec (p + 1 + q) r) = r := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [blockMass, rootVec, zeroExt_castAdd, zeroExt_natAdd, Real.sq_sqrt (hr _)]
  · simp [blockMass, rootVec, zeroExt_castAdd, Real.sq_sqrt (hr _)]

private lemma blockMass_nonneg {p q : ℕ} (v : Fin (p + 1 + q) → ℝ) (i : Fin (p + 1)) :
    0 ≤ blockMass v i := by
  rw [blockMass_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma measurable_rootVec (n p : ℕ) : Measurable (rootVec n : (Fin p → ℝ) → Fin n → ℝ) :=
  (measurable_zeroExt n p).comp (measurable_pi_iff.2 fun i => (measurable_pi_apply i).sqrt)

private lemma measurable_diag_add (n : ℕ) {β : Type*} [MeasurableSpace β] {d v : β → Fin n → ℝ}
    (hd : Measurable d) (hv : Measurable v) :
    Measurable fun b => diagonal (d b) + vecMulVec (v b) (v b) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have hvv : Measurable fun b => v b i * v b j :=
    ((measurable_pi_apply i).comp hv).mul ((measurable_pi_apply j).comp hv)
  by_cases h : i = j
  · have h1 : (fun b => (diagonal (d b) + vecMulVec (v b) (v b)) i j)
        = fun b => d b j + v b i * v b j := by
      funext b; rw [Matrix.add_apply, vecMulVec_apply, h, diagonal_apply_eq]
    rw [h1]
    exact Measurable.add ((measurable_pi_apply j).comp hd) hvv
  · have h1 : (fun b => (diagonal (d b) + vecMulVec (v b) (v b)) i j)
        = fun b => v b i * v b j := by
      funext b; rw [Matrix.add_apply, vecMulVec_apply, diagonal_apply_ne _ h, zero_add]
    rw [h1]
    exact hvv

/-- The set `decreasingPos p` of the strictly decreasing tuples of `p` positive real numbers is
measurable. -/
lemma measurableSet_decreasingPos (p : ℕ) : MeasurableSet (decreasingPos p) := by
  have : decreasingPos p
      = (⋂ i : Fin p, ⋂ j : Fin p, {x | i < j → x j < x i}) ∩ ⋂ i, {x | 0 < x i} := by
    ext x; simp only [decreasingPos, StrictAnti, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [this]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp [h]

private lemma measurableSet_interlaceAbove {e : ℕ} (y : Fin (e + 1) → ℝ) :
    MeasurableSet (interlaceAbove y) := by
  have : interlaceAbove y = (⋂ i, {z | y i < z i}) ∩ ⋂ i, ⋂ j, {z | i < j → z j < y i} := by
    ext z; simp only [interlaceAbove, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [this]
  refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply j) measurable_const
  · simp [h]

private lemma measurable_eigDensity (e : ℝ) (p : ℕ) :
    Measurable (eigDensity e : (Fin p → ℝ) → ℝ) := by
  unfold eigDensity
  exact continuous_vdm.abs.measurable.mul (by fun_prop)

private lemma eigDensity_nonneg {e : ℝ} {p : ℕ} {x : Fin p → ℝ} (hx : x ∈ decreasingPos p) :
    0 ≤ eigDensity e x :=
  mul_nonneg (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg
    (Finset.prod_nonneg fun i _ => (hx.2 i).le) _) (Real.exp_pos _).le)

-- The conditional expectation given the previous spectrum.
private lemma lintegral_update {p q : ℕ} : ∃ c0 : ℝ≥0∞, c0 ≠ ∞ ∧
    ∀ F : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ → ℝ≥0∞,
    Measurable F → OrthoInvariant F → ∀ x ∈ decreasingPos p,
    ENNReal.ofReal (eigDensity ((q : ℝ) / 2) x)
      * ∫⁻ v, F (diagonal (zeroExt (p + 1 + q) x) + vecMulVec v v) ∂(gaussianVec (p + 1 + q))
    = c0 * ∫⁻ z in interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ),
      ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) *
        (ENNReal.ofReal (eigDensity (((q : ℝ) + 1) / 2 - 1) z) * F
            (diagonal (zeroExt (p + 1 + q) z))) := by
  obtain ⟨c0, hc0t, hc0⟩ := lintegral_blockMass p q
  refine ⟨c0, hc0t, fun F hFm hF x hx => ?_⟩
  set y : Fin (p + 1) → ℝ := Fin.snoc x 0 with hy
  have hyA : StrictAnti y := snoc_strictAnti hx
  set H : (Fin (p + 1) → ℝ) → ℝ≥0∞ := fun r =>
    F (diagonal (zeroExt (p + 1 + q) x) + vecMulVec (rootVec (p + 1 + q) r) (rootVec (p + 1 + q) r))
        with hH
  have hHm : Measurable H :=
    hFm.comp (measurable_diag_add _ measurable_const (measurable_rootVec _ _))
  have h1 : ∀ v, F (diagonal (zeroExt (p + 1 + q) x) + vecMulVec v v) = H (blockMass v) := by
    intro v
    refine hF.eq_of_charpoly (isHermitian_diag_add _ _) (isHermitian_diag_add _ _) ?_
    rw [charpoly_zeroExt_add, charpoly_zeroExt_add, blockMass_rootVec (blockMass_nonneg v)]
  simp only [h1]
  rw [hc0 H hHm, ← image_interlaceAbove hyA,
      lintegral_image_secularMap hyA.injective (aboveNorm_ne_zero hyA)
    (measurableSet_interlaceAbove y) (interlaceAbove_strictAnti y), ← mul_assoc, mul_comm _ c0,
        mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_interlaceAbove y) fun z hz => ?_
  have hzpos : ∀ i, 0 < z i := by
    intro i
    have h2 := hz.1 i
    have h3 : 0 ≤ y i := by
      rw [hy]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · simpa using (hx.2 k).le
    linarith
  have hzO : z ∈ decreasingPos (p + 1) := ⟨interlaceAbove_strictAnti y hz, hzpos⟩
  have h4 : H (secularMap y (aboveNorm y) z) = F (diagonal (zeroExt (p + 1 + q) z)) := by
    have hrpos : ∀ i, 0 < secularMap y (aboveNorm y) z i := by
      have : secularMap y (aboveNorm y) z ∈ {r | ∀ i, 0 < r i} := by
        rw [← image_interlaceAbove hyA]; exact mem_image_of_mem _ hz
      exact this
    refine hF.eq_of_charpoly (isHermitian_diag_add _ _) (isHermitian_diagonal _) ?_
    rw [charpoly_zeroExt_add, charpoly_diagonal_zeroExt, blockMass_rootVec fun i => (hrpos i).le,
      nodal_eq_of_mem_interlaceAbove hyA z]
  have hk := kernel_identity q hx hz hzpos
  have hmd : 0 ≤ massDensity p q (secularMap y (aboveNorm y) z) := by
    have hrpos : ∀ i, 0 < secularMap y (aboveNorm y) z i := by
      have : secularMap y (aboveNorm y) z ∈ {r | ∀ i, 0 < r i} := by
        rw [← image_interlaceAbove hyA]; exact mem_image_of_mem _ hz
      exact this
    unfold massDensity
    have h5 := (hrpos (Fin.last p)).le
    have h6 : 0 ≤ ∏ i : Fin p, secularMap y (aboveNorm y) z i.castSucc :=
      Finset.prod_nonneg fun i _ => (hrpos _).le
    positivity
  simp only [h4]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (eigDensity_nonneg hx),
    ← ENNReal.ofReal_mul (mul_nonneg (eigDensity_nonneg hx) (by positivity)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← hk]; ring

private lemma interlaceAbove_iff_interlaceBelow {p : ℕ} (x : Fin p → ℝ) (z : Fin (p + 1) → ℝ) :
    (x ∈ decreasingPos p ∧ z ∈ interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ)) ↔
        (z ∈ decreasingPos (p + 1) ∧ x ∈ interlaceBelow z) := by
  constructor
  · rintro ⟨hx, hz⟩
    have hc : ∀ i : Fin p, (Fin.snoc x 0 : Fin (p + 1) → ℝ) i.castSucc = x i := fun i => by simp
    have hzpos : ∀ i, 0 < z i := by
      intro i
      have h2 := hz.1 i
      refine lt_of_le_of_lt ?_ h2
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp
      · simpa using (hx.2 k).le
    refine ⟨⟨interlaceAbove_strictAnti _ hz, hzpos⟩, fun i => ⟨?_, ?_⟩⟩
    · have := hz.2 i.castSucc i.succ Fin.castSucc_lt_succ
      rwa [hc] at this
    · have := hz.1 i.castSucc
      rwa [hc] at this
  · rintro ⟨hz, hx⟩
    refine ⟨⟨interlaceBelow_strictAnti hz.1 hx, fun i => (hz.2 _).trans (hx i).1⟩,
        ⟨fun i => ?_, ?_⟩⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa using hz.2 _
      · simpa using (hx k).2
    · intro i j hij
      obtain ⟨i, rfl⟩ : ∃ k : Fin p, i = k.castSucc :=
        ⟨i.castPred (Fin.ne_last_of_lt hij), (Fin.castSucc_castPred _ _).symm⟩
      rw [Fin.snoc_castSucc]
      exact (hz.1.antitone (Fin.castSucc_lt_iff_succ_le.1 hij)).trans_lt (hx i).1

private lemma measurableSet_interlace (p : ℕ) :
    MeasurableSet {w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) | w.2 ∈ decreasingPos (p + 1) ∧ w.1 ∈
        interlaceBelow w.2} := by
  have h0 : {w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) | w.2 ∈ decreasingPos (p + 1) ∧ w.1 ∈
      interlaceBelow w.2}
      = (Prod.snd ⁻¹' decreasingPos (p + 1)) ∩ {w | w.1 ∈ interlaceBelow w.2} := by
    ext; exact Iff.rfl
  rw [h0]
  refine MeasurableSet.inter ((measurableSet_decreasingPos (p + 1)).preimage measurable_snd) ?_
  have : {w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) | w.1 ∈ interlaceBelow w.2}
      = ⋂ i : Fin p, {w | w.2 i.succ < w.1 i ∧ w.1 i < w.2 i.castSucc} := by
    ext; simp [interlaceBelow]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have h1 : Measurable fun w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) => w.2 i.succ :=
    (measurable_pi_apply i.succ).comp measurable_snd
  have h2 : Measurable fun w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) => w.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h3 : Measurable fun w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) => w.2 i.castSucc :=
    (measurable_pi_apply i.castSucc).comp measurable_snd
  exact (measurableSet_lt h1 h2).inter (measurableSet_lt h2 h3)

private lemma measurable_interlace_kernel (p : ℕ) :
    Measurable fun w : (Fin p → ℝ) × (Fin (p + 1) → ℝ) =>
      ENNReal.ofReal (|vdm w.1| / √(∏ i, ∏ j, |w.2 j - w.1 i|)) := by
  refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
  · exact (continuous_vdm.abs.measurable).comp measurable_fst
  · refine Measurable.sqrt (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
        ?_)
    exact (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_fst)).abs

-- Tonelli's theorem over a region described in two ways.
private lemma setLIntegral_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {A : Set α} {B : α → Set β} {A' : Set β}
    {B' : β → Set α} (hiff : ∀ x y, (x ∈ A ∧ y ∈ B x) ↔ (y ∈ A' ∧ x ∈ B' y))
    (hA : MeasurableSet A) (hB : ∀ x, MeasurableSet (B x)) (hA' : MeasurableSet A')
    (hB' : ∀ y, MeasurableSet (B' y)) (hT : MeasurableSet {w : α × β | w.2 ∈ A' ∧ w.1 ∈ B' w.2})
    {K : α → β → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x in A, ∫⁻ y in B x, K x y ∂ν ∂μ = ∫⁻ y in A', ∫⁻ x in B' y, K x y ∂μ ∂ν := by
  set T : Set (α × β) := {w | w.2 ∈ A' ∧ w.1 ∈ B' w.2} with hTdef
  have h1 : ∫⁻ x in A, ∫⁻ y in B x, K x y ∂ν ∂μ
      = ∫⁻ x, ∫⁻ y, T.indicator (Function.uncurry K) (x, y) ∂ν ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator (hB x)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B x
      · have hTm : (x, y) ∈ T := (hiff x y).1 ⟨hx, hy⟩
        rw [indicator_of_mem hy, indicator_of_mem hTm]; rfl
      · have hTm : (x, y) ∉ T := fun h => hy ((hiff x y).2 h).2
        rw [indicator_of_notMem hy, indicator_of_notMem hTm]
    · rw [indicator_of_notMem hx]
      have h0 : ∀ y : β, T.indicator (Function.uncurry K) (x, y) = 0 := fun y => by
        have hTm : (x, y) ∉ T := fun h => hx ((hiff x y).2 h).1
        exact indicator_of_notMem hTm _
      simp only [h0, lintegral_zero]
  have h2 : ∫⁻ y in A', ∫⁻ x in B' y, K x y ∂μ ∂ν
      = ∫⁻ y, ∫⁻ x, T.indicator (Function.uncurry K) (x, y) ∂μ ∂ν := by
    rw [← lintegral_indicator hA']
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A'
    · rw [indicator_of_mem hy, ← lintegral_indicator (hB' y)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ B' y
      · have hTm : (x, y) ∈ T := ⟨hy, hx⟩
        rw [indicator_of_mem hx, indicator_of_mem hTm]; rfl
      · have hTm : (x, y) ∉ T := fun h => hx h.2
        rw [indicator_of_notMem hx, indicator_of_notMem hTm]
    · rw [indicator_of_notMem hy]
      have h0 : ∀ x : α, T.indicator (Function.uncurry K) (x, y) = 0 := fun x => by
        have hTm : (x, y) ∉ T := fun h => hy h.1
        exact indicator_of_notMem hTm _
      simp only [h0, lintegral_zero]
  rw [h1, h2]
  exact lintegral_lintegral_swap ((hK.indicator hT).aemeasurable)

private lemma measurable_kernel_left {p : ℕ} (z : Fin (p + 1) → ℝ) : Measurable fun x : Fin p → ℝ =>
    ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) := by
  refine Measurable.ennreal_ofReal (Measurable.div continuous_vdm.abs.measurable ?_)
  refine Measurable.sqrt (Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
      ?_)
  exact (measurable_const.sub (measurable_pi_apply i)).abs

private lemma lintegral_decreasingPos_interlaceAbove_swap {p : ℕ}
    (K : (Fin p → ℝ) → (Fin (p + 1) → ℝ) → ℝ≥0∞) (hK : Measurable (Function.uncurry K)) :
    ∫⁻ x in decreasingPos p, ∫⁻ z in interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ), K x z
      = ∫⁻ z in decreasingPos (p + 1), ∫⁻ x in interlaceBelow z, K x z := by
  refine setLIntegral_swap (μ := volume) (ν := volume) (A := decreasingPos p)
    (B := fun x => interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ)) (A' := decreasingPos (p + 1))
    (B' := fun z => interlaceBelow z) (K := K) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact interlaceAbove_iff_interlaceBelow
  · exact measurableSet_decreasingPos p
  · exact fun x => measurableSet_interlaceAbove _
  · exact measurableSet_decreasingPos (p + 1)
  · exact fun z => measurableSet_interlaceBelow z
  · exact measurableSet_interlace p
  · exact hK

-- Integrating out the previous configuration.
private lemma lintegral_interlace_swap {p : ℕ} {G : (Fin (p + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in decreasingPos p, ∫⁻ z in interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ),
      ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) * G z
    = dixonConst p * ∫⁻ z in decreasingPos (p + 1), G z := by
  have hKm : Measurable (Function.uncurry fun (x : Fin p → ℝ) (z : Fin (p + 1) → ℝ) =>
      ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) * G z) :=
    (measurable_interlace_kernel p).mul (hG.comp measurable_snd)
  have h2 : ∀ z ∈ decreasingPos (p + 1), ∫⁻ x in interlaceBelow z,
      ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) * G z = dixonConst p * G z := by
    intro z hz
    rw [lintegral_mul_const (μ := volume.restrict (interlaceBelow z)) (G z)
        (measurable_kernel_left z),
      lintegral_interlaceBelow hz.1]
  refine (lintegral_decreasingPos_interlaceAbove_swap _ hKm).trans ?_
  rw [setLIntegral_congr_fun (measurableSet_decreasingPos (p + 1)) h2, lintegral_const_mul _ hG]

/-- **Eigenvalue density of the real Wishart matrix.** Let `n = p + q`. There is a constant
`C ∈ [0, ∞]` such that, for every measurable `F ≥ 0` on the real `n × n` matrices that is invariant
under orthogonal conjugation, the expectation of `F(c₁ c₁ᵀ + ⋯ + c_p c_pᵀ)` for independent standard
Gaussian vectors `cⱼ` in `ℝⁿ` is `C` times the integral of
`F(diag(x₁, …, x_p, 0, …, 0)) |Δ(x)| (∏ᵢ xᵢ)^{(q-1)/2} e^{-(∑ᵢ xᵢ)/2}` over `x₁ > ⋯ > x_p > 0`,
where `Δ = vdm` is the Vandermonde determinant. -/
theorem exists_lintegral_wishart_eq (n : ℕ) : ∀ p q : ℕ, p + q = n → ∃ C : ℝ≥0∞,
    ∀ F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞, Measurable F → OrthoInvariant F →
    ∫⁻ c : Fin p → Fin n → ℝ, F (∑ j, vecMulVec (c j) (c j)) ∂(Measure.pi fun _ => gaussianVec n)
      = C * ∫⁻ x in decreasingPos p, ENNReal.ofReal (eigDensity (((q : ℝ) - 1) / 2) x)
          * F (diagonal (zeroExt n x)) := by
  intro p
  induction p with
  | zero =>
    intro q _
    refine ⟨1, fun F _ _ => ?_⟩
    have h1 : decreasingPos 0 = univ := by
      ext x; simp [decreasingPos, StrictAnti]
    have h2 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim := by
      rw [volume_pi, Measure.pi_of_empty]
    have h3 : ∀ x : Fin 0 → ℝ, diagonal (zeroExt n x) = (0 : Matrix (Fin n) (Fin n) ℝ) := by
      intro x
      ext i j
      by_cases h : i = j
      · subst h; simp [zeroExt]
      · simp [h]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, lintegral_const, measure_univ, mul_one,
      one_mul, h1, Measure.restrict_univ, h3]
    rw [lintegral_mul_const _ (measurable_eigDensity _ 0).ennreal_ofReal, h2, lintegral_dirac]
    simp [eigDensity, vdm]
  | succ p ih =>
    intro q hn
    obtain ⟨C, hC⟩ := ih (q + 1) (by omega)
    obtain ⟨c0, hc0t, hc0⟩ : ∃ c0 : ℝ≥0∞, c0 ≠ ∞ ∧ ∀ F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞,
        Measurable F → OrthoInvariant F
            → ∀ x ∈ decreasingPos p, ENNReal.ofReal (eigDensity ((q : ℝ) / 2) x)
          * ∫⁻ v, F (diagonal (zeroExt n x) + vecMulVec v v) ∂(gaussianVec n)
        = c0 * ∫⁻ z in interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ),
          ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) *
            (ENNReal.ofReal (eigDensity (((q : ℝ) + 1) / 2 - 1) z)
                * F (diagonal (zeroExt n z))) := by
      subst hn; exact lintegral_update
    refine ⟨C * c0 * dixonConst p, fun F hFm hF => ?_⟩
    -- the conditional expectation given all but one column
    set Ψ : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞ := fun M => ∫⁻ v, F (M + vecMulVec v v) ∂(gaussianVec n)
        with hΨ
    have hadd : Measurable fun w : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        w.1 + vecMulVec w.2 w.2 := by
      refine Measurable.of_eval_matrix _ fun i j => ?_
      have h1 : Measurable fun w : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => w.1 i j :=
        measurable_fst.eval_matrix
      have h2 : ∀ i, Measurable fun w : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => w.2 i :=
        fun i => (measurable_pi_apply i).comp measurable_snd
      exact h1.add ((h2 i).mul (h2 j))
    have hΨm : Measurable Ψ := Measurable.lintegral_prod_right'
      (f := fun w : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => F (w.1 + vecMulVec w.2 w.2))
      (hFm.comp hadd)
    have hΨinv : OrthoInvariant Ψ := by
      intro U hU M
      simp only [hΨ]
      have h1 : Measurable fun v : Fin n → ℝ => F (U * M * Uᵀ + vecMulVec v v) :=
        (hFm.comp hadd).comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_gaussianVec_mulVec h1 hU]
      refine lintegral_congr fun v => ?_
      have h2 : vecMulVec (U *ᵥ v) (U *ᵥ v) = U * vecMulVec v v * Uᵀ := by
        rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
      rw [h2, ← hF U hU (M + vecMulVec v v)]
      congr 1
      rw [Matrix.mul_add, Matrix.add_mul]
    have hIH := hC Ψ hΨm hΨinv
    -- split off the first column
    have hsplit : ∫⁻ c : Fin (p + 1) → Fin n → ℝ, F (∑ j, vecMulVec (c j) (c j))
          ∂(Measure.pi fun _ => gaussianVec n)
        = ∫⁻ c : Fin p → Fin n → ℝ, Ψ (∑ j, vecMulVec (c j) (c j))
            ∂(Measure.pi fun _ => gaussianVec n) := by
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => gaussianVec n) 0
      set G : (Fin n → ℝ) × (Fin p → Fin n → ℝ) → ℝ≥0∞ := fun w =>
        F (∑ j, vecMulVec (w.2 j) (w.2 j) + vecMulVec w.1 w.1) with hG
      have hsum : Measurable fun c : Fin p → Fin n → ℝ => ∑ j, vecMulVec (c j) (c j) := by
        refine Measurable.of_eval_matrix _ fun i j => ?_
        simp only [Matrix.sum_apply, vecMulVec_apply]
        refine Finset.measurable_sum _ fun k _ => ?_
        have h1 : ∀ i, Measurable fun c : Fin p → Fin n → ℝ => c k i := fun i =>
          (measurable_pi_apply i).comp (measurable_pi_apply k)
        exact (h1 i).mul (h1 j)
      have hGm : Measurable G :=
        (hFm.comp hadd).comp ((hsum.comp measurable_snd).prodMk measurable_fst)
      have h1 := hmp.lintegral_comp hGm
      have h2 : ∀ c : Fin (p + 1) → Fin n → ℝ, F (∑ j, vecMulVec (c j) (c j))
          = G (MeasurableEquiv.piFinSuccAbove (fun _ => Fin n → ℝ) 0 c) := by
        intro c
        simp only [hG]
        rw [Fin.sum_univ_succ, add_comm]
        rfl
      simp only [h2]
      rw [h1, lintegral_prod_symm' _ hGm]
    rw [hsplit, hIH, mul_assoc, mul_assoc]
    congr 1
    have h3 : ∀ x ∈ decreasingPos p, ENNReal.ofReal (eigDensity ((((q + 1 : ℕ) : ℝ) - 1) / 2) x) * Ψ
        (diagonal (zeroExt n x))
        = c0 * ∫⁻ z in interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ),
          ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |z j - x i|)) *
          (ENNReal.ofReal (eigDensity (((q : ℝ) - 1) / 2) z) * F (diagonal (zeroExt n z))) := by
      intro x hx
      have h4 := hc0 F hFm hF x hx
      have e1 : (((q + 1 : ℕ) : ℝ) - 1) / 2 = (q : ℝ) / 2 := by push_cast; ring
      have e2 : ((q : ℝ) + 1) / 2 - 1 = ((q : ℝ) - 1) / 2 := by ring
      rw [e2] at h4
      rw [e1]
      exact h4
    have hGm : Measurable fun z : Fin (p + 1) → ℝ =>
        ENNReal.ofReal (eigDensity (((q : ℝ) - 1) / 2) z) * F (diagonal (zeroExt n z)) := by
      refine (measurable_eigDensity _ _).ennreal_ofReal.mul (hFm.comp ?_)
      have := measurable_diag_add n (measurable_zeroExt n (p + 1))
        (measurable_const (a := (0 : Fin n → ℝ)))
      simpa using this
    rw [setLIntegral_congr_fun (measurableSet_decreasingPos p) h3]
    rw [lintegral_const_mul' _ _ hc0t, lintegral_interlace_swap hGm]

end

end MathlibExt.Probability.TracyWidom
