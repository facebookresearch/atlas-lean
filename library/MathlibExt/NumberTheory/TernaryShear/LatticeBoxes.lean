/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.IntegralBases
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Short independent integral columns

For a nonsingular frame with separation `δ > 0`, take boxes with one
half-width `L > δ` and two of size `δ / 4`. If the product of these
half-widths exceeds the absolute determinant, each box contains a nonzero
lattice vector. The long coordinate dominates the other two, so the three
choices of direction give independent vectors.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

/-- Every nonzero integral column has image of sup norm at least `δ`. -/
def Separated (δ : ℝ) (g : Mat) : Prop := ∀ n : IVec, n ≠ 0 → δ ≤ ‖g *ᵥ embed n‖

/-- For a nonsingular matrix, the preimage of a symmetric box of
nonnegative half-widths has volume eight times their product divided by
the absolute determinant. Use `Real.map_matrix_volume_pi_eq_smul_volume_pi`
and `Real.volume_Icc_pi`. -/
private theorem volume_box {g : Mat} (hg : g.det ≠ 0) {w : Vec} (hw : ∀ i, 0 ≤ w i) :
    volume ((g.toLin') ⁻¹' Icc (-w) w) =
      ENNReal.ofReal (8 * (∏ i, w i) / |g.det|) := by
  rw [← Measure.map_apply g.toLin'.continuous_of_finiteDimensional.measurable measurableSet_Icc,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hg, smul_apply, smul_eq_mul,
    Real.volume_Icc_pi, Fin.prod_univ_three, Fin.prod_univ_three]
  have h (i) : 0 ≤ w i - (-w) i := sub_nonneg.mpr ((neg_nonpos.mpr (hw i)).trans (hw i))
  rw [← ENNReal.ofReal_mul (h 0), ← ENNReal.ofReal_mul (mul_nonneg (h 0) (h 1)),
    ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
  simp only [Pi.neg_apply]
  congr 1
  ring

/-- For a nonsingular frame and nonnegative box half-widths whose product
exceeds its absolute determinant, some nonzero integral column maps
into the symmetric box. Apply
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`
to the standard integer lattice. -/
theorem box_vector {g : Mat} (hg : g.det ≠ 0) {w : Vec} (hw : ∀ i, 0 ≤ w i)
    (hvol : |g.det| < ∏ i, w i) :
    ∃ n : IVec, n ≠ 0 ∧ ∀ i, |(g *ᵥ embed n) i| ≤ w i := by
  let b := Pi.basisFun ℝ (Fin 3)
  have hf : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  have hs : ∀ x ∈ g.toLin' ⁻¹' Icc (-w) w, -x ∈ g.toLin' ⁻¹' Icc (-w) w := by
    rintro x ⟨hl, hu⟩
    rw [mem_preimage, map_neg, mem_Icc]
    exact ⟨neg_le_neg hu, neg_le.mp hl⟩
  have hμ : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ Vec <
      volume (g.toLin' ⁻¹' Icc (-w) w) := by
    rw [hf, volume_box hg hw, Module.finrank_pi, Fintype.card_fin, one_mul,
      ENNReal.lt_ofReal_iff_toReal_lt (by norm_num)]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [lt_div_iff₀ (abs_pos.mpr hg)]
    linarith
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : DiscreteTopology L := ZSpan.discreteTopology_pi_basisFun
  have : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨x, hx, hm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs ((convex_Icc (-w) w).linear_preimage _) hμ
  have hi (i : Fin 3) : ∃ z : ℤ, (z : ℝ) = (x : Vec) i :=
    (b.mem_span_iff_repr_mem ℤ x).mp x.property i
  choose n hn using hi
  have he : embed n = (x : Vec) := funext hn
  refine ⟨n, fun h => hx (Subtype.ext (he.symm.trans (h ▸ embed_zero))), fun i => ?_⟩
  rw [he, abs_le]
  exact ⟨hm.1 i, hm.2 i⟩

private theorem in_box {δ L : ℝ} (hδ : 0 < δ) (hL : δ < L) {g : Mat}
    (hg : g.det ≠ 0) (hs : Separated δ g) (hvol : |g.det| < L * (δ / 4) ^ 2) (j : Fin 3) :
    ∃ n : IVec, δ ≤ |(g *ᵥ embed n) j| ∧
      (∀ i, i ≠ j → |(g *ᵥ embed n) i| ≤ δ / 4) ∧ ∀ i, |(g *ᵥ embed n) i| ≤ L := by
  let w : Vec := fun i => if i = j then L else δ / 4
  have hw (i) : 0 ≤ w i := by unfold w; split <;> linarith
  have hp : ∏ i, w i = L * (δ / 4) ^ 2 := by
    rw [Fin.prod_univ_three]
    fin_cases j <;> simp [w] <;> ring
  obtain ⟨n, hn, h⟩ := box_vector hg hw (hp.symm ▸ hvol)
  have off (i) (hi : i ≠ j) : |(g *ᵥ embed n) i| ≤ δ / 4 := by
    simpa only [w, ite_eq_right hi] using h i
  refine ⟨n, ?_, off, fun i => (h i).trans ?_⟩
  · by_contra! hlt
    apply (hs n hn).not_gt
    rw [pi_norm_lt_iff hδ]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi : i = j
    · rwa [hi]
    · exact (off i hi).trans_lt (by linarith)
  · unfold w
    split <;> linarith

/-- In a nonsingular frame with separation `δ > 0`, three boxes of half-widths
`L, δ/4, δ/4` in the respective directions supply an integral matrix of nonzero
determinant with image entries bounded by `L`, provided `δ < L` and the product
of the half-widths exceeds the absolute determinant. Independence follows from
`det_ne_zero_of_sum_col_lt_diag`. -/
theorem short_columns {δ L : ℝ} (hδ : 0 < δ) (hL : δ < L) {g : Mat}
    (hg : g.det ≠ 0) (hs : Separated δ g) (hvol : |g.det| < L * (δ / 4) ^ 2) :
    ∃ R : IMat, R.det ≠ 0 ∧ ‖g * over R‖ ≤ L := by
  choose n hd ho hu using in_box hδ hL hg hs hvol
  let R : IMat := Matrix.of fun i j => n j i
  have he (i j) : (g * over R) i j = (g *ᵥ embed (n j)) i := rfl
  have hdet : (g * over R).det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro k
    simp only [he, Real.norm_eq_abs]
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase k, δ / 4 :=
        Finset.sum_le_sum fun i hi => ho k i (Finset.mem_erase.mp hi).1
      _ < δ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
        norm_num
        linarith
      _ ≤ _ := hd k
  refine ⟨R, fun h => hdet ?_, ?_⟩
  · rw [det_mul, det_over, h, Int.cast_zero, mul_zero]
  · rw [Matrix.norm_le_iff (hδ.trans hL).le]
    exact fun i j => by rw [he, Real.norm_eq_abs]; exact hu j i

end MathlibExt.NumberTheory.TernaryShear
