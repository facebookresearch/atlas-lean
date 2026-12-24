/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! # Testing an operator norm on two finite sphere nets -/

namespace InformationTheory

open scoped RealInnerProductSpace

-- A nearby unit direction captures a fraction of the norm of x, with its sign.
private theorem exists_net_direction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Nonempty ι] (U : ι → H)
    {ε : ℝ} (hU : ∀ i, ‖U i‖ = 1)
    (hnet : ∀ y : H, ‖y‖ = 1 → ∃ i, ‖y - U i‖ ≤ ε) (x : H) :
    ∃ i, (1 - ε ^ 2 / 2) * ‖x‖ ≤ ⟪U i, x⟫ := by
  classical
  by_cases hx : x = 0
  · exact ⟨Classical.choice ‹Nonempty ι›, by simp [hx]⟩
  let y : H := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hback : ‖x‖ • y = x := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  obtain ⟨i, hi⟩ := hnet y hy
  have hs : ‖y - U i‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [norm_sub_sq_real, hy, hU i] at hs
  have hangle : 1 - ε ^ 2 / 2 ≤ ⟪y, U i⟫ := by nlinarith
  refine ⟨i, ?_⟩
  calc
    (1 - ε ^ 2 / 2) * ‖x‖ ≤ ⟪y, U i⟫ * ‖x‖ :=
      mul_le_mul_of_nonneg_right hangle (norm_nonneg x)
    _ = ⟪U i, ‖x‖ • y⟫ := by
      rw [real_inner_smul_right, real_inner_comm y (U i)]
      ring
    _ = ⟪U i, x⟫ := by rw [hback]

/-- **Two finite sphere nets certify a bounded operator’s norm through signed measurements.**
Let `A : E →L[ℝ] F` be a bounded linear operator between real Hilbert spaces `E` and `F`, and
let `0 ≤ ε < 1`. Let `U` and `V` be finite nonempty families of unit vectors in `F` and `E`
such that every unit vector of `F`, respectively `E`, lies within norm distance `ε` of some
`U i`, respectively `V j`. Let `B` be the largest real inner product `⟪U i, A (V j)⟫` over all
pairs `(i, j)`. Then `B ≤ ‖A‖`, `‖A‖ ≤ B / (1 - ε²/2)²` and `‖A‖ ≤ B / (1 - ε)²`. The two
families need not be symmetric or have the same size.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.29(b), p. 552, asks for the bound with `(1 - ε)²` for a
rectangular matrix and two `ε`-nets of the unit spheres, whose points need not lie on the
spheres. This theorem is the case where the net points are unit vectors, in Hilbert spaces;
the Hilbert-space setting and the sharper factor `(1 - ε²/2)²` from the unit-sphere chord
identity are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sphere_net_operator_norm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (A : E →L[ℝ] F) (U : ι → F) (V : κ → E) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hU : ∀ i, ‖U i‖ = 1) (hV : ∀ j, ‖V j‖ = 1)
    (hUnet : ∀ y : F, ‖y‖ = 1 → ∃ i, ‖y - U i‖ ≤ ε)
    (hVnet : ∀ x : E, ‖x‖ = 1 → ∃ j, ‖x - V j‖ ≤ ε) :
    let B := Finset.univ.sup' Finset.univ_nonempty
      (fun ij : ι × κ => ⟪U ij.1, A (V ij.2)⟫)
    B ≤ ‖A‖ ∧ ‖A‖ ≤ B / (1 - ε ^ 2 / 2) ^ 2 ∧ ‖A‖ ≤ B / (1 - ε) ^ 2 := by
  classical
  intro B
  let k := 1 - ε ^ 2 / 2
  have hsq : ε ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hε1) (show 0 < 1 + ε by linarith)]
  have hk : 0 < k := by dsimp only [k]; linarith
  have hentry (i : ι) (j : κ) : ⟪U i, A (V j)⟫ ≤ B :=
    Finset.le_sup' (fun ij : ι × κ => ⟪U ij.1, A (V ij.2)⟫)
      (Finset.mem_univ (i, j))
  have hupper : B ≤ ‖A‖ := by
    refine Finset.sup'_le _ _ fun ij _ => ?_
    calc
      ⟪U ij.1, A (V ij.2)⟫ ≤ ‖U ij.1‖ * ‖A (V ij.2)‖ := real_inner_le_norm _ _
      _ = ‖A (V ij.2)‖ := by rw [hU, one_mul]
      _ ≤ ‖A‖ := by simpa [hV] using A.le_opNorm (V ij.2)
  have hrow (i : ι) : k * ‖A.adjoint (U i)‖ ≤ B := by
    obtain ⟨j, hj⟩ := exists_net_direction V hV hVnet (A.adjoint (U i))
    calc
      k * ‖A.adjoint (U i)‖ ≤ ⟪V j, A.adjoint (U i)⟫ := hj
      _ = ⟪A.adjoint (U i), V j⟫ := real_inner_comm _ _
      _ = ⟪U i, A (V j)⟫ := ContinuousLinearMap.adjoint_inner_left A (V j) (U i)
      _ ≤ B := hentry i j
  have hB : 0 ≤ B :=
    (mul_nonneg hk.le (norm_nonneg _)).trans (hrow (Classical.choice ‹Nonempty ι›))
  have htest (x : E) : k ^ 2 * ‖A x‖ ≤ B * ‖x‖ := by
    obtain ⟨i, hi⟩ := exists_net_direction U hU hUnet (A x)
    have hcs := real_inner_le_norm (A.adjoint (U i)) x
    rw [ContinuousLinearMap.adjoint_inner_left] at hcs
    calc
      k ^ 2 * ‖A x‖ = k * (k * ‖A x‖) := by ring
      _ ≤ k * (‖A.adjoint (U i)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hi.trans hcs) hk.le
      _ = (k * ‖A.adjoint (U i)‖) * ‖x‖ := (mul_assoc _ _ _).symm
      _ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x)
  have hstrong : ‖A‖ ≤ B / k ^ 2 := by
    apply A.opNorm_le_bound (div_nonneg hB (sq_nonneg _))
    intro x
    calc
      ‖A x‖ ≤ (B * ‖x‖) / k ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
        simpa only [mul_comm ‖A x‖ (k ^ 2)] using htest x
      _ = (B / k ^ 2) * ‖x‖ := by ring
  have hcomp : 1 - ε ≤ k := by
    dsimp only [k]
    nlinarith [mul_nonneg hε0 (show 0 ≤ 2 - ε by linarith)]
  have hweak : B / k ^ 2 ≤ B / (1 - ε) ^ 2 :=
    div_le_div_of_nonneg_left hB (sq_pos_of_pos (sub_pos.mpr hε1))
      (pow_le_pow_left₀ (sub_nonneg.mpr hε1.le) hcomp 2)
  exact ⟨hupper, hstrong, hstrong.trans hweak⟩

end InformationTheory
