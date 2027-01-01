/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.BoxWinding
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Tactic

/-!
# A transverse vector from a rank-one update

For a linear map with a one-dimensional kernel, choose a functional
nonzero on the kernel. The determinant after adding a multiple of that
functional is linear in the vector multiplier. Its coefficient vector is
smooth in the data and works as a transverse direction.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable (A : Coord 3 →L[ℝ] Coord 3) (u : Coord 3 →L[ℝ] ℝ)

/-- The row of coordinates of the functional multiplied by the
adjugate of the matrix of `A`. -/
@[expose] public def transverse : Coord 3 :=
  Matrix.vecMul (fun i => u (Pi.single i 1)) (LinearMap.toMatrix' A.toLinearMap).adjugate

/-- The rank-one determinant identity in coordinates, by
`Matrix.det_add_vecMulVec`. -/
public theorem transverse_update (w : Coord 3) :
    (A + u.smulRight w).det = A.det + transverse A u ⬝ᵥ w := by
  have h : LinearMap.toMatrix' (A + u.smulRight w).toLinearMap =
      LinearMap.toMatrix' A.toLinearMap + Matrix.vecMulVec w (fun i => u (Pi.single i 1)) := by
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.vecMulVec, mul_comm]
  change LinearMap.det (A + u.smulRight w).toLinearMap = LinearMap.det A.toLinearMap + _
  rw [← LinearMap.det_toMatrix', h, Matrix.det_add_vecMulVec, Matrix.dotProduct_mulVec,
    LinearMap.det_toMatrix']
  rfl

private lemma outside_range {w : Coord 3} (hw : ¬ ∃ v, A v = w) {p : Coord 3}
    (hk : ∀ v, A v = 0 → v = u v • p) : (A + u.smulRight w).det ≠ 0 := by
  change LinearMap.det (A + u.smulRight w).toLinearMap ≠ 0
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro v hv
  change A v + u v • w = 0 at hv
  by_cases hu : u v = 0
  · rw [hu, zero_smul, add_zero] at hv
    rw [hk v hv, hu, zero_smul]
  apply False.elim
  refine hw ⟨-(u v)⁻¹ • v, ?_⟩
  rw [map_smul, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg,
    inv_smul_smul₀ hu]

/-- If `p` lies in the kernel of `A`, `u p = 1`, and each kernel vector
`v` equals `u v • p`, adding the update with the transverse vector
gives a bijective linear map. -/
public theorem transverse_bijective (p : Coord 3) (hp : A p = 0) (hu : u p = 1)
    (hk : ∀ v, A v = 0 → v = u v • p) :
    Function.Bijective (A + u.smulRight (transverse A u)) := by
  have h : ¬ Function.Injective A := by
    intro h
    have h0 := h (hp.trans (map_zero A).symm)
    simp [h0] at hu
  have ha : A.det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    (mt LinearMap.ker_eq_bot.mp h)
  have hn : ¬ Function.Surjective A := mt
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr h
  obtain ⟨w, hw⟩ := not_forall.mp hn
  have hd := outside_range A u hw hk
  rw [transverse_update, ha, zero_add] at hd
  have he : (A + u.smulRight (transverse A u)).det ≠ 0 := by
    rw [transverse_update, ha, zero_add, Ne, dotProduct_self_eq_zero]
    rintro eq
    simp [eq] at hd
  let L := (A + u.smulRight (transverse A u)).toLinearMap
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, ← not_not (a := LinearMap.ker L = ⊥)]
    exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr he
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- The transverse vector depends smoothly on the map and functional
when both inputs are smooth at the given point. -/
public theorem smooth_transverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {B : E → Coord 3 →L[ℝ] Coord 3} {l : E → Coord 3 →L[ℝ] ℝ}
    (hB : ContDiffAt ℝ ∞ B x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun y => transverse (B y) (l y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [transverse, Matrix.vecMul, dotProduct, Matrix.adjugate_fin_succ_eq_det_submatrix,
    Matrix.det_fin_two, Matrix.submatrix_apply, LinearMap.toMatrix'_apply,
    ContinuousLinearMap.coe_coe]
  apply ContDiffAt.sum
  intro j _
  fun_prop

end MathlibExt.Geometry.OctahedralWinding
