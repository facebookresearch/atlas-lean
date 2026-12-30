/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Pairing
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orientation and conformality of the celestial action

On tangent vectors, the direction map scales a spatial rotation by the reciprocal ray time.

## i. Overview

Suppose a restricted Lorentz transformation sends `(1, p)` to `r (1, q)` with `r > 0`.
Subtracting the time component times `q` from the spatial part of the image of `(0, v)`
gives a linear map `W`. Dividing `W` by `r` gives the derivative of the direction map.
On the tangent plane `p ⬝ᵥ v = 0`, Minkowski pairing shows that `W` preserves dot products
and takes values in the tangent plane at `q`.

Extend this tangent isometry by sending the outward normal `p` to `q`. Two block shears
give `r * det W = 1`, and the extension multiplies the determinant by `r`. This proves
the orientation statement directly from the proper Lorentz condition.

## ii. Key results

- `conformal` gives the derivative, positive scale and normal-preserving rotation.

## iii. Table of contents

- A. Differentiating the time normalization
- B. The tangent isometry
- C. Orientation of the extension
- D. Conformality

## iv. References

- `LorentzGroup.CelestialSphere.lorentz_pairing` for the Minkowski form.
- `Matrix.det_one_add_replicateCol_mul_replicateRow` for the rank-one determinant identity.
-/

namespace LorentzGroup.CelestialSphere

open Matrix

noncomputable section

local notation "V" => Fin 3 → ℝ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Idx" => Fin 1 ⊕ Fin 3

/-! ## A. Differentiating the time normalization -/

/-- The three spatial columns of the Lorentz matrix, including their time entries. -/
private def spatialPart (L : restricted 3) : Matrix Idx (Fin 3) ℝ :=
  L.1.1.submatrix id Sum.inr

/-- Embed a spatial displacement as an event with zero time component. -/
private def offset (v : V) : Event := Sum.elim (fun _ => 0) v

private lemma mul_offset (L : restricted 3) (v : V) :
    L.1.1 *ᵥ offset v = spatialPart L *ᵥ v := by
  funext i
  simp [mulVec, dotProduct, Fintype.sum_sum_type, offset, spatialPart]

private lemma mul_ray_apply (L : restricted 3) (v : V) (i : Idx) :
    (L.1.1 *ᵥ ray v) i = L.1.1 i (.inl 0) + (spatialPart L *ᵥ v) i := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, ray, spatialPart]

/-- Send `v` to `u - b • q` when the Lorentz image of `(0, v)` is `(b, u)`. -/
private def projected (L : restricted 3) (q : V) : Mat :=
  L.1.1.toBlocks₂₂ - replicateCol (Fin 1) q * L.1.1.toBlocks₁₂

private lemma projected_apply (L : restricted 3) (q v : V) :
    projected L q *ᵥ v = (fun i => (spatialPart L *ᵥ v) (.inr i)) -
      (spatialPart L *ᵥ v) (.inl 0) • q := by
  rw [projected, sub_mulVec, ← mulVec_mulVec]
  have he : replicateCol (Fin 1) q *ᵥ (L.1.1.toBlocks₁₂ *ᵥ v) =
      (spatialPart L *ᵥ v) (.inl 0) • q := by
    funext i
    rw [mulVec, dotProduct, Fintype.sum_unique, replicateCol_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [he]
  rfl

private lemma direction_deriv (L : restricted 3) (p q : Sky) (r : ℝ) (hr : 0 < r)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) :
    HasFDerivAt (direction L)
      (r⁻¹ • (projected L q.val).mulVecLin.toContinuousLinearMap) p.val := by
  let T : (Fin 3 → ℝ) →L[ℝ] Event := (spatialPart L).mulVecLin.toContinuousLinearMap
  have hd : HasFDerivAt (fun x => L.1.1 *ᵥ ray x) T p.val := by
    have e : (fun x => L.1.1 *ᵥ ray x) = fun x => (fun i => L.1.1 i (.inl 0)) + T x :=
      funext fun x => funext fun i => mul_ray_apply L x i
    rw [e]
    exact T.hasFDerivAt.const_add _
  have ht : (L.1.1 *ᵥ ray p.val) (.inl 0) = r := by
    rw [h]
    simp [ray]
  have hn : (L.1.1 *ᵥ ray p.val) (.inl 0) ≠ 0 := by rw [ht]; exact hr.ne'
  have hi := (hasFDerivAt_inv hn).comp p.val (hasFDerivAt_pi'.mp hd (.inl 0))
  apply hasFDerivAt_pi'.mpr
  intro i
  have hf := (hasFDerivAt_pi'.mp hd (.inr i)).mul hi
  simp only [direction, div_eq_mul_inv]
  refine hf.congr_fderiv ?_
  ext v
  change (L.1.1 *ᵥ ray p.val) (.inr i) *
      ((spatialPart L *ᵥ v) (.inl 0) * (-((L.1.1 *ᵥ ray p.val) (.inl 0) ^ 2)⁻¹)) +
      ((L.1.1 *ᵥ ray p.val) (.inl 0))⁻¹ * (spatialPart L *ᵥ v) (.inr i) =
    r⁻¹ * (projected L q.val *ᵥ v) i
  rw [ht, h, projected_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ray, Sum.elim_inr, Pi.sub_apply]
  field_simp
  ring

/-! ## B. The tangent isometry -/

private lemma normal_component (L : restricted 3) (p q : Sky) (r : ℝ)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) (v : V) :
    r * (q.val ⬝ᵥ (projected L q.val *ᵥ v)) = p.val ⬝ᵥ v := by
  have hp := lorentz_pairing L (ray p.val) (offset v)
  dsimp only at hp
  rw [h, mul_offset] at hp
  change r * 1 * (spatialPart L *ᵥ v) (.inl 0) -
    (r • q.val) ⬝ᵥ (fun i => (spatialPart L *ᵥ v) (.inr i)) = 1 * 0 - p.val ⬝ᵥ v at hp
  rw [smul_dotProduct, smul_eq_mul] at hp
  rw [projected_apply, dotProduct_sub, dotProduct_smul, q.property, smul_eq_mul]
  linarith only [hp]

private lemma tangent_pair (L : restricted 3) (q : Sky) (v w : V)
    (hv : q.val ⬝ᵥ (projected L q.val *ᵥ v) = 0)
    (hw : q.val ⬝ᵥ (projected L q.val *ᵥ w) = 0) :
    (projected L q.val *ᵥ v) ⬝ᵥ (projected L q.val *ᵥ w) = v ⬝ᵥ w := by
  have hp := lorentz_pairing L (offset v) (offset w)
  dsimp only at hp
  rw [mul_offset, mul_offset] at hp
  simp only [offset, Sum.elim_inl, Sum.elim_inr, mul_zero] at hp
  have he (x : V) (hx : q.val ⬝ᵥ (projected L q.val *ᵥ x) = 0) :
      q.val ⬝ᵥ (fun i => (spatialPart L *ᵥ x) (.inr i)) =
        (spatialPart L *ᵥ x) (.inl 0) := by
    rw [projected_apply, dotProduct_sub, dotProduct_smul, q.property, smul_eq_mul, mul_one] at hx
    exact sub_eq_zero.mp hx
  rw [projected_apply, projected_apply]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    q.property, dotProduct_comm _ q.val, he v hv, he w hw]
  linarith only [hp]

private lemma outer_apply (u a v : V) : vecMulVec u a *ᵥ v = (a ⬝ᵥ v) • u := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

/-- For unit `p`, agree with `W` on the plane orthogonal to `p` and send `p` to `q`. -/
private def extension (W : Mat) (p q : V) : Mat :=
  W + vecMulVec (q - W *ᵥ p) p

private lemma extension_apply (W : Mat) (p q v : V) :
    extension W p q *ᵥ v = W *ᵥ (v - (p ⬝ᵥ v) • p) + (p ⬝ᵥ v) • q := by
  rw [extension, add_mulVec, outer_apply, mulVec_sub, mulVec_smul, smul_sub]
  abel

private lemma orthogonal_of_dot (R : Mat)
    (h : ∀ v w, (R *ᵥ v) ⬝ᵥ (R *ᵥ w) = v ⬝ᵥ w) : R ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff', ext_iff_mulVec]
  intro v
  rw [one_mulVec]
  funext i
  have he := h (Pi.single i 1) v
  rw [← vecMul_transpose R (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    single_dotProduct, single_dotProduct, one_mul, one_mul] at he
  exact he

private lemma extension_orthogonal (L : restricted 3) (p q : Sky) (r : ℝ) (hr : 0 < r)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) :
    extension (projected L q.val) p.val q.val ∈ orthogonalGroup (Fin 3) ℝ := by
  let t (v : V) := v - (p.val ⬝ᵥ v) • p.val
  have ht (v : V) : q.val ⬝ᵥ (projected L q.val *ᵥ t v) = 0 := by
    apply mul_left_cancel₀ hr.ne'
    rw [normal_component L p q r h, mul_zero]
    simp [t, dotProduct_sub, dotProduct_smul, p.property]
  apply orthogonal_of_dot
  intro v w
  rw [extension_apply, extension_apply]
  change (projected L q.val *ᵥ t v + (p.val ⬝ᵥ v) • q.val) ⬝ᵥ
    (projected L q.val *ᵥ t w + (p.val ⬝ᵥ w) • q.val) = _
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    q.property, dotProduct_comm _ q.val, ht, tangent_pair L q _ _ (ht v) (ht w)]
  simp only [t, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    p.property, dotProduct_comm _ p.val]
  ring

/-! ## C. Orientation of the extension -/

/-- The block shear sending an event `(t, v)` to `(t, v + t • u)`. -/
private def shear (u : V) : Matrix Idx Idx ℝ :=
  fromBlocks 1 0 (replicateCol (Fin 1) u) 1

private lemma shear_det (u : V) : (shear u).det = 1 := by
  rw [shear, det_fromBlocks_zero₁₂, det_one, det_one, one_mul]

private lemma ray_column (L : restricted 3) (p q : Sky) (r : ℝ)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) :
    L.1.1 * shear p.val = fromBlocks (r • 1) L.1.1.toBlocks₁₂
      (r • replicateCol (Fin 1) q.val) L.1.1.toBlocks₂₂ := by
  have ht : L.1.1.toBlocks₁₁ + L.1.1.toBlocks₁₂ * replicateCol (Fin 1) p.val = r • 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [← replicateCol_mulVec, Matrix.add_apply, replicateCol_apply, Matrix.smul_apply,
      Matrix.one_apply_eq]
    have he := congrFun h (.inl 0)
    rw [mul_ray_apply] at he
    exact he
  have hs : L.1.1.toBlocks₂₁ + L.1.1.toBlocks₂₂ * replicateCol (Fin 1) p.val =
      r • replicateCol (Fin 1) q.val := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [← replicateCol_mulVec, Matrix.add_apply, replicateCol_apply, Matrix.smul_apply,
      replicateCol_apply]
    have he := congrFun h (.inr i)
    rw [mul_ray_apply] at he
    exact he
  conv_lhs =>
    lhs
    rw [← fromBlocks_toBlocks L.1.1]
  rw [shear, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, ht, hs]

private lemma projected_det (L : restricted 3) (p q : Sky) (r : ℝ)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) : r * (projected L q.val).det = 1 := by
  have hneg : replicateCol (Fin 1) (-q.val) = -replicateCol (Fin 1) q.val := by
    ext
    rfl
  have htri : shear (-q.val) * (L.1.1 * shear p.val) =
      fromBlocks (r • 1) L.1.1.toBlocks₁₂ 0 (projected L q.val) := by
    rw [ray_column L p q r h, shear, fromBlocks_multiply, hneg]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_smul, Matrix.mul_one,
      smul_zero, smul_neg, neg_add_cancel, Matrix.neg_mul, neg_add_eq_sub, projected]
  have hd := congrArg Matrix.det htri
  have hp : L.1.1.det = 1 := L.2.1
  rw [det_mul, det_mul, shear_det, shear_det, hp, one_mul, one_mul, det_fromBlocks_zero₂₁,
    det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hd
  exact hd.symm

private lemma extension_det (W : Mat) (p q : Sky) (r : ℝ)
    (hd : r * W.det = 1) (hn : ∀ v, r * (q.val ⬝ᵥ (W *ᵥ v)) = p.val ⬝ᵥ v) :
    (extension W p.val q.val).det = 1 := by
  let u := r • (q.val - W *ᵥ p.val)
  have hf : (1 + vecMulVec u q.val) * W = extension W p.val q.val := by
    apply ext_iff_mulVec.mpr
    intro v
    rw [← mulVec_mulVec, add_mulVec, one_mulVec, outer_apply, extension, add_mulVec, outer_apply]
    dsimp only [u]
    rw [smul_smul, mul_comm _ r, hn]
  have hc : (1 + vecMulVec u q.val).det = r := by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    dsimp only [u]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, q.property]
    have he := hn p.val
    rw [p.property] at he
    linarith only [he]
  rw [← hf, det_mul, hc]
  exact hd

/-! ## D. Conformality -/

/-- If a restricted Lorentz transformation sends the time-one ray of the unit direction
`p` to `r` times the time-one ray of `q` with `r > 0`, its spatial direction map has a
Fréchet derivative at `p`. On the tangent plane this derivative is a positive multiple
of a rotation in `SO(3)` sending the outward normal `p` to `q`. -/
public lemma conformal (L : restricted 3) (p q : Sky) (r : ℝ) (hr : 0 < r)
    (h : L.1.1 *ᵥ ray p.val = r • ray q.val) :
    ∃ (D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (c : ℝ) (R : specialOrthogonalGroup (Fin 3) ℝ),
      HasFDerivAt (direction L) D p.val ∧ 0 < c ∧ R.1 *ᵥ p.val = q.val ∧
      ∀ v : Fin 3 → ℝ, p.val ⬝ᵥ v = 0 → D v = c • (R.1 *ᵥ v) := by
  let W := projected L q.val
  have hR : extension W p.val q.val ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨extension_orthogonal L p q r hr h,
      extension_det W p q r (projected_det L p q r h) (normal_component L p q r h)⟩
  refine ⟨_, r⁻¹, ⟨_, hR⟩, direction_deriv L p q r hr h, inv_pos.mpr hr, ?_, ?_⟩
  · change extension W p.val q.val *ᵥ p.val = q.val
    rw [extension_apply, p.property, one_smul, sub_self, mulVec_zero, one_smul, zero_add]
  · intro v hv
    change r⁻¹ • (W *ᵥ v) = r⁻¹ • (extension W p.val q.val *ᵥ v)
    rw [extension_apply, hv, zero_smul, sub_zero, zero_smul, add_zero]

end

end LorentzGroup.CelestialSphere
