/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.CyclicAlgebraChart
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Frames over a local test ring

A tuple in a free module of rank `n` mapping to the standard basis under a
semilinear reduction to the residue field is a basis. This both lifts cyclicity
and permits an arbitrary choice of frame reducing to the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Matrix

universe u

variable {R k M : Type u} [CommRing R] [Field k] [AddCommGroup M] [Module R M]
  {n : ℕ}

/-- Coordinates of a semilinear map in a frame, by the basis expansion
`Module.Basis.sum_repr`. -/
lemma semilinear_coordinates (p : R →+* k) (u : M →ₛₗ[p] (Fin n → k))
    (b : M ≃ₗ[R] (Fin n → R)) (z : M) :
    u z = Matrix.of (fun i j ↦ u (b.symm (Pi.single j 1)) i) *ᵥ (p ∘ b z) := by
  have hz : ∑ i, b z i • b.symm (Pi.single i 1) = z := by
    apply b.injective
    rw [map_sum]
    simpa [Pi.basisFun_apply] using (Pi.basisFun R (Fin n)).sum_repr (b z)
  conv_lhs => rw [← hz]
  ext i
  simp only [map_sum, map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec_apply_eq_sum, of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

variable [IsLocalRing R] [Algebra k R]

/-- An invertible reduction implies invertibility of a square matrix over a
local test algebra with residue map `p`, by `Matrix.isUnit_iff_isUnit_det`. -/
lemma isUnit_of_residue (p : R →ₐ[k] k) (T : Matrix (Fin n) (Fin n) R)
    (h : IsUnit (p.toRingHom.mapMatrix T)) : IsUnit T := by
  have : IsLocalHom p.toRingHom := IsLocalHom.of_surjective _ fun c ↦
    ⟨algebraMap k R c, by simp⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_map_unit p.toRingHom _ h)

/-- For a finite free module of rank `n` over a local test ring, lifts of
the standard basis under a semilinear reduction give a frame. This follows
from `Matrix.toLinearEquiv'` applied to the lifted columns. -/
lemma frame_of_reduction [Module.Finite R M] [Module.Free R M]
    (p : R →ₐ[k] k) (hr : Module.finrank R M = n)
    (u : M →ₛₗ[p.toRingHom] (Fin n → k)) (w : Fin n → M) (hw : ∀ i, u (w i) = Pi.single i 1) :
    ∃ b : M ≃ₗ[R] (Fin n → R), (∀ i, b (w i) = Pi.single i 1) ∧
      ∀ z, u z = p ∘ b z := by
  let a := (Module.finBasisOfFinrankEq R M hr).equivFun
  let T := Matrix.of fun i j ↦ a (w j) i
  let L := Matrix.of fun i j ↦ u (a.symm (Pi.single j 1)) i
  have hL : L * p.toRingHom.mapMatrix T = 1 := by
    ext i j
    exact (congrFun ((semilinear_coordinates p.toRingHom u a (w j)).symm.trans (hw j)) i).trans
      (by simp [Pi.single_apply, Matrix.one_apply])
  have ht := isUnit_of_residue p T (IsUnit.of_mul_eq_one L (mul_eq_one_comm.mp hL))
  let b := a.trans (T.toLinearEquiv' ht.invertible).symm
  have hb (i) : b (w i) = Pi.single i 1 := by
    apply (T.toLinearEquiv' ht.invertible).injective
    rw [show b (w i) = (T.toLinearEquiv' ht.invertible).symm (a (w i)) from rfl,
      LinearEquiv.apply_symm_apply]
    exact (mulVec_single_one T i).symm
  refine ⟨b, hb, fun z ↦ ?_⟩
  rw [semilinear_coordinates _ u b z]
  have h : Matrix.of (fun i j ↦ u (b.symm (Pi.single j 1)) i) = 1 := by
    ext i j
    rw [of_apply, ← hb, LinearEquiv.symm_apply_apply, hw, Pi.single_apply, Matrix.one_apply]
  rw [h, one_mulVec]
  rfl

/-- For a finite free module of rank `n` over a local test ring, fix
lifts of the standard basis under a semilinear residue map. Any matrix
reducing to the identity can be prescribed as their columns in a frame
lifting that residue map, by `frame_of_reduction`. -/
lemma frame_with_columns [Module.Finite R M] [Module.Free R M]
    (p : R →ₐ[k] k) (hr : Module.finrank R M = n)
    (u : M →ₛₗ[p.toRingHom] (Fin n → k)) (w : Fin n → M) (hw : ∀ i, u (w i) = Pi.single i 1)
    (T : Matrix (Fin n) (Fin n) R) (ht : p.toRingHom.mapMatrix T = 1) :
    ∃ b : M ≃ₗ[R] (Fin n → R), (∀ i, b (w i) = T.col i) ∧ ∀ z, u z = p ∘ b z := by
  obtain ⟨a, ha, hu⟩ := frame_of_reduction p hr u w hw
  have ht' := isUnit_of_residue p T (ht.symm ▸ isUnit_one)
  refine ⟨a.trans (T.toLinearEquiv' ht'.invertible), ?_, ?_⟩
  · intro i
    change T *ᵥ a (w i) = _
    rw [ha, mulVec_single_one]
  · intro z
    rw [hu]
    change _ = p.toRingHom ∘ (T *ᵥ a z)
    have hmap : p.toRingHom ∘ (T *ᵥ a z) = p.toRingHom.mapMatrix T *ᵥ (p ∘ a z) :=
      funext (p.toRingHom.map_mulVec T (a z))
    rw [hmap, ht, one_mulVec]

omit [IsLocalRing R] [Algebra k R] in
/-- A semilinear map out of a framed module is the coefficient change of
the frame if the two agree on a tuple whose matrix of columns is
invertible, by `Module.Basis.ext`. -/
lemma semilinear_ext_of_columns {S : Type u} [CommRing S] (p : R →+* S)
    (b : M ≃ₗ[R] (Fin n → R)) (w : Fin n → M) (T : Matrix (Fin n) (Fin n) R) (ht : IsUnit T)
    (hw : ∀ i, b (w i) = T.col i) (u : M →ₛₗ[p] (Fin n → S))
    (hu : ∀ i, u (w i) = p ∘ T.col i) (z : M) : u z = p ∘ b z := by
  let v : M →ₛₗ[p] (Fin n → S) :=
    { toFun a := p ∘ b a
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  suffices u = v by exact DFunLike.congr_fun this z
  let a := (T.toLinearEquiv' ht.invertible).trans b.symm
  apply ((Pi.basisFun R (Fin n)).map a).ext
  intro i
  have ha : a (Pi.single i 1) = w i := by
    change b.symm (T *ᵥ Pi.single i 1) = w i
    rw [mulVec_single_one, ← hw, LinearEquiv.symm_apply_apply]
  rw [Module.Basis.map_apply, Pi.basisFun_apply, ha, hu, ← hw]
  rfl

/-- Cyclicity over the residue field lifts to the local ring. Apply
`frame_of_reduction` to vectors in any stable submodule lifting the standard basis. -/
lemma MatrixTriple.cyclic_of_residue (p : R →ₐ[k] k) (t : MatrixTriple R n)
    (h : (t.map p.toRingHom).Cyclic) : t.Cyclic := by
  intro U hv hX hY
  let V : Submodule k (Fin n → k) :=
    { carrier := {v | ∃ w ∈ U, p ∘ w = v}
      add_mem' := by
        rintro _ _ ⟨w, hw, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨w + z, U.add_mem hw hz, by ext; simp⟩
      zero_mem' := ⟨0, U.zero_mem, by ext; simp⟩
      smul_mem' := by
        rintro c _ ⟨w, hw, rfl⟩
        exact ⟨algebraMap k R c • w, U.smul_mem _ hw, by ext; simp⟩ }
  have hV : V = ⊤ := by
    refine h _ ⟨_, hv, rfl⟩ ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hX _ hw, funext (p.toRingHom.map_mulVec _ _)⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hY _ hw, funext (p.toRingHom.map_mulVec _ _)⟩
  choose w hw hw' using (show ∀ i : Fin n, ∃ w ∈ U, p ∘ w = Pi.single i 1 from
    fun i ↦ show Pi.single i 1 ∈ V by rw [hV]; trivial)
  let u : (Fin n → R) →ₛₗ[p.toRingHom] (Fin n → k) :=
    { toFun w := p ∘ w
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  obtain ⟨b, hb, -⟩ := frame_of_reduction p (Module.finrank_fin_fun R) u w hw'
  refine top_unique fun z _ ↦ ?_
  have hrep : ∑ i, b z i • w i = z := by
    apply b.injective
    rw [map_sum]
    simpa [Pi.basisFun_apply, hb] using (Pi.basisFun R (Fin n)).sum_repr (b z)
  exact hrep ▸ U.sum_mem (fun i _ ↦ U.smul_mem _ (hw i))

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
