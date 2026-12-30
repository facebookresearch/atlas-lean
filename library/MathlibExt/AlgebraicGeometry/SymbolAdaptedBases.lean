/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Adapted bases over a field

A splitting of the boundary map gives a basis in the order required by the
torsion convention. A cochain isomorphism transports both blocks of this basis.
-/

public noncomputable section

open CategoryTheory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

open BoundedProjectiveDeterminants ProjectiveDeterminantModules

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {C D : Complex K}

/-- Over a field, the exterior product of any basis indexed by a finite ordinal belongs
to the determinant submodule, including for an empty basis. -/
theorem basis_mem_determinant {V : Type} [AddCommGroup V] [Module K V] {r : ℕ}
    (b : Module.Basis (Fin r) K V) :
    ExteriorAlgebra.ιMulti K r b ∈ determinantSubmodule K V := by
  let f := (LinearMap.mulRight K (ExteriorAlgebra.ιMulti K r b)).comp (ExteriorAlgebra.ι K)
  have h : f = 0 := by
    apply b.ext
    intro i
    have hi := (ExteriorAlgebra.ιMulti K (r + 1)).map_eq_zero_of_eq (Fin.cons (b i) b)
      (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero _).symm
    rw [ExteriorAlgebra.ιMulti_succ_apply] at hi
    simpa [f, Matrix.vecTail] using hi
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  exact fun v ↦ congrArg (fun g ↦ g v) h

/-- Every bounded finite projective complex over a field admits free term bases
with the required exterior membership proofs. -/
def fieldBases (C : Complex K) : FreeBases K C where
  rank i := Module.finrank K (C.cochain.X i)
  basis _ := Module.finBasis K _
  wedge_mem _ := basis_mem_determinant _

private abbrev cycles (C : Complex K) (i : ℤ) := LinearMap.ker (C.cochain.d i (i + 1)).hom

private def boundary (C : Complex K) (i : ℤ) : C.cochain.X i →ₗ[K] cycles C (i + 1) :=
  (C.cochain.d i (i + 1)).hom.codRestrict _ fun x ↦
    congrArg (fun g : C.cochain.X i ⟶ C.cochain.X (i + 1 + 1) ↦ g x)
      (C.cochain.d_comp_d i (i + 1) (i + 1 + 1))

private theorem surj_iff (i : ℤ) : Function.Surjective (boundary C i) ↔
    Function.Surjective (boundaryMap K C i) := by
  have aux (j : ℤ) (h : i + 1 + 1 = j) : Function.Surjective (boundary C i) ↔
      Function.Surjective ((C.cochain.d i (i + 1)).hom.codRestrict
        (LinearMap.ker (C.cochain.d (i + 1) j).hom)
        fun x ↦
          congrArg (fun g : C.cochain.X i ⟶ C.cochain.X j ↦ g x)
            (C.cochain.d_comp_d i (i + 1) j)) := by
    subst j
    rfl
  exact aux (i + 2) (by omega)

private theorem split_basis (i : ℤ) (h : Function.Surjective (boundary C i))
    {r s : ℕ} (b : Module.Basis (Fin r) K (cycles C i))
    (c : Module.Basis (Fin s) K (cycles C (i + 1))) :
    ∃ (l : Fin s → C.cochain.X i) (t : Module.Basis (Fin (r + s)) K (C.cochain.X i)),
      (∀ j, C.cochain.d i (i + 1) (l j) = (c j).val) ∧
      (t : Fin (r + s) → _) = Fin.append (fun j ↦ (b j).val) l := by
  obtain ⟨g, hg⟩ := (boundary C i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  have hs (x : cycles C (i + 1)) : C.cochain.d i (i + 1) (g x) = x.val :=
    congrArg (fun k ↦ (k x).val) hg
  let e : (cycles C i × cycles C (i + 1)) ≃ₗ[K] C.cochain.X i :=
    { (cycles C i).subtype.coprod g with
      invFun := fun x ↦ (⟨x - g (boundary C i x), by
        rw [LinearMap.mem_ker, map_sub, hs]
        exact sub_self _⟩, boundary C i x)
      left_inv := by
        rintro ⟨x, y⟩
        have e : boundary C i (x.val + g y) = y := by
          ext
          change C.cochain.d i (i + 1) (_ + _) = _
          rw [map_add, show C.cochain.d i (i + 1) x.val = 0 from x.property, zero_add, hs]
        apply Prod.ext
        · apply Subtype.ext
          change x.val + g y - g (boundary C i (x.val + g y)) = x.val
          rw [e, add_sub_cancel_right]
        · exact e
      right_inv := fun x ↦ sub_add_cancel _ _ }
  refine ⟨fun j ↦ g (c j), ((b.prod c).map e).reindex finSumFinEquiv, fun j ↦ hs _, ?_⟩
  funext j
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp [e, Module.Basis.prod_apply]
  · simp [e, Module.Basis.prod_apply]

/-- An acyclic bounded finite projective complex over a field admits adapted
bases, provided every boundary map surjects onto the next kernel. -/
theorem adaptedBases_nonempty (h : ∀ i, Function.Surjective (boundaryMap K C i)) :
    Nonempty (AdaptedBases K C) := by
  let b (i : ℤ) := Module.finBasis K (cycles C i)
  choose l t hl ht using fun i ↦ split_basis i ((surj_iff i).mpr (h i)) (b i) (b (i + 1))
  exact ⟨⟨h, _, b, l, hl, t, ht, fun _ ↦ basis_mem_determinant _⟩⟩

variable (e : C.cochain ≅ D.cochain)

private theorem comm_apply (i : ℤ) (x : C.cochain.X i) :
    D.cochain.d i (i + 1) (e.hom.f i x) = e.hom.f (i + 1) (C.cochain.d i (i + 1) x) :=
  congrArg (fun k : C.cochain.X i ⟶ D.cochain.X (i + 1) ↦ k x) (e.hom.comm i (i + 1))

private def cyclesMap (i : ℤ) : cycles C i →ₗ[K] cycles D i :=
  ((e.hom.f i).hom.comp (cycles C i).subtype).codRestrict _ fun x ↦ by
    change D.cochain.d i (i + 1) (e.hom.f i x.val) = 0
    rw [comm_apply e, show C.cochain.d i (i + 1) x.val = 0 from x.property, map_zero]

private def cyclesEquiv (i : ℤ) : cycles C i ≃ₗ[K] cycles D i :=
  { cyclesMap e i with
    invFun := cyclesMap e.symm i
    left_inv := fun x ↦ Subtype.ext
      ((HomologicalComplex.Hom.isoApp e i).toLinearEquiv.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext
      ((HomologicalComplex.Hom.isoApp e i).toLinearEquiv.apply_symm_apply y.val) }

/-- Transport adapted bases of a bounded finite projective complex over a
field along any cochain isomorphism to another such complex. -/
def AdaptedBases.transport (B : AdaptedBases K C) : AdaptedBases K D where
  acyclic i := by
    apply (surj_iff i).mp
    intro y
    obtain ⟨z, rfl⟩ := (cyclesEquiv e (i + 1)).surjective y
    obtain ⟨x, rfl⟩ := (surj_iff i).mpr (B.acyclic i) z
    exact ⟨e.hom.f i x, Subtype.ext (comm_apply e i x)⟩
  kernelRank := B.kernelRank
  kernelBasis i := (B.kernelBasis i).map (cyclesEquiv e i)
  lift i j := e.hom.f i (B.lift i j)
  lift_source i j := by
    rw [comm_apply e, B.lift_source]
    rfl
  termBasis i := (B.termBasis i).map (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  termBasis_source i := by
    funext j
    rw [Module.Basis.map_apply, B.termBasis_source]
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · rw [Fin.append_left, Fin.append_left]
      rfl
    · rw [Fin.append_right, Fin.append_right]
      rfl
  wedge_mem _ := basis_mem_determinant _

/-- Map all free bases of the terms of a bounded finite projective complex
over a field by the components of a cochain isomorphism. -/
@[expose] def FreeBases.transport (B : FreeBases K C) : FreeBases K D where
  rank := B.rank
  basis i := (B.basis i).map (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  wedge_mem _ := basis_mem_determinant _

/-- Transport along a cochain isomorphism over a field commutes with
forgetting the kernel and lift data of adapted bases. -/
theorem AdaptedBases.transport_asFree (B : AdaptedBases K C) :
    (B.transport e).asFree = B.asFree.transport e := by
  rfl

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
