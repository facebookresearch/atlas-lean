/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.PerfectComplexConcentration
import MathlibExt.Algebra.Homology.DerivedCategory.ConcentratedEndomorphism
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The coordinate ring in degree zero

The complex with the coordinate ring of a commutative ring in degree zero is exact away from degree
zero after base change to a field, and not in degree zero. It has no negative self-extensions.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct
open MathlibExt.Algebra.Homology.PerfectComplexConcentration

namespace MathlibExtTest.Algebra.Homology.PerfectComplexConcentration

universe w u

variable (A : Type u) [CommRing A]

private noncomputable abbrev ringComplex : CochainComplex (ModuleCat.{u} A) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0).obj (ModuleCat.of A A)

private noncomputable def zeroIso : (ringComplex A).X 0 ≅ ModuleCat.of A A :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)

variable {A} in
private theorem isZero_X {i : ℤ} (hi : i ≠ 0) : IsZero ((ringComplex A).X i) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hi

private instance finite (i : ℤ) : Module.Finite A ((ringComplex A).X i) := by
  by_cases hi : i = 0
  · subst hi
    exact Module.Finite.equiv (zeroIso A).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero (isZero_X (A := A) hi)
    infer_instance

private instance projective (i : ℤ) : Module.Projective A ((ringComplex A).X i) := by
  by_cases hi : i = 0
  · subst hi
    exact Module.Projective.of_equiv (zeroIso A).toLinearEquiv.symm
  · have := ModuleCat.subsingleton_of_isZero (isZero_X (A := A) hi)
    infer_instance

variable {K : Type u} [Field K] [Algebra A K]

private theorem isExactAt_of_ne_zero {i : ℤ} (hi : i ≠ 0) : IsExactAt K (ringComplex A) i := by
  have := ModuleCat.subsingleton_of_isZero (isZero_X (A := A) hi)
  exact fun z _ => ⟨0, by rw [map_zero, Subsingleton.elim z 0]⟩

private theorem not_isExactAt_zero : ¬ IsExactAt K (ringComplex A) 0 := by
  intro h
  let e : K ⊗[A] (ringComplex A).X 0 ≃ₗ[K] K ⊗[A] A :=
    LinearEquiv.baseChange A K _ _ (zeroIso A).toLinearEquiv
  have h₁ := ModuleCat.subsingleton_of_isZero (isZero_X (A := A) (i := 0 + 1) (by simp))
  have h₂ := ModuleCat.subsingleton_of_isZero (isZero_X (A := A) (i := 0 - 1) (by simp))
  obtain ⟨y, hy⟩ := h (e.symm (1 ⊗ₜ 1)) (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero] at hy
  have h₃ : (1 : K) ⊗ₜ[A] (1 : A) = 0 := e.symm.injective (hy.symm.trans (map_zero e.symm).symm)
  exact one_ne_zero ((congrArg (Algebra.TensorProduct.rid A K K) h₃).symm.trans
    (by simp) : (0 : K) = 1).symm

private theorem no_negative_self_extensions [HasDerivedCategory.{w} (ModuleCat.{u} A)] (i : ℤ)
    (hi : i < 0) : Subsingleton (DerivedCategory.Q.obj (ringComplex A) ⟶
      (DerivedCategory.Q.obj (ringComplex A))⟦i⟧) :=
  subsingleton_of_forall_residueField (RingHom.id A) (𝟭 (ModuleCat.{u} A)) (fun _ => rfl) {0}
    (fun _ hj => isZero_X (by simpa using hj)) (fun _ _ => ⟨0, fun _ => isExactAt_of_ne_zero A⟩) i hi

/-- With both degrees equal, an object whose complex in one degree has at most one endomorphism in
the derived category is zero. -/
private theorem isZero_of_subsingleton_end {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory.{w} C] {k : Type*} [Field k] [Linear k C] (E : C)
    (h : Subsingleton (DerivedCategory.Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj E) ⟶
      (DerivedCategory.Q.obj ((HomologicalComplex.single C (.up ℤ) 0).obj E))⟦(0 : ℤ) - 0⟧)) :
    IsZero E := by
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 E
  exact DerivedCategory.isZero_of_subsingleton_shift (K := k) (c := 1) (c' := 1) e.inv (by simp)
    e.hom (by simp) e.inv (by simp) e.hom (by simp) one_ne_zero one_ne_zero (by simp) (by simp) h

end MathlibExtTest.Algebra.Homology.PerfectComplexConcentration
