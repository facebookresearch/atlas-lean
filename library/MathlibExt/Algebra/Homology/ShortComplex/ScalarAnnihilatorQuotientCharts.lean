/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionBockstein
public import Mathlib.Algebra.Category.Grp.Kernels
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Concrete scalar annihilator and quotient groups

For an abelian group G and integer n, the kernel of n·1 is the subgroup
of elements annihilated by n, and its cokernel is G modulo the image nG. Native
concrete kernel/cokernel cones give the two charts and their inclusion/projection
formulas. These charts turn the scalar Bockstein into a map between the actual
annihilator subgroup and scalar quotient, with the same primitive formula.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

/-- The integer scalar endomorphism of an abelian group. -/
def groupScalar (G : AddCommGrpCat.{u}) (n : ℤ) : G ⟶ G := n • 𝟙 G

/-- The annihilator subgroup object consists of the elements killed by n. -/
abbrev annihilatorGroup (G : AddCommGrpCat.{u}) (n : ℤ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (groupScalar G n).hom.ker

/-- The scalar quotient object is G modulo the range of n·1. -/
abbrev scalarQuotientGroup (G : AddCommGrpCat.{u}) (n : ℤ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (G ⧸ (groupScalar G n).hom.range)

/-- The annihilator chart is the native concrete kernel-model comparison. -/
def annihilatorKernelIso (G : AddCommGrpCat.{u}) (n : ℤ) :
    kernel (groupScalar G n) ≅ annihilatorGroup G n :=
  limit.isoLimitCone ⟨_, AddCommGrpCat.kernelIsLimit (groupScalar G n)⟩

/-- The scalar quotient chart is the native concrete cokernel-model comparison. -/
def scalarQuotientIso (G : AddCommGrpCat.{u}) (n : ℤ) :
    cokernel (groupScalar G n) ≅ scalarQuotientGroup G n :=
  colimit.isoColimitCocone ⟨_, AddCommGrpCat.cokernelIsColimit (groupScalar G n)⟩

/-- The inverse annihilator chart composes to the subgroup inclusion. -/
@[reassoc]
theorem annihilatorKernelIso_inv_ι (G : AddCommGrpCat.{u}) (n : ℤ) :
    (annihilatorKernelIso G n).inv ≫ kernel.ι (groupScalar G n) =
      AddCommGrpCat.ofHom (groupScalar G n).hom.ker.subtype :=
  limit.isoLimitCone_inv_π _ _

/-- The scalar quotient chart composes to the quotient projection. -/
@[reassoc]
theorem scalarQuotientIso_π_hom (G : AddCommGrpCat.{u}) (n : ℤ) :
    cokernel.π (groupScalar G n) ≫ (scalarQuotientIso G n).hom =
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' (groupScalar G n).hom.range) :=
  colimit.isoColimitCocone_ι_hom _ _

/-- An original homomorphism preserves the n-annihilator subgroup. -/
def annihilatorMap {G H : AddCommGrpCat.{u}} (n : ℤ) (f : G ⟶ H) :
    annihilatorGroup G n ⟶ annihilatorGroup H n :=
  AddCommGrpCat.ofHom
    ((f.hom.comp (groupScalar G n).hom.ker.subtype).codRestrict _ (by
      intro x
      change n • f.hom x.val = 0
      rw [← map_zsmul]
      exact congrArg f.hom x.property |>.trans (map_zero _)))

/-- The annihilator map retains the original homomorphism on every annihilated element. -/
@[simp]
theorem annihilatorMap_val {G H : AddCommGrpCat.{u}} (n : ℤ) (f : G ⟶ H)
    (x : annihilatorGroup G n) : (annihilatorMap n f x).val = f.hom x.val := by
  rfl

/-- An original homomorphism descends to the scalar quotient. -/
def scalarQuotientMap {G H : AddCommGrpCat.{u}} (n : ℤ) (f : G ⟶ H) :
    scalarQuotientGroup G n ⟶ scalarQuotientGroup H n :=
  AddCommGrpCat.ofHom (QuotientAddGroup.map (groupScalar G n).hom.range
    (groupScalar H n).hom.range f.hom (by
      rintro x ⟨y, rfl⟩
      exact ⟨f.hom y, (map_zsmul f.hom n y).symm⟩))

/-- The scalar quotient map retains each original representative. -/
@[simp]
theorem scalarQuotientMap_mk {G H : AddCommGrpCat.{u}} (n : ℤ) (f : G ⟶ H) (x : G) :
    scalarQuotientMap n f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f.hom x) := by
  rfl

/-- The annihilator-to-quotient Bockstein is obtained from the native charts. -/
def annihilatorBockstein (R : ShortComplex AddCommGrpCat.{u}) (hR : R.ShortExact) (n : ℤ) :
    annihilatorGroup R.X₃ n ⟶ scalarQuotientGroup R.X₁ n :=
  (annihilatorKernelIso R.X₃ n).inv ≫ bockstein R hR n ≫ (scalarQuotientIso R.X₁ n).hom

/-- Original primitives compute the annihilator Bockstein through the subgroup
and scalar quotient. -/
theorem annihilatorBockstein_primitive (R : ShortComplex AddCommGrpCat.{u})
    (hR : R.ShortExact) (n : ℤ) {A : AddCommGrpCat.{u}}
    (x₃ : A ⟶ annihilatorGroup R.X₃ n) (x₂ : A ⟶ R.X₂) (x₁ : A ⟶ R.X₁)
    (h₂ : x₂ ≫ R.g = x₃ ≫ AddCommGrpCat.ofHom (groupScalar R.X₃ n).hom.ker.subtype)
    (h₁ : x₁ ≫ R.f = x₂ ≫ groupScalar R.X₂ n) :
    x₃ ≫ annihilatorBockstein R hR n =
      x₁ ≫ AddCommGrpCat.ofHom (QuotientAddGroup.mk' (groupScalar R.X₁ n).hom.range) := by
  have h := bockstein_primitive R hR n
    (x₃ ≫ (annihilatorKernelIso R.X₃ n).inv) x₂ x₁
    (by rw [Category.assoc, annihilatorKernelIso_inv_ι]; exact h₂) h₁
  have hc := congrArg (fun f => f ≫ (scalarQuotientIso R.X₁ n).hom) h
  simpa only [annihilatorBockstein, Category.assoc, scalarQuotientIso_π_hom] using hc

end CategoryTheory.ShortComplex.ScalarTorsion
