/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorTransport
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionRefinement

/-!
# Integer refinement on actual annihilator and quotient representatives

The relation a·m=n·b sends an n-annihilated element x to the m-annihilated element
a·x, and sends its n-quotient class to the m-quotient class of b·x. These two maps
are natural in the original group. For a scalar multiple k·n, the annihilator
inclusion is injective while the quotient forgetting map is surjective. The
construction uses the two original integer multipliers and actual subgroups;
it does not assume an isomorphism or a torsion outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

/-- The upper integer multiplier sends the n-annihilator into the m-annihilator. -/
def annihilatorRefinement (G : AddCommGrpCat.{u}) (n m a b : ℤ) (h : a * m = n * b) :
    annihilatorGroup G n ⟶ annihilatorGroup G m :=
  AddCommGrpCat.ofHom
    (((groupScalar G a).hom.comp (groupScalar G n).hom.ker.subtype).codRestrict _ (by
      intro x
      change m • (a • x.val) = 0
      rw [smul_smul, mul_comm m a, h, mul_comm n b, ← smul_smul]
      exact congrArg (fun y : G => b • y) x.property |>.trans (smul_zero _)))

/-- The annihilator representative is multiplied by a. -/
@[simp]
theorem annihilatorRefinement_val (G : AddCommGrpCat.{u}) (n m a b : ℤ)
    (h : a * m = n * b) (x : annihilatorGroup G n) :
    (annihilatorRefinement G n m a b h x).val = a • x.val := by
  rfl

/-- The lower integer multiplier descends through the scalar image subgroups. -/
def scalarQuotientRefinement (G : AddCommGrpCat.{u}) (n m a b : ℤ)
    (h : a * m = n * b) : scalarQuotientGroup G n ⟶ scalarQuotientGroup G m :=
  AddCommGrpCat.ofHom (QuotientAddGroup.map (groupScalar G n).hom.range
    (groupScalar G m).hom.range (groupScalar G b).hom (by
      rintro x ⟨y, rfl⟩
      refine ⟨a • y, ?_⟩
      change m • (a • y) = b • (n • y)
      rw [smul_smul, smul_smul, mul_comm m a, h, mul_comm n b]))

/-- The quotient representative is multiplied by b. -/
@[simp]
theorem scalarQuotientRefinement_mk (G : AddCommGrpCat.{u}) (n m a b : ℤ)
    (h : a * m = n * b) (x : G) :
    scalarQuotientRefinement G n m a b h (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (b • x) := by
  rfl

/-- Original group transport commutes with the annihilator refinement. -/
theorem annihilatorRefinement_naturality {G H : AddCommGrpCat.{u}}
    (n m a b : ℤ) (h : a * m = n * b) (f : G ⟶ H) :
    annihilatorRefinement G n m a b h ≫ annihilatorMap m f =
      annihilatorMap n f ≫ annihilatorRefinement H n m a b h := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change f.hom (a • x.val) = a • f.hom x.val
  exact map_zsmul f.hom a x.val

/-- Original group transport commutes with the quotient refinement. -/
theorem scalarQuotientRefinement_naturality {G H : AddCommGrpCat.{u}}
    (n m a b : ℤ) (h : a * m = n * b) (f : G ⟶ H) :
    scalarQuotientRefinement G n m a b h ≫ scalarQuotientMap m f =
      scalarQuotientMap n f ≫ scalarQuotientRefinement H n m a b h := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  change QuotientAddGroup.mk (f.hom (b • x)) = QuotientAddGroup.mk (b • f.hom x)
  rw [map_zsmul]

/-- The smaller annihilator includes injectively into the annihilator of a scalar multiple. -/
theorem annihilator_to_multiple_injective (G : AddCommGrpCat.{u}) (n k : ℤ) :
    Function.Injective (annihilatorRefinement G n (k * n) 1 k (by simp [mul_comm])) := by
  intro x y h
  apply Subtype.ext
  have hv := congrArg Subtype.val h
  simpa only [annihilatorRefinement_val, one_smul] using hv

/-- Forgetting the larger scalar image is surjective on the quotient groups. -/
theorem scalar_quotient_from_multiple_surjective (G : AddCommGrpCat.{u}) (n k : ℤ) :
    Function.Surjective (scalarQuotientRefinement G (k * n) n k 1 (by simp)) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  simp only [scalarQuotientRefinement_mk, one_smul]

end CategoryTheory.ShortComplex.ScalarTorsion
