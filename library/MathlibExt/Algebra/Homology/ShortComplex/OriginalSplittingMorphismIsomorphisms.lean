/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismComposition

/-!
# Earned inverse of actual original split-row morphism coordinates

Actual first and last endpoint isomorphisms give a concrete inverse
of an original split-row morphism. Its defect is the negative original
defect transported through the last inverse and first inverse. The
ordered coordinate composition proves both inverse identities. This
constructs the native short-complex isomorphism from structural
endpoint data, without an expected middle-map or row isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {S T : ShortComplex C}

/-- The actual original inverse defect uses the ordered endpoint inverses. -/
def originalInverseDefect
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) : T.X₃ ⟶ S.X₁ :=
  -(q.inv ≫ d ≫ p.inv)

/-- The actual original forward and inverse defect sum is zero on the source row. -/
theorem originalInverseDefect_left
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    d ≫ p.inv + q.hom ≫ originalInverseDefect p q d = 0 := by
  simp only [originalInverseDefect, Preadditive.comp_neg, ← Category.assoc,
    q.hom_inv_id, Category.id_comp, add_neg_cancel]

/-- The actual original inverse and forward defect sum is zero on the target row. -/
theorem originalInverseDefect_right
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    originalInverseDefect p q d ≫ p.hom + q.inv ≫ d = 0 := by
  simp only [originalInverseDefect, Preadditive.neg_comp, Category.assoc,
    p.inv_hom_id, Category.comp_id, neg_add_cancel]

/-- Actual endpoint isomorphisms construct the original native split-row isomorphism. -/
def originalMorphismIso
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) : S ≅ T where
  hom := originalMorphism s t p.hom q.hom d
  inv := originalMorphism t s p.inv q.inv (originalInverseDefect p q d)
  hom_inv_id := by
    rw [originalMorphism_comp, p.hom_inv_id, q.hom_inv_id,
      originalInverseDefect_left, originalMorphism_id]
  inv_hom_id := by
    rw [originalMorphism_comp, p.inv_hom_id, q.inv_hom_id,
      originalInverseDefect_right, originalMorphism_id]

/-- Actual original middle maps are invertible when their native source endpoints are invertible. -/
theorem originalMorphism_middle_isIso
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    IsIso (originalMorphism s t p.hom q.hom d).τ₂ := by
  change IsIso (originalMorphismIso s t p q d).hom.τ₂
  infer_instance

end CategoryTheory.ShortComplex.Splitting
