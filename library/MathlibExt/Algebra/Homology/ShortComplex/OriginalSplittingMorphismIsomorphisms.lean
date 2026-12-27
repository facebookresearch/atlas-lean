/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingMorphismComposition

/-!
# Inverses in endpoint-defect coordinates

If `p` and `q` are endpoint isomorphisms, the inverse defect is
`-(q.inv ≫ d ≫ p.inv)`. The coordinate composition formula proves
both inverse identities and constructs a short-complex isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S T : ShortComplex C}

/-- The inverse defect for endpoint isomorphisms `p`, `q` is `-(q.inv ≫ d ≫ p.inv)`. -/
def inverseDefect
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) : T.X₃ ⟶ S.X₁ :=
  -(q.inv ≫ d ≫ p.inv)

/-- The forward and inverse defect coordinates compose to zero on the source. -/
theorem inverseDefect_left
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    d ≫ p.inv + q.hom ≫ inverseDefect p q d = 0 := by
  simp only [inverseDefect, Preadditive.comp_neg, ← Category.assoc,
    q.hom_inv_id, Category.id_comp, add_neg_cancel]

/-- The inverse and forward defect coordinates compose to zero on the target. -/
theorem inverseDefect_right
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    inverseDefect p q d ≫ p.hom + q.inv ≫ d = 0 := by
  simp only [inverseDefect, Preadditive.neg_comp, Category.assoc,
    p.inv_hom_id, Category.comp_id, neg_add_cancel]

/-- Endpoint isomorphisms and a defect coordinate construct a short-complex isomorphism with the
explicit inverse defect. -/
def isoMk
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) : S ≅ T where
  hom := homMk s t p.hom q.hom d
  inv := homMk t s p.inv q.inv (inverseDefect p q d)
  hom_inv_id := by
    rw [homMk_comp, p.hom_inv_id, q.hom_inv_id,
      inverseDefect_left, homMk_id]
  inv_hom_id := by
    rw [homMk_comp, p.inv_hom_id, q.inv_hom_id,
      inverseDefect_right, homMk_id]

/-- The middle map constructed from endpoint isomorphisms and a defect coordinate is an
isomorphism. -/
theorem homMk_middle_isIso
    (s : S.Splitting) (t : T.Splitting)
    (p : S.X₁ ≅ T.X₁) (q : S.X₃ ≅ T.X₃) (d : S.X₃ ⟶ T.X₁) :
    IsIso (homMk s t p.hom q.hom d).τ₂ := by
  change IsIso (isoMk s t p q d).hom.τ₂
  infer_instance

end CategoryTheory.ShortComplex.Splitting
