/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopySquareMap

/-!
# Pasting homotopies along the endpoints of a cofiber square

A specified square homotopy runs from φ followed by v₀ to u₀ followed by φ'.
Homotopies u₀ ∼ u₁ and v₀ ∼ v₁ transport this square to the new endpoint maps.
Its homotopy component is the original component, minus the right-endpoint
homotopy preceded by φ, plus the left-endpoint homotopy followed by φ'.

The construction retains all three homotopies. It does not set their
components to zero and requires only a preadditive category.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- Paste endpoint homotopies onto the two sides of the specified square. -/
def endpointPastedHomotopy :
    Homotopy (φ ≫ v₁) (u₁ ≫ φ') :=
  ((b.compLeft φ).symm.trans h).trans (a.compRight φ')

/-- The pasted homotopy retains the signed sum of all three components. -/
lemma endpointPastedHomotopy_hom (i j : ι) :
    (endpointPastedHomotopy φ φ' h a b).hom i j =
      -(φ.f i ≫ b.hom i j) + h.hom i j + a.hom i j ≫ φ'.f j := by
  simp only [endpointPastedHomotopy, Homotopy.trans, Homotopy.symm,
    Homotopy.compLeft, Homotopy.compRight, Pi.add_apply, Pi.neg_apply]

variable [DecidableRel c.Rel]
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  (hc : ∀ j, ∃ i, c.Rel i j)

/-- The cofiber map obtained after the specified endpoint pasting. -/
def endpointPastedCofiberMap :
    homotopyCofiber φ ⟶ homotopyCofiber φ' :=
  homotopySquareMap φ φ' hc u₁ v₁ (endpointPastedHomotopy φ φ' h a b)

/-- Its unshifted input uses the new right-endpoint map. -/
@[reassoc (attr := simp)]
lemma inr_endpointPastedCofiberMap :
    inr φ ≫ endpointPastedCofiberMap φ φ' h a b hc = v₁ ≫ inr φ' := by
  exact inr_homotopySquareMap φ φ' hc u₁ v₁
    (endpointPastedHomotopy φ φ' h a b)

/-- Its shifted-to-unshifted reader detects the signed endpoint-pasting
correction, including when the original square homotopy is zero. -/
@[reassoc (attr := simp)]
lemma inlX_endpointPastedCofiberMap_sndX (i j : ι) (hij : c.Rel j i) :
    inlX φ i j hij ≫ (endpointPastedCofiberMap φ φ' h a b hc).f j ≫ sndX φ' j =
      -(φ.f i ≫ b.hom i j) + h.hom i j + a.hom i j ≫ φ'.f j := by
  rw [endpointPastedCofiberMap, inlX_homotopySquareMap_f_sndX,
    endpointPastedHomotopy_hom]

end HomologicalComplex.homotopyCofiber
