/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingHomotopy

/-!
# Coherence of endpoint homotopy pasting

Reflexive endpoint homotopies leave the square homotopy unchanged. Pasting
successive endpoint homotopies agrees with pasting their native transitive
composites. The same equality holds for the induced cofiber maps.
These statements concern specified homotopies, with their components retained.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  {u₀ u₁ u₂ : F ⟶ F'} {v₀ v₁ v₂ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))

/-- Pasting reflexive endpoint homotopies leaves every square component unchanged. -/
lemma endpointPastedHomotopy_refl_hom (i j : ι) :
    (endpointPastedHomotopy φ φ' h (Homotopy.refl u₀) (Homotopy.refl v₀)).hom i j =
      h.hom i j := by
  rw [endpointPastedHomotopy_hom]
  simp only [Homotopy.refl, Homotopy.ofEq, comp_zero, zero_comp,
    neg_zero, zero_add, add_zero]

/-- Reflexive endpoint pasting is equality of the specified homotopy data. -/
lemma endpointPastedHomotopy_refl :
    endpointPastedHomotopy φ φ' h (Homotopy.refl u₀) (Homotopy.refl v₀) = h := by
  apply Homotopy.ext
  intro i j
  exact endpointPastedHomotopy_refl_hom φ φ' h i j

variable (a₀₁ : Homotopy u₀ u₁) (a₁₂ : Homotopy u₁ u₂)
  (b₀₁ : Homotopy v₀ v₁) (b₁₂ : Homotopy v₁ v₂)

/-- Two successive endpoint pastings have the same components as the native
transitive endpoint homotopies. -/
lemma endpointPastedHomotopy_trans_hom (i j : ι) :
    (endpointPastedHomotopy φ φ'
      (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₁₂ b₁₂).hom i j =
      (endpointPastedHomotopy φ φ' h (a₀₁.trans a₁₂) (b₀₁.trans b₁₂)).hom i j := by
  simp only [endpointPastedHomotopy_hom, Homotopy.trans, Pi.add_apply,
    comp_add, add_comp, neg_add]
  abel

/-- Equality of the full specified homotopies under successive pasting. -/
lemma endpointPastedHomotopy_trans :
    endpointPastedHomotopy φ φ'
        (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₁₂ b₁₂ =
      endpointPastedHomotopy φ φ' h (a₀₁.trans a₁₂) (b₀₁.trans b₁₂) := by
  apply Homotopy.ext
  intro i j
  exact endpointPastedHomotopy_trans_hom φ φ' h a₀₁ a₁₂ b₀₁ b₁₂ i j

variable [DecidableRel c.Rel] [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  (hc : ∀ j, ∃ i, c.Rel i j)

/-- Reflexive endpoint pasting gives the original cofiber map. -/
lemma endpointPastedCofiberMap_refl :
    endpointPastedCofiberMap φ φ' h (Homotopy.refl u₀) (Homotopy.refl v₀) hc =
      homotopySquareMap φ φ' hc u₀ v₀ h := by
  rw [endpointPastedCofiberMap, endpointPastedHomotopy_refl]

/-- Successive endpoint pastings give the same cofiber map as the composed
endpoint homotopies, preserving both correction terms. -/
lemma endpointPastedCofiberMap_trans :
    endpointPastedCofiberMap φ φ'
        (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₁₂ b₁₂ hc =
      endpointPastedCofiberMap φ φ' h (a₀₁.trans a₁₂) (b₀₁.trans b₁₂) hc := by
  simp only [endpointPastedCofiberMap]
  rw [endpointPastedHomotopy_trans]

end HomologicalComplex.homotopyCofiber
