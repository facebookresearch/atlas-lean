/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingReaders
public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingCoherence

/-!
# Addition and reversal of endpoint-pasting corrections

The degree-raising matrix retains both endpoint homotopies linearly. Successive
endpoint changes add their matrices, and reversing both changes negates the
matrix. The same laws hold for the native null-homotopic maps. Thus successive
pasting has a computed differential, without requiring that either correction
be zero or that the endpoint maps be isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G F' G' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  {u₀ u₁ u₂ : F ⟶ F'} {v₀ v₁ v₂ : G ⟶ G'}
  (a₀₁ : Homotopy u₀ u₁) (a₁₂ : Homotopy u₁ u₂)
  (b₀₁ : Homotopy v₀ v₁) (b₁₂ : Homotopy v₁ v₂)

/-- The matrix of successive endpoint changes is the sum of their matrices. -/
lemma endpointPastingFamily_trans (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    endpointPastingFamily φ φ' (a₀₁.trans a₁₂) (b₀₁.trans b₁₂) i j hij =
      endpointPastingFamily φ φ' a₀₁ b₀₁ i j hij +
        endpointPastingFamily φ φ' a₁₂ b₁₂ i j hij := by
  simp only [endpointPastingFamily, Homotopy.trans_hom, neg_add,
    comp_add, add_comp]
  abel

/-- Reversing both endpoint homotopies negates the entire degree-raising matrix. -/
lemma endpointPastingFamily_symm (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    endpointPastingFamily φ φ' a₀₁.symm b₀₁.symm i j hij =
      -endpointPastingFamily φ φ' a₀₁ b₀₁ i j hij := by
  simp only [endpointPastingFamily, Homotopy.symm_hom, neg_neg,
    comp_neg, neg_comp, neg_add, neg_neg]

/-- Reflexive endpoint changes have zero degree-raising matrix. -/
lemma endpointPastingFamily_refl (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    endpointPastingFamily φ φ' (Homotopy.refl u₀) (Homotopy.refl v₀) i j hij = 0 := by
  simp only [endpointPastingFamily, Homotopy.refl_hom, neg_zero,
    comp_zero, zero_comp, add_zero]

/-- The native differential adds when endpoint homotopies are composed. -/
lemma endpointPastingNullMap_trans :
    endpointPastingNullMap φ φ' (a₀₁.trans a₁₂) (b₀₁.trans b₁₂) =
      endpointPastingNullMap φ φ' a₀₁ b₀₁ +
        endpointPastingNullMap φ φ' a₁₂ b₁₂ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [endpointPastingNullMap_f, HomologicalComplex.add_f_apply,
    endpointPastingFamily_trans, comp_add, add_comp]
  abel

/-- The native differential changes sign when both endpoint changes are reversed. -/
lemma endpointPastingNullMap_symm :
    endpointPastingNullMap φ φ' a₀₁.symm b₀₁.symm =
      -endpointPastingNullMap φ φ' a₀₁ b₀₁ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [endpointPastingNullMap_f, HomologicalComplex.neg_f_apply,
    endpointPastingFamily_symm, comp_neg, neg_comp, neg_add]

/-- Reflexive endpoint changes contribute the zero chain map. -/
lemma endpointPastingNullMap_refl :
    endpointPastingNullMap φ φ' (Homotopy.refl u₀) (Homotopy.refl v₀) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [endpointPastingNullMap_f, HomologicalComplex.zero_f_apply,
    endpointPastingFamily_refl, comp_zero, zero_comp, add_zero]

variable (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))

/-- The full cofiber homotopy for successive endpoint changes has the sum
of the two explicitly constructed homotopy components. -/
lemma endpointPastingCofiberHomotopy_trans_hom (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    (endpointPastingCofiberHomotopy φ φ' h
      (a₀₁.trans a₁₂) (b₀₁.trans b₁₂)).hom i j =
      (endpointPastingCofiberHomotopy φ φ' h a₀₁ b₀₁).hom i j +
        (endpointPastingCofiberHomotopy φ φ'
          (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₁₂ b₁₂).hom i j := by
  simp only [endpointPastingCofiberHomotopy_hom φ φ' _ _ _ i j hij,
    endpointPastingFamily_trans]

/-- Pasting then reversing the same endpoint changes recovers the original
specified square homotopy, not just its image in the homotopy category. -/
lemma endpointPastedHomotopy_cancel :
    endpointPastedHomotopy φ φ'
      (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₀₁.symm b₀₁.symm = h := by
  apply Homotopy.ext
  intro i j
  simp only [endpointPastedHomotopy_hom, Homotopy.symm_hom,
    comp_neg, neg_comp, neg_neg]
  abel

/-- Reversing an endpoint pasting negates its specified cofiber-homotopy
components, including the shifted sign. -/
lemma endpointPastingCofiberHomotopy_symm_hom (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    (endpointPastingCofiberHomotopy φ φ'
      (endpointPastedHomotopy φ φ' h a₀₁ b₀₁) a₀₁.symm b₀₁.symm).hom i j =
      -(endpointPastingCofiberHomotopy φ φ' h a₀₁ b₀₁).hom i j := by
  simp only [endpointPastingCofiberHomotopy_hom φ φ' _ _ _ i j hij,
    endpointPastingFamily_symm]

end HomologicalComplex.homotopyCofiber
