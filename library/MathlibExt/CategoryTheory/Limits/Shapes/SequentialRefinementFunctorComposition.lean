/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementFunctorTransformations

/-!
# Actual finite refinement transport through composed additive functors

The native product comparisons compose on the actual chosen product objects.
Combining that equation with the finite homotopy comparisons retains the
original functor-composition order, without product preservation or expected
comparison isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD uE vE

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    {E : Type uE} [Category.{vE} E] [Preadditive E] [HasCountableProducts E]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

omit [Preadditive C] [Preadditive D] [Preadditive E] [F.Additive] [G.Additive] in
/-- **Native product comparisons retain functor composition.**
For arbitrary $F:C\to D$, $G:D\to E$ and inverse tower $A$,
$G(\beta_F^A);\beta_G^{AF}=\beta_{FG}^A$.
The three category/morphism universe pairs are independent, and no product
preservation or additivity is required for this native comparison identity.

Source: derived here.
-/
@[reassoc]
theorem piComparison_functorComp (A : ℕᵒᵖ ⥤ C) :
    G.map (piComparison F (fun n : ℕ => A.obj (op n))) ≫
      piComparison G (fun n : ℕ => F.obj (A.obj (op n))) =
    piComparison (F ⋙ G) (fun n : ℕ => A.obj (op n)) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, ← G.map_comp, Functor.comp_map]

/-- **Actual refinement homotopies retain composed additive-functor transport.**
For additive $F:C\to D$, $G:D\to E$, tower $A$ and monotone $r\le s$,
$G(F(H^A_{s,r}));G(\beta_F^{r^*A});\beta_G^{r^*AF}
=\beta_{FG}^A;H^{AFG}_{s,r}$.
All maps are the original finite homotopy and native chosen-product comparisons.

Source: derived here.
-/
@[reassoc]
theorem piComparison_refinementHomotopy_functorComp (A : ℕᵒᵖ ⥤ C)
    (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    G.map (F.map (refinementHomotopy A r s hr hs h)) ≫
      G.map (piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n))) ≫
      piComparison G (fun n : ℕ => F.obj ((hr.functor.op ⋙ A).obj (op n))) =
    piComparison (F ⋙ G) (fun n : ℕ => A.obj (op n)) ≫
      refinementHomotopy (A ⋙ F ⋙ G) r s hr hs h := by
  rw [← Category.assoc, ← G.map_comp, piComparison_refinementHomotopy F A r s hr hs h,
    G.map_comp, Category.assoc, piComparison_refinementHomotopy G (A ⋙ F) r s hr hs h,
    ← Category.assoc, piComparison_functorComp F G A]

end CategoryTheory.Limits.SequentialSubsequence
