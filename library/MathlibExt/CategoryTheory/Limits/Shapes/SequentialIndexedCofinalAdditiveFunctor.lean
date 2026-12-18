/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalCoefficient
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementAdditiveFunctor

/-!
# Additive functors carry the original indexed finite comparison

The native product-comparison maps carry the original degree-zero and
finite-defect transfers and their choice homotopies. No preservation of
countable products, cokernels or exactness is assumed of the additive functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (F : C ⥤ D) [F.Additive]

private theorem comparison_comp {X Y Z : C} {X' Y' Z' : D}
    (a : F.obj X ⟶ X') (b : F.obj Y ⟶ Y') (c : F.obj Z ⟶ Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
    (hf : F.map f ≫ b = a ≫ f') (hg : F.map g ≫ c = b ≫ g') :
    F.map (f ≫ g) ≫ c = a ≫ f' ≫ g' := by
  rw [F.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

omit [F.Additive] in
/-- **Native product comparison commutes with the actual coefficient map.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor.
For $C,D$ with the original countable products, a functor $F$ and actual
$f:A\to B$, $F(P(f));\pi_F^B=\pi_F^A;P(fF)$.
Here $fF$ is the native right-whiskering and $\pi_F$ the native product comparison.

Source: derived here.
-/
theorem piComparison_sequenceMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    F.map (sequentialProductMap f) ≫ piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        sequentialProductMap (Functor.whiskerRight f F) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, piComparison_comp_π_assoc,
    sequentialProductMap_π,
    sequentialProductMap_π_assoc, ← F.map_comp, Functor.whiskerRight_app]

omit [F.Additive] in
/-- **The original bonding transformation maps to the original mapped transformation.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor.
For a functor $F:C\to D$, inverse sequence $B$ and monotone $r\le s$,
$\beta^B F=\beta^{BF}$ as actual natural transformations.

Source: derived here.
-/
theorem map_towerRefinement (B : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    Functor.whiskerRight (towerRefinement B r s hr hs h) F =
      towerRefinement (B ⋙ F) r s hr hs h := rfl

/-- **Native product comparison carries the original degree-zero back-map.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$, inverse sequence $B$, monotone $s,t$ and
$n\le s(t(n))$, $F(R_{\mathrm{back}}^B);\pi_F^B
=\pi_F^{s^*B};R_{\mathrm{back}}^{BF}$.

Source: derived here.
-/
theorem piComparison_cofinalProductBack (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    F.map (cofinalProductBack s t hs ht h B) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)) ≫
        cofinalProductBack s t hs ht h (B ⋙ F) := by
  let β := towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h
  simpa only [cofinalProductBack, map_towerRefinement, Category.assoc] using
    comparison_comp F
      (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => ((hs.comp ht).functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => B.obj (op n)))
      (productRestriction ht.functor.op (hs.functor.op ⋙ B)) (sequentialProductMap β)
      (productRestriction ht.functor.op ((hs.functor.op ⋙ B) ⋙ F))
      (sequentialProductMap (Functor.whiskerRight β F))
      (piComparison_productRestriction F ht.functor.op (hs.functor.op ⋙ B))
      (piComparison_sequenceMap F β)

/-- **Native product comparison carries the original finite-defect back-map.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$ and $B,s,t,h$ above,
$F(Q_{\mathrm{back}}^B);\pi_F^B=\pi_F^{s^*B};Q_{\mathrm{back}}^{BF}$.

Source: derived here.
-/
theorem piComparison_cofinalDefectBack (s t : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (h : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    F.map (cofinalDefectBack s t hs ht h B) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)) ≫
        cofinalDefectBack s t hs ht h (B ⋙ F) := by
  let β := towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) h
  simpa only [cofinalDefectBack, map_towerRefinement, Category.assoc] using
    comparison_comp F
      (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => ((hs.comp ht).functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => B.obj (op n)))
      (defectRestriction t ht (hs.functor.op ⋙ B)) (sequentialProductMap β)
      (defectRestriction t ht ((hs.functor.op ⋙ B) ⋙ F))
      (sequentialProductMap (Functor.whiskerRight β F))
      (piComparison_defectRestriction F t ht (hs.functor.op ⋙ B))
      (piComparison_sequenceMap F β)

/-- **Native product comparison carries the actual ordered back homotopy.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$ and ordered upper schedules $t\le u$,
$F(H_{\mathrm{back}}^B);\pi_F^B=\pi_F^{s^*B};H_{\mathrm{back}}^{BF}$.

Source: derived here.
-/
theorem piComparison_cofinalBackOrderedHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (h : ∀ n, t n ≤ u n) (htB : ∀ n, n ≤ s (t n)) (B : ℕᵒᵖ ⥤ C) :
    F.map (cofinalBackOrderedHomotopy s t u hs ht hu h htB B) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)) ≫
        cofinalBackOrderedHomotopy s t u hs ht hu h htB (B ⋙ F) := by
  let β := towerRefinement B id (s ∘ t) monotone_id (hs.comp ht) htB
  simpa only [cofinalBackOrderedHomotopy, map_towerRefinement, Category.assoc] using
    comparison_comp F
      (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => ((hs.comp ht).functor.op ⋙ B).obj (op n)))
      (piComparison F (fun n : ℕ => B.obj (op n)))
      (refinementHomotopy (hs.functor.op ⋙ B) t u ht hu h) (sequentialProductMap β)
      (refinementHomotopy ((hs.functor.op ⋙ B) ⋙ F) t u ht hu h)
      (sequentialProductMap (Functor.whiskerRight β F))
      (piComparison_refinementHomotopy F (hs.functor.op ⋙ B) t u ht hu h)
      (piComparison_sequenceMap F β)

/-- **Native product comparison carries the actual arbitrary-choice homotopy.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$ and original upper schedules $t,u$,
$F(K_{t,u}^B);\pi_F^B=\pi_F^{s^*B};K_{t,u}^{BF}$.

Source: derived here.
-/
theorem piComparison_cofinalBackChoiceHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n)) (B : ℕᵒᵖ ⥤ C) :
    F.map (cofinalBackChoiceHomotopy s t u hs ht hu htB huB B) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)) ≫
        cofinalBackChoiceHomotopy s t u hs ht hu htB huB (B ⋙ F) := by
  simp only [cofinalBackChoiceHomotopy, F.map_sub, Preadditive.sub_comp,
    piComparison_cofinalBackOrderedHomotopy, Preadditive.comp_sub]

/-- **Native product comparison carries the original indexed degree-zero map.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$ and actual $f:r^*A\to s^*B$ with target upper schedule $t$,
$F(R_f);\pi_F^B=\pi_F^A;R_{fF}$.

Source: derived here.
-/
theorem piComparison_indexedCofinalProductMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    F.map (indexedCofinalProductMap r s t hr hs ht h f) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        indexedCofinalProductMap r s t hr hs ht h (Functor.whiskerRight f F) := by
  have hp := comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (productRestriction hr.functor.op A) (sequentialProductMap f)
    (productRestriction hr.functor.op (A ⋙ F))
    (sequentialProductMap (Functor.whiskerRight f F))
    (piComparison_productRestriction F hr.functor.op A) (piComparison_sequenceMap F f)
  simpa only [indexedCofinalProductMap, Category.assoc] using comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (piComparison F (fun n : ℕ => B.obj (op n)))
    (productRestriction hr.functor.op A ≫ sequentialProductMap f)
    (cofinalProductBack s t hs ht h B)
    (productRestriction hr.functor.op (A ⋙ F) ≫
      sequentialProductMap (Functor.whiskerRight f F))
    (cofinalProductBack s t hs ht h (B ⋙ F)) hp
    (piComparison_cofinalProductBack F s t hs ht h B)

/-- **Native product comparison carries the original indexed finite-defect map.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$ and $A,B,r,s,t,h,f$ above,
$F(Q_f);\pi_F^B=\pi_F^A;Q_{fF}$.

Source: derived here.
-/
theorem piComparison_indexedCofinalDefectMap (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (h : ∀ n, n ≤ s (t n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    F.map (indexedCofinalDefectMap r s t hr hs ht h f) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        indexedCofinalDefectMap r s t hr hs ht h (Functor.whiskerRight f F) := by
  have hp := comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (defectRestriction r hr A) (sequentialProductMap f)
    (defectRestriction r hr (A ⋙ F)) (sequentialProductMap (Functor.whiskerRight f F))
    (piComparison_defectRestriction F r hr A) (piComparison_sequenceMap F f)
  simpa only [indexedCofinalDefectMap, Category.assoc] using comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (piComparison F (fun n : ℕ => B.obj (op n)))
    (defectRestriction r hr A ≫ sequentialProductMap f) (cofinalDefectBack s t hs ht h B)
    (defectRestriction r hr (A ⋙ F) ≫ sequentialProductMap (Functor.whiskerRight f F))
    (cofinalDefectBack s t hs ht h (B ⋙ F)) hp
    (piComparison_cofinalDefectBack F s t hs ht h B)

/-- **Native product comparison carries the actual indexed choice homotopy.**

Here $C,D$ are preadditive categories with countable products, $A,B$ are inverse sequences in
$C$, and $F:C\to D$ is a functor. The functor $F$ is additive.
For additive $F:C\to D$, actual $f:r^*A\to s^*B$ and upper choices $t,u$,
$F(K_f);\pi_F^B=\pi_F^A;K_{fF}$. The original finite homotopy and product maps
are retained without product-preservation or exactness assumptions on $F$.

Source: derived here.
-/
theorem piComparison_indexedCofinalChoiceHomotopy (r s t u : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (htB : ∀ n, n ≤ s (t n)) (huB : ∀ n, n ≤ s (u n)) {A B : ℕᵒᵖ ⥤ C}
    (f : hr.functor.op ⋙ A ⟶ hs.functor.op ⋙ B) :
    F.map (indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB f) ≫
        piComparison F (fun n : ℕ => B.obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        indexedCofinalChoiceHomotopy r s t u hr hs ht hu htB huB
          (Functor.whiskerRight f F) := by
  have hp := comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (defectRestriction r hr A) (sequentialProductMap f)
    (defectRestriction r hr (A ⋙ F)) (sequentialProductMap (Functor.whiskerRight f F))
    (piComparison_defectRestriction F r hr A) (piComparison_sequenceMap F f)
  simpa only [indexedCofinalChoiceHomotopy, Category.assoc] using comparison_comp F
    (piComparison F (fun n : ℕ => A.obj (op n)))
    (piComparison F (fun n : ℕ => (hs.functor.op ⋙ B).obj (op n)))
    (piComparison F (fun n : ℕ => B.obj (op n)))
    (defectRestriction r hr A ≫ sequentialProductMap f)
    (cofinalBackChoiceHomotopy s t u hs ht hu htB huB B)
    (defectRestriction r hr (A ⋙ F) ≫ sequentialProductMap (Functor.whiskerRight f F))
    (cofinalBackChoiceHomotopy s t u hs ht hu htB huB (B ⋙ F)) hp
    (piComparison_cofinalBackChoiceHomotopy F s t u hs ht hu htB huB B)

end CategoryTheory.Limits.SequentialSubsequence
