/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementCoefficientCoherence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceAdditiveComparison

/-!
# Actual finite refinement homotopies under additive functors

The native product comparison transports the original finite refinement
interval and signed Roos homotopy through any additive functor. Neither
countable-product preservation nor invertibility of that native comparison
is assumed. The actual chosen-limit comparison is natural on the original
refinement morphism with only the displayed limit existence hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (F : C ⥤ D) [F.Additive]

/-- **Native product comparison transports the actual finite refinement interval.**
For an inverse tower $A$ and monotone $r\le s$, let $J_{r,s}$ be the
original finite interval map and $\beta_F$ the native product comparison.
Then $F(J^A_{r,s});\beta_F^{r^*A}=\beta_F^A;J^{AF}_{r,s}$.
The category and morphism universes of $C,D$ are independent.

Source: derived here.
-/
@[reassoc]
theorem piComparison_refinementIntervalMap (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    F.map (refinementIntervalMap A r s hr hs h) ≫
        piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        refinementIntervalMap (A ⋙ F) r s hr hs h := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, refinementIntervalMap_π,
    ← F.map_comp]
  exact (piComparison_intervalSum F A (r n) (s n - r n)).symm

/-- **Native product comparison transports the signed actual Roos homotopy.**
For $A,r\le s$ as above, $H_{s,r}=-J_{r,s}$ satisfies
$F(H^A_{s,r});\beta_F^{r^*A}=\beta_F^A;H^{AF}_{s,r}$.
Only additivity of $F$ transports the finite sum and sign.

Source: derived here.
-/
@[reassoc]
theorem piComparison_refinementHomotopy (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    F.map (refinementHomotopy A r s hr hs h) ≫
        piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        refinementHomotopy (A ⋙ F) r s hr hs h := by
  change F.map (-refinementIntervalMap A r s hr hs h) ≫
      piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) =
    piComparison F (fun n : ℕ => A.obj (op n)) ≫
      (-refinementIntervalMap (A ⋙ F) r s hr hs h)
  rw [F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact congrArg Neg.neg (piComparison_refinementIntervalMap F A r s hr hs h)

/-- **Additive transport retains the direct and two-stage homotopy triangle.**
For monotone $r\le s\le t$ in the original tower $A$,
$F(H^A_{t,r});\beta_F^{r^*A}
=\beta_F^A;(H^{AF}_{s,r}+H^{AF}_{t,s};P\beta^{AF}_{s,r})$.
The target is the proved actual finite triangle, with its original bonding transport.

Source: derived here.
-/
@[reassoc]
theorem piComparison_refinementTriangle (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    F.map (refinementHomotopy A r t hr ht (fun n => (hrs n).trans (hst n))) ≫
        piComparison F (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) =
      piComparison F (fun n : ℕ => A.obj (op n)) ≫
        (refinementHomotopy (A ⋙ F) r s hr hs hrs +
          refinementHomotopy (A ⋙ F) s t hs ht hst ≫
            sequentialProductMap (towerRefinement (A ⋙ F) r s hr hs hrs)) := by
  rw [piComparison_refinementHomotopy,
    refinementHomotopy_triangle (A ⋙ F) r s t hr hs ht hrs hst]

omit [F.Additive] in
/-- **Actual chosen-limit comparison is natural on the original refinement map.**
For $A,r\le s$, let $\beta:s^*A\to r^*A$ be the original tower refinement.
Assume the four displayed original limits exist in $C,D$.
Then $F(\lim\beta);\operatorname{post}_F^{r^*A}
=\operatorname{post}_F^{s^*A};\lim(\beta F)$.
No global limit-preservation or exact-products premise is introduced.

Source: derived here.
-/
@[reassoc]
theorem limitPost_towerRefinement (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n)
    [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ A)]
    [HasLimit ((hr.functor.op ⋙ A) ⋙ F)] [HasLimit ((hs.functor.op ⋙ A) ⋙ F)] :
    F.map (limMap (towerRefinement A r s hr hs h)) ≫ limit.post (hr.functor.op ⋙ A) F =
      limit.post (hs.functor.op ⋙ A) F ≫
        limMap (Functor.whiskerRight (towerRefinement A r s hr hs h) F) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limit.post_π, limMap_π, limit.post_π_assoc,
    ← F.map_comp, Functor.whiskerRight_app]

omit [F.Additive] in
/-- **Functor transport retains the original two-stage limit refinement.**
For $A,r\le s\le t$, assume the limits displayed by the three original
refinement maps and their $F$ images exist. Then
$F(\lim\beta_{t,s};\lim\beta_{s,r});\operatorname{post}_F^{r^*A}
=\operatorname{post}_F^{t^*A};\lim(\beta_{t,s}F);\lim(\beta_{s,r}F)$.
The original order of the actual refinement maps is retained.

Source: derived here.
-/
@[reassoc]
theorem limitPost_refinement_transitive (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n)
    [HasLimit (hr.functor.op ⋙ A)] [HasLimit (hs.functor.op ⋙ A)]
    [HasLimit (ht.functor.op ⋙ A)] [HasLimit ((hr.functor.op ⋙ A) ⋙ F)]
    [HasLimit ((hs.functor.op ⋙ A) ⋙ F)] [HasLimit ((ht.functor.op ⋙ A) ⋙ F)] :
    F.map (limMap (towerRefinement A s t hs ht hst) ≫
      limMap (towerRefinement A r s hr hs hrs)) ≫ limit.post (hr.functor.op ⋙ A) F =
    limit.post (ht.functor.op ⋙ A) F ≫
      limMap (Functor.whiskerRight (towerRefinement A s t hs ht hst) F) ≫
        limMap (Functor.whiskerRight (towerRefinement A r s hr hs hrs) F) := by
  rw [F.map_comp, Category.assoc, limitPost_towerRefinement,
    ← Category.assoc, limitPost_towerRefinement, Category.assoc]

end CategoryTheory.Limits.SequentialSubsequence
