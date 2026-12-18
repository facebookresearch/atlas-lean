/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRefinementTransitivity

/-!
# Coefficient coherence of actual transitive refinement homotopies

Arbitrary original tower coefficients commute with the direct and transported
two-stage signed homotopies. The original order of two coefficient morphisms
is retained through the same native product maps, without commutativity or
invertibility assumptions on those coefficients.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original coefficient naturality is coherent through two refinements.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s\le t$,
$t^*\alpha;\beta^B_{t,s};\beta^B_{s,r}
=\beta^A_{t,s};\beta^A_{s,r};r^*\alpha$.
All factors are the actual original tower maps in their given order.

Source: derived here.
-/
theorem towerRefinement_transitive_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    Functor.whiskerLeft ht.functor.op α ≫
      (towerRefinement B s t hs ht hst ≫ towerRefinement B r s hr hs hrs) =
    (towerRefinement A s t hs ht hst ≫ towerRefinement A r s hr hs hrs) ≫
      Functor.whiskerLeft hr.functor.op α := by
  rw [towerRefinement_comp, towerRefinement_comp]
  exact towerRefinement_naturality α r t hr ht (fun n => (hrs n).trans (hst n))

/-- **Direct homotopy naturality retains the actual two-stage decomposition.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s\le t$,
$P\alpha;H^B_{t,r}=(H^A_{s,r}+H^A_{t,s};P\beta^A_{s,r});P(r^*\alpha)$.
The two transported terms are the actual original finite signed homotopies.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_triangle_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    sequentialProductMap α ≫
      refinementHomotopy B r t hr ht (fun n => (hrs n).trans (hst n)) =
    (refinementHomotopy A r s hr hs hrs + refinementHomotopy A s t hs ht hst ≫
      sequentialProductMap (towerRefinement A r s hr hs hrs)) ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op α) := by
  rw [refinementHomotopy_naturality,
    refinementHomotopy_triangle A r s t hr hs ht hrs hst]

/-- **The transported two-stage homotopy has the original coefficient square.**
For $\alpha:A\Rightarrow B$ and monotone $r\le s\le t$,
$P\alpha;(H^B_{s,r}+H^B_{t,s};P\beta^B_{s,r})
=(H^A_{s,r}+H^A_{t,s};P\beta^A_{s,r});P(r^*\alpha)$.
The finite triangle identity and arbitrary coefficient naturality earn this equality.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_two_stage_coefficient {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B)
    (r s t : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    sequentialProductMap α ≫ (refinementHomotopy B r s hr hs hrs +
      refinementHomotopy B s t hs ht hst ≫
        sequentialProductMap (towerRefinement B r s hr hs hrs)) =
    (refinementHomotopy A r s hr hs hrs + refinementHomotopy A s t hs ht hst ≫
      sequentialProductMap (towerRefinement A r s hr hs hrs)) ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op α) := by
  rw [← refinementHomotopy_triangle B r s t hr hs ht hrs hst]
  exact refinementHomotopy_triangle_naturality α r s t hr hs ht hrs hst

/-- **Actual refinement homotopy retains the order of composed coefficients.**
For original tower morphisms $\alpha:A\Rightarrow B$, $\gamma:B\Rightarrow E$
and monotone $r\le s$,
$P\alpha;P\gamma;H^E_{s,r}=H^A_{s,r};P(r^*\alpha);P(r^*\gamma)$.
No assumption that the coefficients commute, are monic or are invertible is used.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_composed_coefficients {A B E : ℕᵒᵖ ⥤ C}
    (α : A ⟶ B) (γ : B ⟶ E) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    sequentialProductMap α ≫ sequentialProductMap γ ≫ refinementHomotopy E r s hr hs h =
      refinementHomotopy A r s hr hs h ≫
        sequentialProductMap (Functor.whiskerLeft hr.functor.op α) ≫
          sequentialProductMap (Functor.whiskerLeft hr.functor.op γ) := by
  rw [refinementHomotopy_naturality γ r s hr hs h, ← Category.assoc,
    refinementHomotopy_naturality α r s hr hs h, Category.assoc]

end CategoryTheory.Limits.SequentialSubsequence
