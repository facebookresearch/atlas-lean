/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementCoefficients

/-!
# Transitivity of the actual ordered refinement homotopy

Three pointwise ordered monotone index maps give the original composable
reverse-index transformations. Their finite intervals split through the
original bonding map, and the signed homotopies add after this actual
transport. The native limit and lim-one maps agree along the same refinement
chain, with no new exact-product or comparison-isomorphism assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Reflexivity of the actual reverse-index refinement.**
For monotone $r:\mathbb N\to\mathbb N$, the original index refinement
$r^{\mathrm{op}}\Rightarrow r^{\mathrm{op}}$ is the identity transformation.

Source: derived here.
-/
@[simp]
theorem indexRefinement_id (r : ℕ → ℕ) (hr : Monotone r) :
    indexRefinement r r hr hr (fun _ => le_rfl) = 𝟙 hr.functor.op := by
  apply NatTrans.ext
  funext n
  exact Subsingleton.elim _ _

/-- **Transitivity of actual reverse-index refinements.**
For monotone $r\le s\le t$, the original transformations satisfy
$\iota_{t,s};\iota_{s,r}=\iota_{t,r}$ in the opposite natural index category.
The target uses the pointwise transitive inequality, not an assumed square.

Source: derived here.
-/
@[reassoc]
theorem indexRefinement_comp (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    indexRefinement s t hs ht hst ≫ indexRefinement r s hr hs hrs =
      indexRefinement r t hr ht (fun n => (hrs n).trans (hst n)) := by
  apply NatTrans.ext
  funext n
  exact Subsingleton.elim _ _

/-- **Reflexivity of the original tower refinement map.**
For an inverse tower $A$ and monotone $r$, $\beta^A_{r,r}=\mathrm{id}_{r^*A}$.
This is the actual identity bonding map at each selected stage.

Source: derived here.
-/
@[simp]
theorem towerRefinement_id (A : ℕᵒᵖ ⥤ C) (r : ℕ → ℕ) (hr : Monotone r) :
    towerRefinement A r r hr hr (fun _ => le_rfl) = 𝟙 (hr.functor.op ⋙ A) := by
  apply NatTrans.ext
  funext n
  change bonding A (r n.unop) (r n.unop) le_rfl = 𝟙 _
  exact bonding_self A (r n.unop)

/-- **Transitivity of the original tower refinement maps.**
For $A$ and monotone $r\le s\le t$,
$\beta^A_{t,s};\beta^A_{s,r}=\beta^A_{t,r}$.
All components are the original bonding maps, composed in their actual order.

Source: derived here.
-/
@[reassoc]
theorem towerRefinement_comp (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    towerRefinement A s t hs ht hst ≫ towerRefinement A r s hr hs hrs =
      towerRefinement A r t hr ht (fun n => (hrs n).trans (hst n)) := by
  apply NatTrans.ext
  funext n
  change bonding A (s n.unop) (t n.unop) (hst n.unop) ≫
    bonding A (r n.unop) (s n.unop) (hrs n.unop) =
      bonding A (r n.unop) (t n.unop) ((hrs n.unop).trans (hst n.unop))
  exact bonding_comp A (r n.unop) (s n.unop) (t n.unop) (hrs n.unop) (hst n.unop)

/-- **A reflexive finite refinement interval is zero.**
For $A$ and monotone $r$, $J^A_{r,r}=0:P_A\to P_{r^*A}$.
The original finite interval has length zero at every selected stage.

Source: derived here.
-/
@[simp]
theorem refinementIntervalMap_id (A : ℕᵒᵖ ⥤ C) (r : ℕ → ℕ) (hr : Monotone r) :
    refinementIntervalMap A r r hr hr (fun _ => le_rfl) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [refinementIntervalMap_π, Nat.sub_self, intervalSum_zero, zero_comp]

/-- **A reflexive signed actual homotopy is zero.**
For $A$ and monotone $r$, $H^A_{r,r}=0:P_A\to P_{r^*A}$.
The sign retains the zero original interval.

Source: derived here.
-/
@[simp]
theorem refinementHomotopy_id (A : ℕᵒᵖ ⥤ C) (r : ℕ → ℕ) (hr : Monotone r) :
    refinementHomotopy A r r hr hr (fun _ => le_rfl) = 0 := by
  rw [refinementHomotopy, refinementIntervalMap_id, neg_zero]

/-- **Transported finite interval retains its original first endpoint.**
For $A,r\le s\le t$ and $n\in\mathbb N$,
$(J^A_{s,t};P\beta^A_{s,r});\pi_n=S^A_{s(n),t(n)-s(n)};t^A_{r(n),s(n)}$.
Both sides land in the same original object $A_{r(n)}$.

Source: derived here.
-/
@[reassoc]
theorem refinementIntervalMap_transport_coordinate (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) (n : ℕ) :
    (refinementIntervalMap A s t hs ht hst ≫
        sequentialProductMap (towerRefinement A r s hr hs hrs)) ≫
      Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
    intervalSum A (s n) (t n - s n) ≫ bonding A (r n) (s n) (hrs n) := by
  simp only [Category.assoc, sequentialProductMap_π, refinementIntervalMap_π_assoc,
    towerRefinement_app]

/-- **Triangle identity for the actual finite refinement intervals.**
For $A$ and monotone $r\le s\le t$,
$J^A_{r,t}=J^A_{r,s}+J^A_{s,t};P\beta^A_{s,r}$.
This is the native finite interval splitting on the original products.

Source: derived here.
-/
@[reassoc]
theorem refinementIntervalMap_triangle (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    refinementIntervalMap A r t hr ht (fun n => (hrs n).trans (hst n)) =
      refinementIntervalMap A r s hr hs hrs +
        refinementIntervalMap A s t hs ht hst ≫
          sequentialProductMap (towerRefinement A r s hr hs hrs) := by
  apply Pi.hom_ext
  intro n
  calc
    refinementIntervalMap A r t hr ht (fun n => (hrs n).trans (hst n)) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n =
      intervalSum A (r n) (t n - r n) :=
        refinementIntervalMap_π A r t hr ht _ n
    _ = intervalSum A (r n) (s n - r n) +
        intervalSum A (s n) (t n - s n) ≫ bonding A (r n) (s n) (hrs n) :=
      intervalSum_between_split A (r n) (s n) (t n) (hrs n) (hst n)
    _ = (refinementIntervalMap A r s hr hs hrs +
        refinementIntervalMap A s t hs ht hst ≫
          sequentialProductMap (towerRefinement A r s hr hs hrs)) ≫
        Pi.π (fun n : ℕ => (hr.functor.op ⋙ A).obj (op n)) n := by
      rw [Preadditive.add_comp, refinementIntervalMap_π,
        refinementIntervalMap_transport_coordinate]

/-- **Triangle identity for the genuine signed Roos homotopies.**
For $A$ and monotone $r\le s\le t$,
$H^A_{t,r}=H^A_{s,r}+H^A_{t,s};P\beta^A_{s,r}$.
The direct homotopy equals the sum of the two actual transported homotopies.

Source: derived here.
-/
@[reassoc]
theorem refinementHomotopy_triangle (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) :
    refinementHomotopy A r t hr ht (fun n => (hrs n).trans (hst n)) =
      refinementHomotopy A r s hr hs hrs + refinementHomotopy A s t hs ht hst ≫
        sequentialProductMap (towerRefinement A r s hr hs hrs) := by
  change -refinementIntervalMap A r t hr ht (fun n => (hrs n).trans (hst n)) =
    -refinementIntervalMap A r s hr hs hrs + (-refinementIntervalMap A s t hs ht hst) ≫
      sequentialProductMap (towerRefinement A r s hr hs hrs)
  rw [refinementIntervalMap_triangle, neg_add, Preadditive.neg_comp]

/-- **Actual limit agreement is coherent through a refinement chain.**
For $A,r\le s\le t$, with the actual original and restricted limits,
$\operatorname{pre}_t;\lim\beta_{t,s};\lim\beta_{s,r}=\operatorname{pre}_r$.
No assumed initiality or comparison isomorphism is needed for this equality.

Source: derived here.
-/
@[reassoc]
theorem limitRestriction_refinement_transitive (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n)
    [HasLimit A] [HasLimit (hr.functor.op ⋙ A)]
    [HasLimit (hs.functor.op ⋙ A)] [HasLimit (ht.functor.op ⋙ A)] :
    limit.pre A ht.functor.op ≫ limMap (towerRefinement A s t hs ht hst) ≫
      limMap (towerRefinement A r s hr hs hrs) = limit.pre A hr.functor.op := by
  rw [← Category.assoc, limitRestriction_refinement, limitRestriction_refinement]

/-- **Actual lim-one agreement is coherent through a refinement chain.**
For $A,r\le s\le t$ and cokernels in $C$,
$\lambda_t;\operatorname{lim}^1\beta_{t,s};\operatorname{lim}^1\beta_{s,r}=\lambda_r$.
All maps are the original Roos cokernel maps from the actual finite homotopies.

Source: derived here.
-/
@[reassoc]
theorem limOneRestriction_refinement_transitive (A : ℕᵒᵖ ⥤ C) (r s t : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (ht : Monotone t)
    (hrs : ∀ n, r n ≤ s n) (hst : ∀ n, s n ≤ t n) [HasCokernels C] :
    limOneRestriction t ht A ≫ sequentialLimOneMap (towerRefinement A s t hs ht hst) ≫
      sequentialLimOneMap (towerRefinement A r s hr hs hrs) = limOneRestriction r hr A := by
  rw [← Category.assoc, limOneRestriction_refinement, limOneRestriction_refinement]

end CategoryTheory.Limits.SequentialSubsequence
