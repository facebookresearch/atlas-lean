/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Tree.SubtreeCollapse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for `MathlibExt.Combinatorics.Tree.SubtreeCollapse`

The test tree has root `r` with children `a` and `b`, and `a` has children `a₁` and `a₂`. It is
a partial order with least element `r` whose ancestor sets are chains (`node_isChain_Iic`), so
the tree hypotheses of the module are satisfiable. `collapse` is evaluated from its definition:
it moves a descendant of `x` to `x` and keeps `x`, an unrelated node and an ancestor of `x`, so
it neither collapses ancestors nor sends every node to `x`. The optimal-collapse theorem and the
subtree-sum recursion are applied on this tree.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.SubtreeCollapse

open Finset MathlibExt.Combinatorics.SubtreeCollapse

/-- The nodes of the test tree. -/
inductive Node
  | r
  | a
  | b
  | a₁
  | a₂
  deriving DecidableEq

namespace Node

/-- The ancestor-or-self relation of the test tree. -/
def anc : Node → Node → Bool
  | r, _ => true
  | a, a => true
  | a, a₁ => true
  | a, a₂ => true
  | b, b => true
  | a₁, a₁ => true
  | a₂, a₂ => true
  | _, _ => false

/-- The five taxa of the test tree form a finite type. -/
instance : Fintype Node := ⟨{r, a, b, a₁, a₂}, fun x => by cases x <;> decide⟩

/-- Every taxon is its own ancestor. -/
theorem anc_refl : ∀ x : Node, anc x x = true := by decide

/-- The ancestor relation of the test tree is transitive. -/
theorem anc_trans : ∀ x y z : Node, anc x y = true → anc y z = true → anc x z = true := by
  decide

/-- The ancestor relation of the test tree is antisymmetric. -/
theorem anc_antisymm : ∀ x y : Node, anc x y = true → anc y x = true → x = y := by decide

/-- The ancestor-or-self order of the test tree. -/
instance : PartialOrder Node where
  le x y := anc x y = true
  le_refl := anc_refl
  le_trans := anc_trans
  le_antisymm := anc_antisymm

/-- The order of the test tree is decidable. -/
instance : DecidableLE Node := fun x y => inferInstanceAs (Decidable (anc x y = true))

/-- The root `r` is the least element. -/
instance : OrderBot Node where
  bot := r
  bot_le _ := rfl

/-- The strict order of the test tree is decidable. -/
instance : DecidableLT Node := fun x y => inferInstanceAs (Decidable (x ≤ y ∧ ¬y ≤ x))

/-- The parent-child relation of the test tree is decidable. -/
instance : DecidableRel (CovBy : Node → Node → Prop) := fun x y =>
  inferInstanceAs (Decidable (x < y ∧ ∀ c, x < c → ¬c < y))

end Node

open Node

/-- In the test tree the ancestors of every node form a chain. -/
theorem node_isChain_Iic (x : Node) : IsChain (· ≤ ·) (Set.Iic x) := by
  have key : ∀ x y z : Node, y ≤ x → z ≤ x → y ≤ z ∨ z ≤ y := by decide
  intro y hy z hz _
  exact key x y z hy hz

/-- A node of the subtree of `a` moves to `a`. -/
example : collapse a a₁ = a := by decide

/-- The subtree root itself stays. -/
example : collapse a a = a := by decide

/-- A node outside the subtree of `a` stays. -/
example : collapse a b = b := by decide

/-- An ancestor of `a` is not part of its subtree and stays. -/
example : collapse a r = r := by decide

/-- Collapsing onto the root moves every node to the root. -/
example : collapse r a₂ = r := by decide

/-- Collapsing does not send a node outside the subtree to the subtree root. -/
example : collapse a b ≠ a := by decide

/-- Collapsing does not send an ancestor to the subtree root. -/
example : collapse a r ≠ a := by decide

/-- Collapsing onto `b` keeps `a₁`, which lies outside the subtree of `b`, while collapsing onto
`a` moves it. -/
example : collapse b a₁ = a₁ ∧ collapse a a₁ ≠ a₁ := by decide

/-- The subtree-sum recursion at `a` with the weight `1` on every node: the subtree of `a` has
three nodes, `a` itself plus one node in each of the subtrees of its children `a₁` and `a₂`. -/
example : ∑ _z ∈ univ.filter (fun z => a ≤ z), (1 : ℕ) =
    1 + ∑ y ∈ univ.filter (fun y => a ⋖ y), ∑ _z ∈ univ.filter (fun z => y ≤ z), (1 : ℕ) :=
  sum_filter_le_eq_add_sum_covBy node_isChain_Iic _ a

/-- The children of `a` are `a₁` and `a₂`, and the subtree of `a` has three nodes. -/
example : univ.filter (fun y => a ⋖ y) = {a₁, a₂} ∧ #(univ.filter fun z => a ≤ z) = 3 := by
  decide

/-- The optimal-collapse theorem applies to the antichain family `(a₁, a₂, b)` of the test tree
with threshold `2`, so its hypotheses are satisfiable; here the collapse onto the returned node
takes that node at least twice. -/
example : ∃ x : Node, (2 : ℝ) ≤ #{i | collapse x ((![a₁, a₂, b] : Fin 3 → Node) i) = x} := by
  have hA : ∀ i j : Fin 3, ¬ (![a₁, a₂, b] : Fin 3 → Node) i < ![a₁, a₂, b] j := by decide
  obtain ⟨x, -, -, h, -⟩ := exists_collapse_le_of_le node_isChain_Iic hA (t := 2)
    (by norm_num) (by rw [Fintype.card_fin]; exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
    (fun _ => (0 : ℕ)) (fun _ _ _ => le_rfl)
  exact ⟨x, h⟩

/-- The collapse onto `a` of `(a₁, a₂, b)` is `(a, a, b)`, in which `a` occurs twice. -/
example : (fun i => collapse a ((![a₁, a₂, b] : Fin 3 → Node) i)) = ![a, a, b] := by
  funext i
  fin_cases i <;> decide

end MathlibExtTest.Combinatorics.SubtreeCollapse
