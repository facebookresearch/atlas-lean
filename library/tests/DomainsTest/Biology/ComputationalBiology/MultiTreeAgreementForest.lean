/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MultiTreeAgreementForest
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the agreement forests of several trees

Witnesses for the declarations of `Domains.Biology.ComputationalBiology.MultiTreeAgreementForest`:

* the chain length `r = min {max {k, 3}, t + 1}` and the bounds on the number of taxa for small
  parameters, and the bound `15 k - 24` for two trees;
* the partition into single taxa is an agreement forest of every family of unrooted trees and of
  rooted trees, with as many blocks as taxa;
* reversing a chain; the four taxa `0, 1, 2, 3` in this order are a chain in the tree `01|23` but
  not in `02|13` or `03|12`, where their parents go to and fro between the two inner vertices;
* for two trees the agreement forests of the family are those of the library's two-tree definition.
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MetaMathlibExt.Complexity.NPComplete.TBRDistance (spanVerts)
open Domains.Biology.ComputationalBiology.MultiTreeAgreementForest

namespace DomainsTest.Biology.ComputationalBiology.MultiTreeAgreementForest

example : chainLength 2 2 = 3 := by norm_num [chainLength]

example : chainLength 10 2 = 3 := by norm_num [chainLength]

example : chainLength 10 20 = 10 := by norm_num [chainLength]

example : chainLength 1 20 = 3 := by norm_num [chainLength]

/-- Two trees, target `2`: `r = 3`, and the bound for the reduced instances of the kernel theorem is
`4·2·3·2 - 4·2·3 - 3·3·2 = 6` taxa. -/
example : unrootedKernelBound 2 2 = 6 := by norm_num [unrootedKernelBound, chainLength]

/-- Two rooted trees, target `2`: `r = 3`, and the bound for the reduced instances of the rooted
kernel theorem is `(2·2·3 + 1)(2 - 1) - 3 = 10` taxa. -/
example : rootedKernelBound 2 2 = 10 := by norm_num [rootedKernelBound, chainLength]

/-- Three trees, target `4`: `r = min {4, 4} = 4`. -/
example : chainLength 4 3 = 4 := by norm_num [chainLength]

example (k : ℕ) : unrootedKernelBound k 2 = 15 * k - 24 :=
  unrootedKernelBound_two k

example (k : ℕ) : rootedKernelBound k 2 = 13 * k - 16 :=
  rootedKernelBound_two k

/-- The partition of four taxa into single taxa is an agreement forest of two copies of any
unrooted tree, with four blocks. -/
example (T : UnrootedBinaryTree (Fin 4)) :
    IsAgreementForestOf (fun _ : Fin 2 => T) (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ∧
      (⊥ : Finpartition (Finset.univ : Finset (Fin 4))).parts.card = 4 :=
  ⟨isAgreementForestOf_bot _, by simp⟩

/-- The same for rooted trees: the four taxa other than the root `0` of five labels. -/
example (T : UnrootedBinaryTree (Fin 5)) :
    IsRootedAgreementForestOf 0 (fun _ : Fin 2 => T)
        (⊥ : Finpartition (Finset.univ.erase (0 : Fin 5))) ∧
      (⊥ : Finpartition (Finset.univ.erase (0 : Fin 5))).parts.card = 4 :=
  ⟨isRootedAgreementForestOf_bot _ _, by simp⟩

/-- The subtree spanned by one taxon is its leaf. -/
example (T : UnrootedBinaryTree (Fin 4)) : spanVerts T {2} = {(T.label 2 : T.V)} :=
  spanVerts_singleton T 2

example (T : UnrootedBinaryTree (Fin 4)) (x : Fin 3 → Fin 4) (h : IsChain T x) :
    IsChain T (x ∘ Fin.rev) :=
  h.rev

/-- The tree with inner vertices `0` and `1`, leaves `2, 3` at `0` and leaves `4, 5` at `1`. -/
private abbrev quartetGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]

private theorem quartetGraph_isTree : quartetGraph.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨?_, ?_⟩
  · have hr : ∀ v : Fin 6, quartetGraph.Reachable 0 v := by
      have h1 : quartetGraph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
      intro v
      fin_cases v
      · rfl
      · exact h1
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact h1.trans (SimpleGraph.Adj.reachable (by decide))
      · exact h1.trans (SimpleGraph.Adj.reachable (by decide))
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    decide

/-- The unrooted tree on four taxa in which the taxa `x` with `σ x ∈ {0, 1}` form a cherry. -/
private abbrev quartet (σ : Equiv.Perm (Fin 4)) : UnrootedBinaryTree (Fin 4) where
  V := Fin 6
  G := quartetGraph
  isTree := quartetGraph_isTree
  label := σ.trans
    { toFun := fun x => ⟨x.natAdd 2, by revert x; decide⟩
      invFun := fun v => ⟨v.1 - 2, by have := v.1.isLt; omega⟩
      left_inv := by decide
      right_inv := by decide }
  degree_eq_three := by decide

instance (σ : Equiv.Perm (Fin 4)) : DecidableEq (quartet σ).V :=
  inferInstanceAs (DecidableEq (Fin 6))

set_option synthInstance.maxSize 256 in
/-- In the tree `01|23` the taxa `0, 1, 2, 3` are a chain. -/
example : IsChain (quartet 1) id := by
  refine ⟨Function.injective_id, ?_, ?_⟩ <;> decide

set_option synthInstance.maxSize 256 in
/-- In the tree `02|13` the parents of consecutive taxa of `0, 1, 2, 3` are adjacent, but they
alternate between the two inner vertices, so the sequence is not a chain. -/
example : (∀ i j : Fin 4, (j : ℕ) = i + 1 → ∀ p q : (quartet (Equiv.swap 1 2)).V,
      quartetGraph.Adj ((quartet (Equiv.swap 1 2)).label i).1 p →
        quartetGraph.Adj ((quartet (Equiv.swap 1 2)).label j).1 q → quartetGraph.Adj p q) ∧
    ¬ IsChain (quartet (Equiv.swap 1 2)) id := by
  refine ⟨by decide, fun h => ?_⟩
  exact absurd (h.2.2 0 1 2 (by decide) (by decide) 0 1 (by decide) (by decide) (by decide))
    (by decide)

set_option synthInstance.maxSize 256 in
/-- In the tree `03|12` the parents of consecutive taxa of `0, 1, 2, 3` are equal or adjacent, but
they return to the first inner vertex, so the sequence is not a chain. -/
example : (∀ i j : Fin 4, (j : ℕ) = i + 1 → ∀ p q : (quartet (Equiv.swap 1 3)).V,
      quartetGraph.Adj ((quartet (Equiv.swap 1 3)).label i).1 p →
        quartetGraph.Adj ((quartet (Equiv.swap 1 3)).label j).1 q →
          p = q ∨ quartetGraph.Adj p q) ∧
    ¬ IsChain (quartet (Equiv.swap 1 3)) id := by
  refine ⟨by decide, fun h => ?_⟩
  exact absurd (h.2.2 0 1 3 (by decide) (by decide) 0 1 (by decide) (by decide) (by decide))
    (by decide)

/-- For two trees the agreement forests of the family `![T₁, T₂]` are the agreement forests of the
two-tree definition of the library. -/
example {X : Type} [Fintype X] [DecidableEq X] (T₁ T₂ : UnrootedBinaryTree X)
    (F : Finpartition (Finset.univ : Finset X)) :
    IsAgreementForestOf ![T₁, T₂] F ↔
      MetaMathlibExt.Complexity.NPComplete.TBRDistance.IsAgreementForest T₁ T₂ F := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun L hL a ha b hb c hc d hd hn => h1 L hL 0 1 a ha b hb c hc d hd hn,
      fun L hL L' hL' hne => ⟨h2 0 L hL L' hL' hne, h2 1 L hL L' hL' hne⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun L hL i j => ?_, fun i L hL L' hL' hne => ?_⟩
    · intro a ha b hb c hc d hd hn
      fin_cases i <;> fin_cases j
      · exact Iff.rfl
      · exact h1 L hL a ha b hb c hc d hd hn
      · exact (h1 L hL a ha b hb c hc d hd hn).symm
      · exact Iff.rfl
    · fin_cases i
      · exact (h2 L hL L' hL' hne).1
      · exact (h2 L hL L' hL' hne).2

end DomainsTest.Biology.ComputationalBiology.MultiTreeAgreementForest
