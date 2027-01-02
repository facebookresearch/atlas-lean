/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.Yield

/-! # Tests for yields and derivation trees -/

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

-- The grammar with the productions `S → a S b` and `S → ε`, where `a` is `true` and `b` is `false`.
private def grammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal true, .nonterminal (), .terminal false]⟩, ⟨(), []⟩}

private theorem long_mem :
    (⟨(), List.ofFn ![.terminal true, .nonterminal (), .terminal false]⟩ :
      ContextFreeRule Bool Unit) ∈ grammar.rules :=
  Finset.mem_insert_self _ _

private theorem empty_mem :
    (⟨(), List.ofFn (Fin.elim0 : Fin 0 → _root_.Symbol Bool Unit)⟩ : ContextFreeRule Bool Unit) ∈
      grammar.rules :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem terminal_occurs (x : Bool) :
    ∃ r ∈ grammar.rules, .terminal x ∈ r.output :=
  ⟨_, long_mem, match x with
    | true => .head _
    | false => .tail _ (.tail _ (.head _))⟩

private def leaf (x : Bool) : (derivationAlphabet grammar).Term Empty :=
  .func (DerivationLabel.terminal x (terminal_occurs x)) Fin.elim0

private def emptyNode : (derivationAlphabet grammar).Term Empty :=
  .func (DerivationLabel.nonterminal () 0 ⟨_, empty_mem⟩) Fin.elim0

private def tree : (derivationAlphabet grammar).Term Empty :=
  .func (DerivationLabel.nonterminal () 3 ⟨_, long_mem⟩) ![leaf true, emptyNode, leaf false]

private theorem emptyNode_mem : emptyNode ∈ derivationTrees grammar :=
  .nonterminal _ empty_mem _ fun i ↦ i.elim0

private theorem tree_mem : tree ∈ derivationTrees grammar := by
  refine .nonterminal _ long_mem _ fun i ↦ ?_
  match i with
  | 0 => exact .terminal true _ _
  | 1 => exact emptyNode_mem
  | 2 => exact .terminal false _ _

-- A leaf with a nonterminal contributes the empty word, and terminals are read from left to right.
example : treeYield (derivationLetter grammar) emptyNode = [] := rfl

private theorem yield_tree : treeYield (derivationLetter grammar) tree = [true, false] := rfl

-- The yields of the two trees are in the language of the grammar.
example : [true, false] ∈ grammar.language := by
  rw [← treeYield_image_derivationTrees]
  exact ⟨tree, tree_mem, yield_tree⟩

-- A leaf alone is a derivation tree of its terminal, but not of the grammar.
example : leaf true ∉ derivationTrees grammar := fun h ↦ by
  have := (isDerivationTree_terminal_iff _ _ _).mp h
  simp at this

-- With the assignment `some`, the yield is the word of the constants.
example : treeYield some tree =
    [DerivationLabel.terminal true (terminal_occurs true),
      DerivationLabel.nonterminal () 0 ⟨_, empty_mem⟩,
      DerivationLabel.terminal false (terminal_occurs false)] := rfl

-- The language is the set of yields of a recognizable tree language.
example : ∃ (L : FirstOrder.Language.{0, 0}) (_ : Finite (Symbol L))
    (letter : L.Functions 0 → Option Bool) (K : Set (L.Term Empty)),
    BottomUpTreeAutomaton.IsRecognizable K ∧ treeYield letter '' K = grammar.language :=
  (isContextFree_iff_exists_treeYield _).mp ⟨grammar, rfl⟩

end Cslib.Automata
