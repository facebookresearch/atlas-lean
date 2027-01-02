/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.CFLReachability

/-!
# Tests for context-free-language reachability

A two-edge chain distinguishes the directions of the queries and the order of the letters.
An empty production supplies loops for zero-edge paths in the first saturation round.
-/

open scoped Computability

namespace Cslib.StaticAnalysis.CFLReachability.Tests

private def chain : LTS (Fin 3) Bool where
  Tr i b j := (i = 0 ∧ b = true ∧ j = 1) ∨ (i = 1 ∧ b = false ∧ j = 2)

private theorem forward : IsLPath chain {[true, false]} 0 [true, false] 2 :=
  ⟨.stepL (s2 := 1) (.inl ⟨rfl, rfl, rfl⟩) (.single chain (.inr ⟨rfl, rfl, rfl⟩)), rfl⟩

example : (0, 2) ∈ allPairs chain {[true, false]} := ⟨_, forward⟩
example : 2 ∈ singleSource chain {[true, false]} 0 := ⟨_, forward⟩
example : 0 ∈ singleTarget chain {[true, false]} 2 := ⟨_, forward⟩

example : 0 ∉ singleSource chain {[true, false]} 2 := by
  rintro ⟨_, hp, rfl⟩
  obtain ⟨_, he, _⟩ := LTS.MTr.cons_iff.mp hp
  simp [chain] at he

example : ¬ Reaches chain {[false, true]} 0 2 := by
  rintro ⟨_, hp, rfl⟩
  obtain ⟨_, he, _⟩ := LTS.MTr.cons_iff.mp hp
  simp [chain] at he

example : Reaches (wordGraph ([] : List Bool)) 1 0 0 :=
  (reaches_wordGraph_iff 1 []).mpr rfl

example : ¬ Reaches (wordGraph [true, false]) {[false, true]} 0 2 := by
  intro h
  have : [true, false] = [false, true] := (reaches_wordGraph_iff _ [true, false]).mp h
  contradiction

example : Reaches (wordGraph ([] : List Unit)) ({[()]} : Language Unit)∗ 0 0 :=
  (reaches_kstar_iff _ () (fun _ _ _ _ => Subsingleton.elim ..) 0 0).mpr (.refl _ _)

-- A → ε | true, S → A false. The binary rule can use A only after the first round.
private abbrev grammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := true
  rules := {⟨false, []⟩, ⟨false, [.terminal true]⟩, ⟨true, [.nonterminal false, .terminal false]⟩}

example (x : Fin 3) : round chain grammar 1 false x x := by
  rw [round]
  exact .inr ⟨⟨false, []⟩, by simp [grammar], rfl, .refl⟩

example : (0, 2) ∈ allPairs chain grammar.language := by
  rw [mem_allPairs_iff_round]
  refine ⟨2, ?_⟩
  rw [round]
  refine .inr ⟨⟨true, [.nonterminal false, .terminal false]⟩, by simp [grammar], rfl, ?_⟩
  refine .stepL (s2 := 1) ?_ (.single _ (.inr ⟨rfl, rfl, rfl⟩))
  change round chain grammar 1 false 0 1
  rw [round]
  exact .inr ⟨⟨false, [.terminal true]⟩, by simp [grammar], rfl, .single _ (.inl ⟨rfl, rfl, rfl⟩)⟩

example : (realizable Bool).IsContextFree := (realizable_isContextFree_iff _).mpr inferInstance

example : ¬ (realizable ℕ).IsContextFree := by
  rw [realizable_isContextFree_iff]
  exact Infinite.not_finite

-- A pending call, a neutral edge, and a matched call inside the pending one.
example : [.inr (.inl true), .inl (), .inr (.inl false), .inr (.inr false)] ∈ realizable Bool :=
  Supergraph.Valid.pending true (.matched .nil) (.pair false .nil .nil)

example : [.inr (.inr true)] ∉ realizable Bool := by
  change ¬ Supergraph.Valid [.inr true]
  generalize hw : [Sum.inr (α := Bool) true] = w
  intro h
  cases h with
  | matched h => cases h <;> simp at hw
  | @pending i u v _ _ => cases u <;> simp at hw

variable {P : Type*} (S : Supergraph P) (p : P) (i : S.Call p)

example : transferWord (Quiver.Path.nil.cons (Supergraph.Edge.bypass (G := S) p i)) =
    [.inl ()] := by
  simp [transferWord, transferLetter, Supergraph.Edge.label]

-- Entering the callee without returning is valid, even across procedure boundaries.
example : Reaches (transferGraph S) (realizable S.CallIndex)
    ⟨p, .call i⟩ ⟨S.callee p i, .start⟩ := by
  apply (reaches_iff_ivp_nonempty ..).mpr
  let q : Quiver.Path (⟨p, .call i⟩ : S.Node) ⟨S.callee p i, .start⟩ :=
    .cons .nil (Supergraph.Edge.enter p i)
  refine ⟨q, (isLPath_iff_mem_ivp q).mp ?_⟩
  simp only [q, transferWord, Quiver.Path.weight_cons, Quiver.Path.weight_nil, one_mul,
    FreeMonoid.toList_of]
  refine ⟨.single _ ⟨_, rfl⟩, ?_⟩
  simp [transferLetter, Supergraph.Edge.label, realizable]
  exact Supergraph.Valid.pending (⟨p, i⟩ : S.CallIndex) (.matched .nil) .nil

end Cslib.StaticAnalysis.CFLReachability.Tests
