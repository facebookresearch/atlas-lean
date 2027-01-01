/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.AutomaticTreeTestTrees

/-! # Tests for the test trees of automatic tree isomorphism

The examples compute values of the function `C`, check that the one-node tree and every tree
`T[y, z]` are trees and that `T[1, 1]` has height `1`, unfold the test trees of level `3`, and
check that the index sets of the trees that `J²_ω` and `J^{i+1}_1` add to `H²` and `H^{i+1}` are
empty.
-/

namespace CSLibExtTest.Computability.Automata.AutomaticTreeTestTrees

open Cslib.Automata.AutomaticTreeIsomorphism

-- `C(1, 1) = 8`, `C(1, 2) = 14` and `C(2, 1) = 16`.
example : pairCode 1 1 = 8 ∧ pairCode 1 2 = 14 ∧ pairCode 2 1 = 16 := by
  simp only [pairCode_def]
  norm_num

-- Two children of the root of a tree `T[y, z]` are comparable only when they are equal.
private theorem eq_of_le_leaf {k : ℕ} {s u : Σ _ : Fin k, PUnit} (h : s ≤ u) : s = u := by
  obtain ⟨i, ⟨⟩⟩ := s
  obtain ⟨j, ⟨⟩⟩ := u
  obtain ⟨hij, -⟩ := Sigma.le_def.1 h
  simp only at hij
  subst hij
  rfl

-- The one-node tree is a tree.
example : IsTree oneNode := by
  rw [isTree_iff]
  exact ⟨⟨PUnit.unit, fun _ ↦ le_rfl⟩, fun _ ↦ ⟨Set.toFinite _,
    Set.subsingleton_of_subsingleton.isChain⟩⟩

-- Every `T[y, z]` is a tree: its root lies below every node and two distinct children of the
-- root are incomparable.
example (y z : ℕ) : IsTree (leafTree y z) := by
  have : Finite (leafTree y z) :=
    inferInstanceAs (Finite (Option (Σ _ : Fin (pairCode y z), PUnit)))
  rw [isTree_iff]
  refine ⟨⟨⊥, isBot_bot⟩, fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  intro a ha b hb hab
  induction a using WithBot.recBotCoe with
  | bot => exact Or.inl bot_le
  | coe s =>
    induction b using WithBot.recBotCoe with
    | bot => exact Or.inr bot_le
    | coe t =>
      exfalso
      induction x using WithBot.recBotCoe with
      | bot => exact WithBot.not_coe_le_bot s ha
      | coe u =>
        have hs := eq_of_le_leaf (WithBot.coe_le_coe.1 ha)
        have ht := eq_of_le_leaf (WithBot.coe_le_coe.1 hb)
        exact hab (by rw [hs, ht])

-- `T[1, 1]` has height `1`: every leaf has the root as its only node below it.
example : height (leafTree 1 1) = 1 := by
  rw [height_eq]
  have hlt : ∀ (s : Σ _ : Fin (pairCode 1 1), PUnit) (a : leafTree 1 1),
      a < (s : WithBot (Σ _ : Fin (pairCode 1 1), PUnit)) → a = ⊥ := by
    intro s a ha
    induction a using WithBot.recBotCoe with
    | bot => rfl
    | coe t =>
      have hts := WithBot.coe_lt_coe.1 ha
      exact absurd (eq_of_le_leaf hts.le) hts.ne
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    calc (Set.Iio x).encard ≤ ({⊥} : Set (leafTree 1 1)).encard := by
          refine Set.encard_le_encard fun a ha ↦ ?_
          induction x using WithBot.recBotCoe with
          | bot => exact absurd (Set.mem_Iio.1 ha) not_lt_bot
          | coe s => exact hlt s a ha
      _ = 1 := Set.encard_singleton _
  · have h0 : 0 < pairCode 1 1 := by
      rw [pairCode_def]
      norm_num
    let s : Σ _ : Fin (pairCode 1 1), PUnit := ⟨⟨0, h0⟩, PUnit.unit⟩
    refine le_iSup_of_le (s : WithBot (Σ _ : Fin (pairCode 1 1), PUnit)) ?_
    have hI : Set.Iio (s : leafTree 1 1) = {⊥} := by
      ext a
      exact ⟨hlt s a, fun ha ↦ ha ▸ WithBot.bot_lt_coe s⟩
    rw [hI, Set.encard_singleton]

-- The test trees of level `3` are built from the forests of level `2`.
example (n ℓ : ℕ) (p₁ p₂ : MvPolynomial (Fin ℓ) ℕ) (c : List ℕ+) :
    testTree n ℓ p₁ p₂ 3 c =
      addRoot (omegaCopies (testForestSucc (testForest n ℓ p₁ p₂ 2) (compForest 2) c)) := by
  rw [testTree_eq, testForest_succ n ℓ p₁ p₂ le_rfl]

-- `J²_ω` adds no tree `T[x, x]` to `H²`: no `x ∈ ℕ_+` exceeds `ω`.
example : IsEmpty {x : ℕ+ // (⊤ : WithTop ℕ+) < (x : WithTop ℕ+)} :=
  ⟨fun x ↦ not_top_lt x.2⟩

-- `J^{i+1}_1` adds no tree `U'_{ω,x}` to `H^{i+1}`: no `x ∈ ℕ_+` is below `1`.
example : IsEmpty {x : ℕ+ // (x : WithTop ℕ+) < 1} :=
  ⟨fun x ↦ absurd (WithTop.coe_lt_coe.1 x.2) (not_lt.2 one_le)⟩

end CSLibExtTest.Computability.Automata.AutomaticTreeTestTrees
