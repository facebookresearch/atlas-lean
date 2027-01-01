/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.EpsilonNA.DirectRestartStar

/-! # Direct restarts and silent base-language factors -/

namespace CSLibExtTest.DirectRestartStar

open DirectRestart

private def oneBit : εNFA Bool Bool where
  start := {false}
  accept := {true}
  step q c := {t | q = false ∧ c = some true ∧ t = true}

-- Four labels suffice for two one-edge factors: enter, read, restart directly, read.
-- The fresh vertex is not a possible destination for the restart, and no exit is needed.
example : (build oneBit).IsPath none (some true) [none,some true,none,some true] ∧
    ¬ (build oneBit).IsPath (some true) none [none] := by
  constructor
  · have start : false ∈ oneBit.start := rfl
    have final : true ∈ oneBit.accept := rfl
    have read : true ∈ oneBit.step false (some true) := ⟨rfl,rfl,rfl⟩
    exact .cons (some false) _ _ _ _ ⟨false,rfl,rfl,start⟩
      (.cons (some true) _ _ _ _ ⟨true,rfl,Or.inl read⟩
        (.cons (some false) _ _ _ _ ⟨false,rfl,Or.inr ⟨rfl,final,start⟩⟩
          (.cons (some true) _ _ _ _ ⟨true,rfl,Or.inl read⟩ (.nil _))))
  · rw [to_fresh_iff]
    simp

private def nullable : εNFA Unit Unit where
  start := Set.univ
  accept := Set.univ
  step _ _ := ∅

-- Each of three empty factors may still be entered; the resulting trace is nonempty even
-- though its consumed word is empty. A fresh-to-fresh path would incorrectly erase that cost.
example : ∃ r ∈ (build nullable).accept,
    (build nullable).IsPath none r [none,none,none] := by
  apply (trace_iff nullable _).mpr
  refine ⟨[[],[],[]],rfl,?_⟩
  intro p hp
  have he : p = [] := by simpa using hp
  subst p
  exact ⟨(),trivial,(),trivial,.nil _⟩

end CSLibExtTest.DirectRestartStar
