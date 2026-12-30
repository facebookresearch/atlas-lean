/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import CSLibExt.Logics.Modal.OmegaExpansion

/-! # Examples of the ω-expansion -/

namespace Cslib.Logic.Modal.HML

open OmegaExpansion

-- Only the action true is available. It takes false to true, which has no outgoing edges.
private def twoStates : Model Bool Bool Unit where
  lts := ⟨fun s a t => s = false ∧ a = true ∧ t = true⟩
  v s _ := s = true

example : ¬ (omegaExpansion twoStates false).lts.HasOutLabel (root twoStates.lts false) false := by
  rw [hasOutLabel_iff, endpoint_root]
  rintro ⟨_, _, h, _⟩
  contradiction

-- Two different copies have the same endpoint, and both inherit its valuation.
example :
    let x := root twoStates.lts false
    let M := omegaExpansion twoStates false
    ∃ y z, y ≠ z ∧ M.lts.Tr x true y ∧ M.lts.Tr x true z ∧
      M.v y () ∧ M.v z () ∧ ¬ M.lts.HasOutLabel y true := by
  intro x M
  obtain ⟨f, hinj, hf⟩ := copies twoStates false x true true ⟨rfl, rfl, rfl⟩
  refine ⟨f 0, f 1, hinj.ne (by decide), (hf 0).2.1, (hf 1).2.1, ?_, ?_, ?_⟩
  · exact (valuation_iff twoStates false _ ()).mpr (hf 0).2.2
  · exact (valuation_iff twoStates false _ ()).mpr (hf 1).2.2
  · dsimp only [M]
    rw [hasOutLabel_iff, (hf 0).2.2]
    rintro ⟨_, h, _⟩
    contradiction

-- Paths with identical last triples retain their different intermediate states.
example :
    let T : LTS Bool Unit := ⟨fun _ _ _ => True⟩
    let x : Node T false := ⟨[((), 0, false), ((), 0, true)],
      .stepL trivial (.of_tr trivial)⟩
    let y : Node T false := ⟨[((), 0, true), ((), 0, true)],
      .stepL trivial (.of_tr trivial)⟩
    endpoint false x.val = endpoint false y.val ∧ x ≠ y := by
  intro T x y
  refine ⟨rfl, fun h => ?_⟩
  have he := congrArg Subtype.val h
  simp [x, y] at he

-- With the sole label (), the outgoing-label equivalence applies to a Kripke structure.
example :
    let K : KripkeStructure Bool Unit :=
      ⟨⟨fun s _ t => s ≠ t⟩, {false}, fun s _ => s = true⟩
    let M : Model Bool Unit Unit := ⟨K.lts, K.label⟩
    (omegaExpansion M false).lts.HasOutLabel (root K.lts false) () ↔
      K.lts.HasOutLabel false () := by
  intro K M
  exact hasOutLabel_iff M false (root K.lts false) ()

end Cslib.Logic.Modal.HML
