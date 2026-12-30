/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PointToPointConnection
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # Tests for POINT-TO-POINT CONNECTION completeness -/

namespace CSLibExtTest.Complexity.NPComplete.PointToPointConnection

open MetaMathlibExt.Complexity.NPComplete.PointToPointConnection
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp

private theorem path_cover : vertexCoverDec (encodeKG 1 3 [false, true, true]) = true := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  refine ⟨by decide, {(1 : Fin 3)}, by simp, ?_⟩
  have incident : ∀ u v : Fin 3, u ≠ v ∧ adjBits 3 [false, true, true] u v = true →
      u = 1 ∨ v = 1 := by decide
  intro u v h
  simpa using incident u v h

private theorem triangle_no_cover : vertexCoverDec (encodeKG 1 3 [true, true, true]) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  rw [vertexCoverDec, kgDec_encodeKG_eq_true] at accepts
  obtain ⟨-, S, hS, hc⟩ := accepts
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  have h01 : (toGraph 3 [true, true, true]).Adj 0 1 := ⟨by decide, by decide⟩
  have h02 : (toGraph 3 [true, true, true]).Adj 0 2 := ⟨by decide, by decide⟩
  have h12 : (toGraph 3 [true, true, true]).Adj 1 2 := ⟨by decide, by decide⟩
  have incident {a b : Fin 3} (h : (toGraph 3 [true, true, true]).Adj a b) :
      a = v ∨ b = v := by simpa using hc h
  have missing : ∀ z : Fin 3,
      ¬ ((0 = z ∨ 1 = z) ∧ (0 = z ∨ 2 = z) ∧ (1 = z ∨ 2 = z)) := by decide
  exact missing v ⟨incident h01, incident h02, incident h12⟩

/-- The reduced path has a short certificate, while the reduced triangle has none. -/
example : ∃ (f : List Bool → List Bool) (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    IsPolyTime f ∧ (∀ s, vertexCoverDec s = pointToPointConnectionDec (f s)) ∧
      IsPolyTime V ∧ (∀ x, pointToPointConnectionDec x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
      (let x := f (encodeKG 1 3 [false, true, true])
       ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
      (let y := f (encodeKG 1 3 [true, true, true])
       ¬∃ w : List Bool, w.length ≤ p.eval y.length ∧ V (y, w) = true) := by
  obtain ⟨f, hp, hf⟩ := pointToPointConnection_npComplete.2 _ vertexCoverDec_mem_NP
  obtain ⟨p, V, hV, spec⟩ := pointToPointConnection_npComplete.1
  refine ⟨f, p, V, hp, hf, hV, spec, (spec _).mp ((hf _).symm.trans path_cover), ?_⟩
  dsimp only
  intro witness
  have accepts := (hf (encodeKG 1 3 [true, true, true])).trans ((spec _).mpr witness)
  rw [triangle_no_cover] at accepts
  contradiction

end CSLibExtTest.Complexity.NPComplete.PointToPointConnection
