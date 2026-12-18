/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.RotorUnicycle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open MetaMathlibExt MetaMathlibExt.LabeledDigraph.Rotor Equiv Function Finset

-- At each vertex one loop and one edge to the other vertex. All labels are identical;
-- distinguishing arcs must therefore use edge identities, not their label values.
private abbrev G : LabeledDigraph (Fin 2) (Fin 4) Unit :=
  ⟨![0, 0, 1, 1], ![0, 1, 0, 1], fun _ => ()⟩
private abbrev spin : Perm (Fin 4) := swap 0 1 * swap 2 3
private def o : Order G := ⟨spin, (orderCheck_spec ..).mp (by decide +kernel)⟩
private def initial : State G := ⟨0, ![0, 2], by decide +kernel⟩
private lemma eu : Balanced G := by unfold Balanced; decide +kernel
private lemma uni : Unicycle initial := (check_spec _).mp (by decide +kernel)
example : trace o initial 4 = [1, 3, 2, 0] := by decide +kernel
example : (atTime o initial 3).chip = initial.chip ∧
    (atTime o initial 3).rotor 0 ≠ initial.rotor 0 := by decide +kernel
example : minimalPeriod (step o) initial = 4 := exact_period o initial eu uni
example : arc o initial 1001 = arc o initial 5 := (arc_eq_iff o initial eu uni ..).mpr (by decide)
example : (trace o initial 9).count 1 = 3 ∧ (trace o initial 9).count 0 = 2 := by decide +kernel
-- Both rotors initially point to loops. After one transition this state has entered the
-- recurrent class, but it is not itself a unicycle and its first four arcs repeat edge 1.
private def twoLoops : State G := ⟨0, ![0, 3], by decide +kernel⟩
example : ¬Unicycle twoLoops ∧ Unicycle (step o twoLoops) ∧ trace o twoLoops 4 = [1, 2, 0, 1] := by
  rw [← check_spec, ← check_spec]; decide +kernel
-- Two parallel arcs 0 -> 1, but only one arc 1 -> 0. The graph is strongly connected but
-- not degree-balanced; the rotor state returns after four steps, not after the three edges.
private abbrev H : LabeledDigraph (Fin 2) (Fin 3) Unit :=
  ⟨![0, 0, 1], ![1, 1, 0], fun _ => ()⟩
private def q : Order H := ⟨swap 0 1, (orderCheck_spec ..).mp (by decide +kernel)⟩
private def u : State H := ⟨0, ![0, 2], by decide +kernel⟩
example : ¬Balanced H ∧ Unicycle u ∧ trace q u 4 = [1, 2, 0, 2] := by
  unfold Balanced; rw [← check_spec]; decide +kernel
example : atTime q u 4 = u ∧ atTime q u 3 ≠ u := by
  constructor
  · apply State.ext; decide +kernel; funext v; fin_cases v <;> decide +kernel
  · exact fun eq => (by decide +kernel : (atTime q u 3).chip ≠ u.chip) (congrArg State.chip eq)
-- Two disjoint singleton loops: recurrence from a chip confined to vertex 0 does not
-- imply the unicycle condition without accessibility of the other vertex.
private abbrev isolated : LabeledDigraph (Fin 2) (Fin 2) Unit := ⟨id, id, fun _ => ()⟩
private def fixedOrder : Order isolated := ⟨1, (orderCheck_spec ..).mp (by decide +kernel)⟩
private def fixedState : State isolated := ⟨0, id, fun _ => rfl⟩
example : step fixedOrder fixedState = fixedState ∧ ¬ Unicycle fixedState := by
  constructor
  · apply State.ext; rfl; funext v; fin_cases v <;> rfl
  · rw [← check_spec]; decide +kernel

-- The walk predicates also expose their mathematical witnesses through an ordinary import.
example (v : Fin 2) : ∃ k : ℕ, (G.tgt ∘ initial.rotor)^[k] v = initial.chip := uni v
example (a : Accessible initial) (v : Fin 2) :
    Relation.ReflTransGen (fun x y => ∃ e, G.src e = x ∧ G.tgt e = y) initial.chip v := a v
