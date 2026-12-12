/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.LastExitTours
import Mathlib.Data.Fin.VecNotation

open MetaMathlibExt MetaMathlibExt.LabeledDigraph.LastExit Finset

-- All labels agree: edge identities 0 and 1 still distinguish the parallel arcs 0→1.
private def network : LabeledDigraph (Fin 3) (Fin 8) Unit where
  src := ![0, 0, 1, 1, 2, 0, 1, 2]
  tgt := ![1, 1, 0, 2, 0, 0, 1, 2]
  label := fun _ => ()

private def q : Fin 3 → List (Fin 8) := ![[0, 5, 1], [6, 2, 3], [7, 4]]
private def bad : Fin 3 → List (Fin 8) := ![[0, 5, 1], [6, 2, 3], [4, 7]]
private def goodWord : List (Fin 8) := [0, 6, 2, 5, 1, 3, 7, 4]
private lemma balanced : LabeledDigraph.Rotor.Balanced network := by
  unfold LabeledDigraph.Rotor.Balanced; decide +kernel
private lemma positive : ∀ i, (outgoing network i).Nonempty := by decide +kernel

example : decode network 8 0 q = goodWord ∧ decode network 8 0 bad = [0, 6, 2, 5, 1, 3, 4] := by
  decide +kernel
example : LeadsTo network 0 ![0, 3, 4] ∧ ¬LeadsTo network 0 ![0, 3, 7] := by
  simp only [leadsTo_iff_bounded]; decide +kernel
example : treeCount network 0 = 2 := by decide +kernel
example : Nat.card (Tours network 0) = 8 := by
  rw [best network balanced positive, ← treeCount_spec]; decide +kernel
example : treeCount network 0 = treeCount network 4 :=
  treeCount_independent network balanced positive 0 4

-- Independent exhaustive check on a smaller multidigraph: two distinct arcs in each direction.
private def pair : LabeledDigraph Bool (Fin 4) Unit where
  src := ![false, false, true, true]
  tgt := ![true, true, false, false]
  label := fun _ => ()
private def accepts (x : Bool) : List (Fin 4) → Bool
  | [] => !x
  | e :: l => (pair.src e == x) && accepts (pair.tgt e) l
example : (univ.filter (fun a : Fin 4 → Fin 4 => a 0 = 0 ∧ (List.ofFn a).Nodup ∧
    accepts false (List.ofFn a) = true)).card = 2 := by decide +kernel
example : Nat.card (Tours pair 0) = 2 := by
  rw [best pair (by unfold LabeledDigraph.Rotor.Balanced; decide +kernel) (by decide +kernel),
    ← treeCount_spec]
  decide +kernel

-- Degree balance is not connectivity: both loops are forced but on different vertices.
private def separate : LabeledDigraph Bool Bool Unit := ⟨id, id, fun _ => ()⟩
example : Nat.card (Tours separate false) = 0 := by
  rw [best separate (by unfold LabeledDigraph.Rotor.Balanced; decide +kernel) (by decide +kernel),
    ← treeCount_spec]
  decide +kernel
