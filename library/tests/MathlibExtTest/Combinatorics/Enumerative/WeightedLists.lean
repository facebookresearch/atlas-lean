/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedLists
import Mathlib.Data.Fintype.EquivFin

/-! # Tests of the sequence construction -/

open MetaMathlibExt

namespace WeightedLists

-- One object of each positive size gives an infinite alphabet with finite layers.
private def letters : CombinatorialClass where
  Obj := ℕ
  countable_obj := inferInstance
  size := Nat.succ
  finite_layer n := Finite.of_injective (fun _ : {x : ℕ // x.succ = n} ↦ ()) fun x y _ ↦
    Subtype.ext (Nat.succ.inj (x.property.trans y.property.symm))

private lemma pos (x : letters.Obj) : 0 < letters.size x := Nat.succ_pos x

example (n : ℕ) : Finite {l : List ℕ // (seq letters pos).size l = n} :=
  (seq letters pos).finite_layer n

-- Restricting to nonempty representatives preserves finiteness.
example (n : ℕ) : {l : List ℕ | l ≠ [] ∧ total letters l = n}.Finite :=
  (finite_lists_of_total_eq letters pos n).subset fun _ hl ↦ hl.2

-- Order distinguishes the words even though it does not change their size.
example : ∃ u v : (seq letters pos).Obj, u ≠ v ∧ (seq letters pos).size u = 3 ∧
    (seq letters pos).size v = 3 := by
  refine ⟨([0, 1] : List ℕ), ([1, 0] : List ℕ), ?_, rfl, rfl⟩
  change ([0, 1] : List ℕ) ≠ [1, 0]
  decide

example : (seq letters pos).size ([2, 2] : List ℕ) = 6 ∧ (seq letters pos).size [] = 0 := by
  obtain ⟨_, empty, _, twice, _⟩ := rules letters pos
  exact ⟨twice (2 : ℕ), empty⟩

-- If a size-zero letter exists, arbitrarily many copies give an infinite zero layer.
example (X : CombinatorialClass) (x : X.Obj) (hx : X.size x = 0) :
    Infinite {l : List X.Obj // total X l = 0} := by
  refine Infinite.of_injective (fun n : ℕ ↦ ⟨List.replicate n x, ?_⟩) ?_
  · simp [total, hx, List.sum_replicate]
  · intro n m h
    exact List.replicate_left_injective x (congrArg Subtype.val h)

end WeightedLists
