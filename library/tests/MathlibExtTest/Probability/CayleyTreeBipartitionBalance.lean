/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CayleyTreeBipartitionBalance
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-! # Six-vertex census of tree bipartitions -/

open Finset MathlibExt.Probability.CayleyTreeBipartitionBalance
namespace MathlibExtTest.CayleyTreeBipartitionBalance

private abbrev V := Fin 6
private abbrev Code := Fin 4 → V

-- Decode in Prüfer order: the smallest label not in the remaining word is a leaf.
-- The terminal pair is the last edge. Fallbacks are never reached on these words.
private def edges (alive : List V) : List V → List (V × V)
  | [] => [(alive[0]?.getD 0, alive[1]?.getD 0)]
  | v :: w =>
    let leaf := (alive.find? (fun x ↦ !(v :: w).contains x)).getD 0
    (leaf, v) :: edges (alive.erase leaf) w

private def decoded (c : Code) := edges (List.finRange 6) (List.ofFn c)

-- Restore the leaves in reverse order. Each gets the opposite color from its parent.
private def paint : List (V × V) → Finset V
  | [] => ∅
  | (x, y) :: es =>
    let s := paint es
    if y ∈ s then s.erase x else insert x s

private def rootClass (c : Code) :=
  let s := paint (decoded c)
  if 0 ∈ s then s else sᶜ

private def count (p : Code → Prop) [DecidablePred p] := (univ.filter p).card
private def size (a : ℕ) := count (fun c ↦ (rootClass c).card = a)

-- Test the labeled partition on the edges themselves as well as the size histogram.
example : ∀ c : Code, 0 ∈ rootClass c ∧ (decoded c).length = 5 ∧
    ∀ e ∈ decoded c, (e.1 ∈ rootClass c ↔ e.2 ∉ rootClass c) := by decide +kernel
example : (List.range 7).map size = [0, 1, 160, 810, 320, 5, 0] := by decide +kernel
example : count (fun c ↦ rootClass c = {0, 1, 2}) = 81 := by decide +kernel
example : count (fun c ↦ 1 ∈ rootClass c) = 552 := by decide +kernel

-- Independent checks from the proved graph laws, not the leaf decoder.
example : probability (fun T : Tree 6 ↦ (side T 0).card = 3) = 5 / 8 := by
  rw [class_size (by decide) 0 (by decide : 0 < 3)]; norm_num [Nat.choose]
example : probability (fun T : Tree 6 ↦ side T 0 = {0, 1, 2}) = 1 / 16 := by
  rw [specified_side (by decide)]; norm_num

-- On an unbalanced split the fair and fixed-root probabilities differ.
example : fairSideMass (0 : Fin 6) 2 = 5 / 27 ∧
    probability (fun T : Tree 6 ↦ (side T 0).card = 2) = 10 / 81 := by
  constructor
  · rw [fair_size (by decide) 0 (by decide : 2 ≤ 6)]
    norm_num [Nat.choose]
  · rw [class_size (by decide) 0 (by decide : 0 < 2)]
    norm_num [Nat.choose]

end MathlibExtTest.CayleyTreeBipartitionBalance
