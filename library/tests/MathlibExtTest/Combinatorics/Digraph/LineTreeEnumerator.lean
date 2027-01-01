/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.LineTreeEnumerator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

open MetaMathlibExt MetaMathlibExt.LabeledDigraph.LineTrees Matrix Finset

-- Two parallel arcs 0→1, one return arc, and a loop at 1. Arc weights are not symmetric.
private def G : LabeledDigraph (Fin 2) (Fin 4) Unit where
  src := ![0, 0, 1, 1]
  tgt := ![1, 1, 0, 1]
  label := fun _ => ()
private def w : Fin 4 → ℤ := ![2, 3, 4, 7]
private abbrev H := line G
private def lifted := w ∘ H.tgt
private lemma onto : Function.Surjective G.tgt := by decide +kernel

example : mass G w 0 = 5 ∧ mass G w 1 = 11 := by decide +kernel
example : enumerateForests G w (fun _ => 1) 1 = 9 ∧
    enumerateForests H lifted (fun _ => 1) 1 = 1089 ∧
    enumerateForests H lifted (fun _ => 1) 2 = 319 := by decide +kernel

-- All roots above target 1 contribute 605; the specific line root 0 contributes 88.
example : enumerateForests G w (fun i => if i = 0 then 1 else 0) 1 = 4 ∧
    enumerateForests H lifted (fun e => if G.tgt e = 1 then 1 else 0) 1 = 605 ∧
    enumerateForests H lifted (fun e => if e = 0 then 1 else 0) 1 = 88 := by decide +kernel

example : forestWeight H lifted (fun e => if e = 0 then 1 else 0) 1 = 88 := by
  unfold lifted
  rw [rooted_levine G 0 (by decide +kernel) w, ← enumerate_spec]; decide +kernel
example : forestWeight H lifted (fun _ => 1) 1 = 1089 := by
  rw [show (fun _ : Fin 4 => (1 : ℤ)) = (fun _ : Fin 2 => (1 : ℤ)) ∘ G.tgt from rfl]
  unfold lifted
  rw [levine G onto, ← enumerate_spec]; decide +kernel
example : forestWeight H (fun _ => (1 : ℤ)) (fun _ => 1) 1 = 12 := by
  rw [knuth G onto, ← enumerate_spec]; decide +kernel

-- The determinant factorization is division-free, including at independent signed shifts.
example : (shifted H lifted (![2, -3] ∘ G.tgt)).det = -832 := by
  unfold lifted
  rw [line_determinant G onto, det_fin_two]; decide +kernel
example : enumerateForests H (fun e => (lifted e : ZMod 6)) (fun _ => 1) 1 = 3 := by
  decide +kernel

-- Dropping the no-source hypothesis would give the wrong answer: the two parallel arcs
-- from 0 can both lead only to the loop, so the line graph has one rooted tree, not two.
private def sourceGraph : LabeledDigraph (Fin 2) (Fin 3) Unit :=
  ⟨![0, 0, 1], ![1, 1, 1], fun _ => ()⟩
example : ¬Function.Surjective sourceGraph.tgt ∧
    enumerateForests sourceGraph (fun _ => (1 : ℤ)) (fun _ => 1) 1 = 2 ∧
    enumerateForests (line sourceGraph) (fun _ => (1 : ℤ)) (fun _ => 1) 1 = 1 := by
  decide +kernel
