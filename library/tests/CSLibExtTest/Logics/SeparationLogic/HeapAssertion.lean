/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.HeapAssertion

open Cslib.SeparationLogic HeapAssertion

variable {Var : Type} (x : Var) (s : Var → Int)

-- Removing the cell named by x leaves the wand, even when other cells remain.
example (P : HeapAssertion Var Int Int) (h : Finmap (fun _ : Int => Int))
    (hp : P s h) (hx : h.lookup (s x) = some 16) :
    wand (pointsTo (fun t => t x) (fun _ => 16)) P s (h.erase (s x)) :=
  wand_pointsTo_erase hp hx

-- Allocation at the same address rules out every candidate extension.
example : wand (pointsTo (fun t => t x) (fun _ => (16 : Int))) (fun _ _ => False) s
    (Finmap.singleton (s x) 0) := by
  intro k hd hk
  change k = Finmap.singleton (s x) 16 at hk
  subst k
  exact hd (s x) (by simp) (by simp)

-- An empty heap admits the extension; the wand must check its postcondition.
example : ¬wand (pointsTo (fun t => t x) (fun _ => (16 : Int))) emp s ∅ := by
  intro hw
  have he := hw (Finmap.singleton (s x) 16) (by intro a _; exact Finmap.notMem_empty) rfl
  have hm : s x ∈ (∅ ∪ Finmap.singleton (s x) 16 : Finmap (fun _ : Int => Int)) := by simp
  rw [show _ = ∅ from he] at hm
  exact Finmap.notMem_empty hm

example : Valid (wand (emp : HeapAssertion Var Int Int) (star (fun _ _ => True) emp)) := by
  intro t h k hd hk
  exact ⟨h, k, hd.symm, rfl, trivial, hk⟩
