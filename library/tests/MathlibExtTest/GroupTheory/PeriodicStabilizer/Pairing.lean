/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Pairing

/-! Pair a four-side contour over the trivial subgroups. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

private def f := ([0, 1, 2, 3] : List (Fin 4)).formPerm

example {G : Type} [Group G] : ∃ J, Pairing Finset.univ f J (fun i => decide (i.val % 2 = 0))
    (fun _ => (1 : G)) (fun _ => (1 : G)) := by
  let t := fun i : Fin 4 => decide (i.val % 2 = 0)
  have c : Circuit f 0 [1, 2, 3] := circuit_formPerm (by decide)
  have e (d : Fin 4) : f.SameCycle 0 d := c.mem_iff.mp (by revert d; decide)
  have h : Boundary (fun _ => ⊥) Finset.univ f t (fun _ => (1 : G))
      (fun _ => (1 : G)) := by
    refine ⟨Finset.univ_nonempty, by simp, fun x _ y _ => (e x).symm.trans (e y),
      ?_, by simp, by simp, fun d _ => ⟨fun _ => 1, by simp⟩⟩
    decide
  apply h.pair
  intro q P u k
  obtain ⟨d, hd⟩ := k.nonempty
  exact ⟨d, hd, k.typed d hd⟩
