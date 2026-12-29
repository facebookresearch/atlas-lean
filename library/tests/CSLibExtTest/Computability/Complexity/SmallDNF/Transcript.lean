/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Transcript

open Cslib.Complexity.Classes.SmallDNF Finset

example : Nonempty (Guide univ (fun x : Fin 2 → Bool => x 1) 1) := by
  apply Side.guide (b := false)
  intro x _ hx
  exact ⟨{1}, by simp, fun y _ hy => (hy 1 (by simp)).trans hx⟩

example (x : Fin 2 → Bool) : Batch (fun _ => {0, 1}) x {1} := by
  simpa using Batch.cons (read := fun _ : Fin 2 → Bool => {0, 1})
    (singleton_nonempty 1) (by simp) self_mem_cube (.nil x) (by simp)
