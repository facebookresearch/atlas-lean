/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseKernelRelabeling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example {n : ℕ} (t : ℝ) (rate : t∈Set.Ioo (0:ℝ) 1) (F : Equiv.Perm (Finset (Fin n)))
    (z : F ∅=∅) (h : ∀ S T,(F S ∆ F T).card=(S ∆ T).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ S,F S=S.map π.toEmbedding := by
  obtain ⟨⟨U,π⟩,ok,_⟩ := (cube_noise_kernel_relabeling t rate F).2.mp h
  have e := ok ∅; rw [z] at e; have empty : U=∅ := by simpa [symmDiff] using e.symm
  exact ⟨π,fun S => by simpa [empty,symmDiff] using ok S⟩
