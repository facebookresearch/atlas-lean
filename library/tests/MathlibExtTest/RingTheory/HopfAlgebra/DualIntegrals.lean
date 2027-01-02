/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.DualIntegrals

/-! The two Sweedler formulas and an example of a nonzero integral. -/

open DualIntegrals

universe u

variable {k H : Type*} {ι : Type u} [Field k] [Ring H] [HopfAlgebra k H]

example {φ : Module.Dual k H} (hφ : left φ) {h : H} (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, φ (r.right i) • r.left i = φ h • (1 : H) := by
  rw [← (rules.{_, _, u, u} φ).1 h ι r]
  exact hφ h

example {φ : Module.Dual k H} (hφ : right φ) {h : H} (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, φ (r.left i) • r.right i = φ h • (1 : H) := by
  rw [← (rules.{_, _, u, u} φ).2.1 h ι r]
  exact hφ h

example : coFrobenius k k := by
  refine ⟨LinearMap.id, ?_, ?_⟩
  · intro h
    exact one_ne_zero (DFunLike.congr_fun h 1)
  · intro x
    simp
