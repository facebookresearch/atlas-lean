/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.AbstractInterpretationConcretization
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Order.Interval.Set.Basic

/-!
# Tests for soundness through a concretization map

The concrete properties are the sets of natural numbers, and the transformer adds $0$ and the
successors of the elements below $5$, so its least fixed point is $\{0, \dots, 5\}$. The abstract
properties are the natural numbers, an abstract value $n$ meaning the set of numbers at most $n$.

* That concretization has no abstraction map forming a Galois connection with it, since no
  natural number bounds all of them.
* The abstract transformer sending $5$ to $5$ and every other value to $100$ is not monotone, and
  it satisfies the local soundness condition.
* So, as $5$ is an abstract pre-fixed point, every element of the least fixed point is at most
  $5$.
-/

namespace CSLibExtTest.Languages.AbstractInterpretationConcretization

open Cslib.AbstractInterpretation

-- Add `0` and the successors of the elements below `5`.
private def step (s : Set ℕ) : Set ℕ := insert 0 ((· + 1) '' (s ∩ Set.Iio 5))

private theorem step_mono : Monotone step :=
  fun _ _ h => Set.insert_subset_insert (Set.image_mono (Set.inter_subset_inter_left _ h))

private def stepHom : Set ℕ →o Set ℕ := ⟨step, step_mono⟩

private theorem monotone_Iic : Monotone (Set.Iic : ℕ → Set ℕ) :=
  fun _ _ h => Set.Iic_subset_Iic.mpr h

-- The concretization `n ↦ {k | k ≤ n}` has no left adjoint: no natural number bounds them all.
example : ¬ ∃ α : Set ℕ → ℕ, GaloisConnection α Set.Iic := by
  rintro ⟨α, gc⟩
  have h := gc.le_u_l Set.univ (Set.mem_univ (α Set.univ + 1))
  rw [Set.mem_Iic] at h
  omega

-- An abstract transformer that is not monotone.
private def absStep (n : ℕ) : ℕ := if n = 5 then 5 else 100

example : ¬ Monotone absStep := fun h => by
  have := h (show 4 ≤ 5 by decide)
  simp [absStep] at this

-- It satisfies the local soundness condition.
private theorem sound (n : ℕ) : stepHom (Set.Iic n) ≤ Set.Iic (absStep n) := by
  rintro x (rfl | ⟨k, ⟨hk, hk5⟩, rfl⟩)
  · exact Nat.zero_le _
  · rw [Set.mem_Iic] at hk ⊢
    rw [Set.mem_Iio] at hk5
    simp only [absStep]
    split_ifs <;> omega

-- So every element of the least fixed point is at most `5`.
example : ∀ x ∈ OrderHom.lfp stepHom, x ≤ 5 := fun x hx =>
  (lfp_le_of_concretization_sound monotone_Iic stepHom sound (a := 5) (by simp [absStep])).2 hx

end CSLibExtTest.Languages.AbstractInterpretationConcretization
