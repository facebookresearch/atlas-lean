/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NottinghamGroupFreeSubgroupKourovka12Problem24
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Tests for free subgroups of the Nottingham group

The Nottingham condition holds for the identity and fails for `X ↦ -X` modulo 3. For every prime
the Nottingham group is not commutative and has an element of infinite order.
-/

open MathlibExt.GroupTheory.NottinghamGroupFreeSubgroupKourovka12Problem24Wanted
open PowerSeries

example (R : Type*) [CommRing R] : IsNottingham (1 : RingAut R⟦X⟧) := by
  simp [IsNottingham]

-- The sign change of the variable moves `X` by `X`, which is not a multiple of `X ^ 2`.
example (φ : RingAut (ZMod 3)⟦X⟧) (hφ : φ X = -X) : ¬IsNottingham φ := by
  rw [IsNottingham, hφ, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro h
  have := h 1 one_lt_two
  simp only [map_sub, map_neg, coeff_one_X] at this
  revert this
  decide

example : ∃ φ : RingAut (ZMod 3)⟦X⟧, φ X = -X :=
  ⟨RingEquiv.ofRingHom (rescale (-1)) (rescale (-1))
    (by rw [← rescale_mul]; simp) (by rw [← rescale_mul]; simp), by simp⟩

example (p : ℕ) (hp : p.Prime) : ∃ φ ψ : RingAut (ZMod p)⟦X⟧,
    IsNottingham φ ∧ IsNottingham ψ ∧ φ * ψ ≠ ψ * φ := by
  obtain ⟨f, hf, h⟩ := nottinghamContainsFreeGroup_holds p hp
  refine ⟨f (.of 0), f (.of 1), h _, h _, fun hc => ?_⟩
  rw [← map_mul, ← map_mul] at hc
  exact absurd (FreeGroup.eq_of_commute_of_of (hf hc)) (by decide)

example (p : ℕ) (hp : p.Prime) : ∃ φ : RingAut (ZMod p)⟦X⟧,
    IsNottingham φ ∧ ∀ n, φ ^ n = 1 → n = 0 := by
  obtain ⟨f, hf, h⟩ := nottinghamContainsFreeGroup_holds p hp
  refine ⟨f (.of 0), h _, fun n hn => ?_⟩
  rw [← map_pow, ← map_one f] at hn
  simpa using congrArg FreeGroup.norm (hf hn)
