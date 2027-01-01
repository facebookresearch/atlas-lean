/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HyperplaneArrangement.WhitneyBrokenCircuit
import Mathlib.Algebra.Field.ZMod

/-! # Tests for Whitney's broken-circuit theorem for affine hyperplanes -/

namespace MathlibExtTest.Combinatorics.HyperplaneArrangement.WhitneyBrokenCircuit

open AffineArrangement

-- An empty arrangement: every point of `K ^ d` avoids it.
example (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) (a : Fin 0 → Fin d → K)
    (b : Fin 0 → K) : (avoiding a b).card = Fintype.card K ^ d := by
  simp [avoiding]

-- A zero normal with a zero offset is the whole space, so no point avoids it.
example (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    avoiding (fun (_ : Unit) (_ : Fin d) => (0 : K)) (fun _ => 0) = ∅ := by
  simp [avoiding, Matrix.mulVec, dotProduct]

-- A zero normal with a nonzero offset is empty, so every point avoids it.
example (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    avoiding (fun (_ : Unit) (_ : Fin d) => (0 : K)) (fun _ => 1) = Finset.univ := by
  simp [avoiding, Matrix.mulVec, dotProduct]

-- A zero normal with a zero offset is a circuit with an empty broken circuit, so even `∅` is not
-- NBC.
example (K : Type*) [Field K] (d : ℕ) :
    ¬ IsNBC (fun (_ : Unit) (_ : Fin d) => (0 : K)) (fun _ => 0) ∅ := by
  intro h
  refine h () ⟨{()}, ⟨⟨fun _ => 1, ⟨(), Finset.mem_singleton_self _, one_ne_zero⟩, by simp,
    by simp⟩, fun D hD ⟨lam, ⟨i, hi, _⟩, _⟩ => ?_⟩, Finset.mem_singleton_self _, by simp,
    by simp⟩
  rw [Finset.ssubset_singleton_iff] at hD
  simp [hD] at hi

-- A worked example: of the two points of `ZMod 2`, one avoids the hyperplane `u = 1`.
example : (avoiding (fun (_ : Fin 1) (_ : Fin 1) => (1 : ZMod 2)) (fun _ => 1)).card = 1 := by
  decide

open Classical in
-- The power form of Whitney's theorem, for any finite field and linearly ordered family.
example (K : Type*) [Field K] [Fintype K] [DecidableEq K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (d : ℕ) (a : ι → Fin d → K) (b : ι → K) :
    ((avoiding a b).card : ℤ) = ∑ B ∈ (Finset.univ : Finset ι).powerset.filter
      (fun B => IsNBC a b B ∧ (meeting a b B).Nonempty),
        (-1) ^ B.card * (Fintype.card K : ℤ) ^ (d - B.card) :=
  card_avoiding_eq_nbc_pow a b

end MathlibExtTest.Combinatorics.HyperplaneArrangement.WhitneyBrokenCircuit
