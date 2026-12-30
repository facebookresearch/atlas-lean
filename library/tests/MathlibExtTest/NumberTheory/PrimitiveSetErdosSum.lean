/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveSetErdosSum

open MathlibExt.NumberTheory.PrimitiveSetErdosSumErdosProblem164Wanted

example : Summable (fun p : {p : ℕ | p.Prime} => 1 / ((p : ℝ) * Real.log p)) := by
  refine (primesMaximizeErdosSum_holds {p | Nat.Prime p} (fun p hp => Nat.Prime.two_le hp) ?_).1
  intro p hp q hq hd
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hd

-- A prime power and a squarefree composite with a common prime factor.
example : (∑' a : ({4, 6} : Set ℕ), 1 / ((a : ℝ) * Real.log a)) ≤
    ∑' p : {p : ℕ | p.Prime}, 1 / ((p : ℝ) * Real.log p) := by
  refine (primesMaximizeErdosSum_holds {4, 6} ?_ ?_).2
  · simp
  · intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
