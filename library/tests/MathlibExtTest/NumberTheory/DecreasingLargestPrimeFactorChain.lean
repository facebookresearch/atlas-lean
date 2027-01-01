/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChain

open MathlibExt.NumberTheory.DecreasingLargestPrimeFactorChainErdosProblem648Wanted

-- The upper endpoint is excluded.
example : decreasingPrimeFactorChain 2 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro t ⟨a, _, ha, _⟩
  by_contra! ht
  have := ha ⟨0, ht⟩
  omega

-- The chain 3, 4 works, but a chain of length three would have to start with 2, 3.
example : decreasingPrimeFactorChain 5 = 2 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i => 3 + i.val, fun _ _ h => Nat.add_lt_add_left h 3, ?_, ?_⟩
    · intro i
      dsimp only
      omega
    · intro i j hij
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj]
      decide +kernel
  · rintro t ⟨a, ha, hb, hp⟩
    by_contra! ht
    let i : Fin t := ⟨0, by omega⟩
    let j : Fin t := ⟨1, by omega⟩
    let k : Fin t := ⟨2, ht⟩
    have hij : i < j := by exact Nat.zero_lt_succ _
    have hjk : j < k := by exact Nat.lt_succ_self _
    have hi := (hb i).1
    have hk := (hb k).2
    have h₁ := ha hij
    have h₂ := ha hjk
    have h := hp hij
    simp only [show a i = 2 by omega, show a j = 3 by omega] at h
    exact (by decide +kernel : ¬(3 : ℕ).primeFactors.sup id < (2 : ℕ).primeFactors.sup id) h

example : Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (decreasingPrimeFactorChain n : ℝ))
    (fun n => Real.sqrt (n / Real.log n)) := decreasingPrimeFactorChainOrder_holds
