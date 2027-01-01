/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Harmonic

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : (∑ n ∈ ({1, 3, 4} : Finset ℕ), 1 / (n : ℝ)) ^ 2 ≤
    2 * ∑ n ∈ ({1, 3, 4} : Finset ℕ), (1 + log n) / n :=
  triangle (by simp)

example : ((2 : ℝ) - 1) * (∑ n ∈ Icc (1 : ℕ) 6, (n.factorization 2 : ℝ) / n) ≤
    ∑ n ∈ Icc (1 : ℕ) 6, 1 / (n : ℝ) := by
  have h : ∀ n ∈ Icc (1 : ℕ) 6, ∀ m : ℕ, m ∣ n → m ∈ Icc (1 : ℕ) 6 := by
    intro n hn m hm
    obtain ⟨ha, hb⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hm ha, (Nat.le_of_dvd ha hm).trans hb⟩
  simpa using exponent_mean (fun _ hn => (mem_Icc.mp hn).1) h Nat.prime_two

end MathlibExt.NumberTheory.EvenPseudoprimeSum
