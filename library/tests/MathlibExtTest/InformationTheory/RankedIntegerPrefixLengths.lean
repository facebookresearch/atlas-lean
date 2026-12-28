/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RankedIntegerPrefixLengths

open InformationTheory Finset Real

-- Both actual encoders remain prefix-free when all but one symbol have zero probability.
example := by
  let p := fun i : Fin 2 => if i=0 then (1:ℝ) else 0
  have h := ranked_integer_prefix_lengths 2 p (by intro i; dsimp [p]; positivity)
    (by simp [p]) (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [p] at *)
  exact And.intro h.2.1 h.2.2.1

-- The infinite-support bound for the second code, for any admissible law.
example (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (pn : HasSum p 1) (mono : Antitone p)
    (hent : Summable fun n => p n * logb 2 (p n)) :=
  (ranked_integer_prefix_lengths_infinite p hp pn mono hent).2.2.2.2.2.2
