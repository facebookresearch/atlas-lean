/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteSumsFibLucasMultinomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open MetaMathlibExt Finset

-- For three Fibonacci–Bernoulli factors at degree two, the base is 3/2 at x = 3√5/2.
example :
    (∑ n ∈ range 3,
      ∑ jl ∈ (univ : Finset ((Fin 3 → Fin (n + 1)) × (Fin 3 → Fin (n + 1)))).filter
          (fun jl => (∑ i, (jl.1 i).val) + (∑ i, (jl.2 i).val) = n),
        (Real.sqrt 5) ^ (∑ i, (jl.2 i).val) *
          ((n.factorial : ℝ) /
            ((∏ i, ((jl.1 i).val.factorial : ℝ)) * ∏ i, ((jl.2 i).val.factorial : ℝ))) *
          (Nat.choose 2 n : ℝ) * (∏ i, (bernoulli (jl.2 i).val : ℝ)) *
          (∏ i, ((Nat.fib ((jl.1 i).val + 1) : ℝ) / ((jl.1 i).val + 1 : ℕ))) *
          (3 * Real.sqrt 5 / 2) ^ (2 - n)) = 9 / 4 := by
  rw [← add_mul_fibBeta_pow_eq_sum 3 2 (by decide) (3 * Real.sqrt 5 / 2)]
  unfold fibBeta
  ring

-- At degree two with two factors, x = 0 gives the Euler–Lucas value 4.
-- At x = √5 the Genocchi–Lucas base is 1, so its value is (2√5)^2 = 20.
example :
    (∑ n ∈ range 3,
      ∑ jl ∈ (univ : Finset ((Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (n + 1)))).filter
          (fun jl => (∑ i, (jl.1 i).val) + (∑ i, (jl.2 i).val) = n),
        (Real.sqrt 5 / 2) ^ (∑ i, (jl.2 i).val) *
          ((n.factorial : ℝ) /
            ((∏ i, ((jl.1 i).val.factorial : ℝ)) * ∏ i, ((jl.2 i).val.factorial : ℝ))) *
          (Nat.choose 2 n : ℝ) * (∏ i, (eulerSecNumber (jl.2 i).val : ℝ)) *
          (∏ i, (lucasNumber (jl.1 i).val : ℝ)) * (0 : ℝ) ^ (2 - n)) = 4 ∧
    (∑ n ∈ range 3, (Nat.choose 2 n : ℝ) * (Real.sqrt 5) ^ (2 - n) *
      ∑ j ∈ (univ : Finset (Fin 2 → Fin (n + 1))).filter (fun j => ∑ i, (j i).val = n),
        ((n.factorial : ℝ) / ∏ i, ((j i).val.factorial : ℝ)) *
          ∏ i, genLucasCoeff (j i).val) = 20 := by
  constructor
  · rw [← two_pow_mul_add_half_pow 2 2 (by decide) 0]
    norm_num
  · rw [← two_sqrt5_pow_mul_add 2 2 (by decide) (Real.sqrt 5)]
    have hbase : Real.sqrt 5 + ((2 : ℕ) : ℝ) * fibBeta = 1 := by
      unfold fibBeta
      push_cast
      ring
    rw [hbase]
    norm_num [mul_pow, Real.sq_sqrt]

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
