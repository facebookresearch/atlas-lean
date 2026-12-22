/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.CoprimeProductMeanValue

open Finset MetaMathlibExt

-- For the empty tuple, the family of nonzero exponents is empty.
example : Filter.Tendsto (fun x : Fin 0 → ℕ =>
    (∑ _n ∈ Fintype.piFinset (fun i => Icc 1 (x i)), (1 : ℂ)) / ∏ i, (x i : ℂ))
    Filter.atTop (nhds 1) := by
  obtain ⟨M, hM, hprod⟩ := euler_product_mean_value_of_coprime_prod (k := 0)
    (fun _ => 1) (by simp) (by
      refine (summable_zero (β := {q : {p : ℕ // p.Prime} × (Fin 0 → ℕ) // q.2 ≠ 0})
        (α := ℝ)).congr fun q => ?_
      exact (q.prop (Subsingleton.elim _ _)).elim)
  have h : M = 1 := by simpa using hprod
  exact h ▸ hM

-- The hypotheses do not require the function to be nonzero at the unit tuple.
example (k : ℕ) : Filter.Tendsto (fun x : Fin k → ℕ =>
    (∑ _n ∈ Fintype.piFinset (fun i => Icc 1 (x i)), (0 : ℂ)) / ∏ i, (x i : ℂ))
    Filter.atTop (nhds 0) := by
  obtain ⟨M, hM, hprod⟩ := euler_product_mean_value_of_coprime_prod (k := k)
    (fun _ => 0) (by simp) (by simp)
  have h : M = 0 := hprod.trans (tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, by simp⟩)
  exact h ▸ hM
