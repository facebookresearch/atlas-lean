/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StirlingEdgeworthExpansion
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Filter

namespace MathlibExtTest.Probability.StirlingEdgeworthExpansion

/-- The expansion of order `2`, with three correction terms, uniformly for `θ ∈ [1/2, 2]`. -/
theorem stirling_edgeworth_expansion_Icc :
    ∃ H : ℕ → ℝ → ℝ → ℝ,
      (∀ j, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2,
        ∃ P : Polynomial ℝ, P.natDegree ≤ 3 * j ∧ ∀ x, H j x θ = P.eval x) ∧
      (∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x, H 0 x θ = 1) ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ k ∈ Finset.Icc 1 n,
          Real.log n ^ (3 / 2 : ℝ) *
              |θ ^ k * (Nat.stirlingFirst n k : ℝ) / (∏ i ∈ Finset.range n, (θ + (i : ℝ))) -
                Real.exp (-((((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) ^ 2 / 2)) /
                  Real.sqrt (2 * Real.pi * θ * Real.log n) *
                  ∑ j ∈ Finset.range 3,
                    H j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) θ /
                      (θ * Real.log n) ^ ((j : ℝ) / 2)| < ε := by
  obtain ⟨H, hP, h0, hH⟩ := MetaMathlibExt.stirling_edgeworth_expansion 2 (Set.Icc (1 / 2) 2)
    isCompact_Icc fun _ hθ => lt_of_lt_of_le (by norm_num) hθ.1
  refine ⟨H, hP, h0, fun ε hε => (hH ε hε).mono fun n hn θ hθ k hk => ?_⟩
  have e : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
  have h := hn θ hθ k hk
  rw [e] at h
  simpa only [Real.rpow_eq_pow] using h

/-- For uniformly random permutations (`θ = 1`) the Ewens point mass is `s(n, k) / n!`, the
proportion of permutations of `n` elements with exactly `k` cycles, and the expansion holds for
it with polynomials `H_j` of degree at most `3j`, where `H_0 = 1`. -/
theorem stirlingFirst_div_factorial_expansion (r : ℕ) :
    ∃ H : ℕ → Polynomial ℝ, (∀ j, (H j).natDegree ≤ 3 * j) ∧ H 0 = 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 n,
        Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) *
            |(Nat.stirlingFirst n k : ℝ) / n.factorial -
              Real.exp (-((((k : ℝ) - Real.log n) / Real.sqrt (Real.log n)) ^ 2 / 2)) /
                Real.sqrt (2 * Real.pi * Real.log n) *
                ∑ j ∈ Finset.range (r + 1),
                  (H j).eval (((k : ℝ) - Real.log n) / Real.sqrt (Real.log n)) /
                    Real.rpow (Real.log n) ((j : ℝ) / 2)| < ε := by
  obtain ⟨H, hP, h0, hH⟩ := MetaMathlibExt.stirling_edgeworth_expansion r {1} isCompact_singleton
    (by simp)
  choose P hdeg hP using fun j => hP j 1 (Set.mem_singleton 1)
  refine ⟨P, hdeg, Polynomial.funext fun x => ?_, fun ε hε => (hH ε hε).mono fun n hn k hk => ?_⟩
  · rw [← hP, h0 1 (Set.mem_singleton 1), Polynomial.eval_one]
  have hprod : ∏ i ∈ Finset.range n, ((1 : ℝ) + i) = n.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  have h := hn 1 (Set.mem_singleton 1) k hk
  rw [hprod] at h
  simpa only [one_pow, one_mul, mul_one, hP] using h

/-- The case `r = 0` for `θ = 1`: since `H_0 = 1`, this is the local limit theorem for the number
of cycles of a uniformly random permutation. -/
theorem stirlingFirst_div_factorial_local_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 n,
      Real.sqrt (Real.log n) *
          |(Nat.stirlingFirst n k : ℝ) / n.factorial -
            Real.exp (-((((k : ℝ) - Real.log n) / Real.sqrt (Real.log n)) ^ 2 / 2)) /
              Real.sqrt (2 * Real.pi * Real.log n)| < ε := by
  obtain ⟨H, -, h0, hH⟩ := stirlingFirst_div_factorial_expansion 0
  refine (hH ε hε).mono fun n hn k hk => ?_
  simpa [h0, Real.sqrt_eq_rpow] using hn k hk

end MathlibExtTest.Probability.StirlingEdgeworthExpansion
