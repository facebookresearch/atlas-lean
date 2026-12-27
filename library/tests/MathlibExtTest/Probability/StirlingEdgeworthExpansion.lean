/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.StirlingEdgeworthExpansion

@[expose] public section

open Filter

namespace MathlibExtTest.Probability.StirlingEdgeworthExpansion

/-- The expansion of order `2`, with three correction terms, uniformly for `θ ∈ [1/2, 2]`. -/
theorem stirling_edgeworth_expansion_Icc :
    ∃ H : ℕ → ℝ → ℝ → ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ k ∈ Finset.Icc 1 n,
        Real.log n ^ (3 / 2 : ℝ) *
            |θ ^ k * (Nat.stirlingFirst n k : ℝ) / (∏ i ∈ Finset.range n, (θ + (i : ℝ))) -
              Real.exp (-((((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) ^ 2 / 2)) /
                Real.sqrt (2 * Real.pi * θ * Real.log n) *
                ∑ j ∈ Finset.range 3,
                  H j (((k : ℝ) - θ * Real.log n) / Real.sqrt (θ * Real.log n)) θ /
                    (θ * Real.log n) ^ ((j : ℝ) / 2)| < ε := by
  obtain ⟨H, hH⟩ := MetaMathlibExt.stirling_edgeworth_expansion 2 (Set.Icc (1 / 2) 2)
    isCompact_Icc fun _ hθ => lt_of_lt_of_le (by norm_num) hθ.1
  refine ⟨H, fun ε hε => (hH ε hε).mono fun n hn θ hθ k hk => ?_⟩
  have e : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
  have h := hn θ hθ k hk
  rw [e] at h
  simpa only [Real.rpow_eq_pow] using h

/-- For uniformly random permutations (`θ = 1`) the Ewens point mass is `s(n, k) / n!`, the
proportion of permutations of `n` elements with exactly `k` cycles, and the expansion holds for
it with the correction functions `x ↦ H_j(x, 1)`. -/
theorem stirlingFirst_div_factorial_expansion (r : ℕ) :
    ∃ H : ℕ → ℝ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc 1 n,
      Real.rpow (Real.log n) (((r : ℝ) + 1) / 2) *
          |(Nat.stirlingFirst n k : ℝ) / n.factorial -
            Real.exp (-((((k : ℝ) - Real.log n) / Real.sqrt (Real.log n)) ^ 2 / 2)) /
              Real.sqrt (2 * Real.pi * Real.log n) *
              ∑ j ∈ Finset.range (r + 1),
                H j (((k : ℝ) - Real.log n) / Real.sqrt (Real.log n)) /
                  Real.rpow (Real.log n) ((j : ℝ) / 2)| < ε := by
  obtain ⟨H, hH⟩ := MetaMathlibExt.stirling_edgeworth_expansion r {1} isCompact_singleton
    (by simp)
  refine ⟨fun j x => H j x 1, fun ε hε => (hH ε hε).mono fun n hn k hk => ?_⟩
  have hprod : ∏ i ∈ Finset.range n, ((1 : ℝ) + i) = n.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  have h := hn 1 (Set.mem_singleton 1) k hk
  rw [hprod] at h
  simpa only [one_pow, one_mul, mul_one] using h

end MathlibExtTest.Probability.StirlingEdgeworthExpansion
