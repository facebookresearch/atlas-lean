/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.Statistics.NeymanPearsonExactSize

/-!
# Exact-size most powerful test for generic hypergeometric laws

For two fully specified hypergeometric laws `H₀ = hypergeometricReal N K₀ m` and
`H₁ = hypergeometricReal N K₁ m` on `{0, …, m}` and any level `α ∈ (0,1)`, instantiating the
finite exact-size Neyman–Pearson construction (`exists_exact_size_most_powerful_finite`) gives
a threshold `k ≥ 0`, a tie value `γ ∈ [0,1]` and a `[0,1]`-valued test with the
Neyman–Pearson shape, exact null size `α`, and power at least that of every test of null size
at most `α`. The parameters range over the whole domain `K₀, K₁ ≤ N`, `m ≤ N` on which both
laws are normalized, including the boundary draw counts `m = 0` (the one-point support `{0}`)
and `m = N` (point masses at `K₀` and `K₁`).

This is a generic simple-vs-simple hypergeometric consumer. The null masses coincide in shape
with the Fisher conditional law of a 2×2 table given its margins
(`cond_measureReal_eq_hypergeometricReal`), but varying the margin parameter (`K₀ ≠ K₁`)
changes a fixed margin, so the two laws are not claimed to be two hypotheses inside one Fisher
conditional model, and no derivation from the conditional theorem is claimed. The
unconditional randomized-trial (product-binomial) model is a different probability law and is
not covered.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Tests

/-- Normalization of the hypergeometric masses over `Fin (m+1)`, rewritten from
`sum_hypergeometricReal` (a `Finset.range` sum) via `Fin.sum_univ_eq_sum_range`. -/
private lemma sum_hypergeometricReal_fin (N K m : ℕ) (hK : K ≤ N) (hm : m ≤ N) :
    ∑ j : Fin (m + 1), ProbabilityTheory.hypergeometricReal N K m (j.val : ℕ) = 1 := by
  have h := ProbabilityTheory.sum_hypergeometricReal (N := N) (K := K) (n := m) hK hm
  rw [Fin.sum_univ_eq_sum_range]
  exact h

/-- **Exact-size most powerful test for a hypergeometric null and hypergeometric weights.** For
`K₀, m ≤ N` (including `m = 0` and `m = N`), any `K₁ : ℕ`, and any level `α ∈ (0, 1)`, let
`H₀ = hypergeometricReal N K₀ m` be the hypergeometric null probability law on `{0, …, m}` and let
`H₁ j = hypergeometricReal N K₁ m j = (K₁.choose j * (N - K₁).choose (m - j) : ℝ) / N.choose m`
(using truncated natural subtraction when `K₁ > N`, giving a nonnegative weight function that is a
hypergeometric probability law when `K₁ ≤ N`). Then there are a threshold `k ≥ 0`, a tie value
`γ ∈ [0, 1]` and a `[0, 1]`-valued test with the Neyman–Pearson shape, exact null size `α`, and
`H₁`-weighted rejection sum (power when `K₁ ≤ N`) at least that of every test of null size at most
`α`. Generic consumer: `H₀` and `H₁` are not claimed to live inside one Fisher conditional model.
-/
theorem hypergeometric_exact_size_most_powerful (N K₀ K₁ m : ℕ)
    (hK₀ : K₀ ≤ N) (hm : m ≤ N)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∃ γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ φstar : Fin (m + 1) → Set.Icc (0 : ℝ) 1,
        (∀ j, k * ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) <
            ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) → (φstar j).val = 1) ∧
        (∀ j, ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) <
            k * ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) → (φstar j).val = 0) ∧
        (∀ j, ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) =
            k * ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) → (φstar j).val = γ) ∧
        ∑ j, (φstar j).val * ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) = α ∧
        ∀ φ : Fin (m + 1) → Set.Icc (0 : ℝ) 1,
          ∑ j, (φ j).val * ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) ≤ α →
            ∑ j, (φ j).val * ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) ≤
              ∑ j, (φstar j).val * ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) := by
  have hp_nonneg : ∀ j : Fin (m + 1),
      0 ≤ ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) :=
    fun j => ProbabilityTheory.hypergeometricReal_nonneg _ _ _ _
  have hq_nonneg : ∀ j : Fin (m + 1),
      0 ≤ ProbabilityTheory.hypergeometricReal N K₁ m (j.val : ℕ) :=
    fun j => ProbabilityTheory.hypergeometricReal_nonneg _ _ _ _
  have hp_sum : ∑ j : Fin (m + 1),
      ProbabilityTheory.hypergeometricReal N K₀ m (j.val : ℕ) = 1 :=
    sum_hypergeometricReal_fin N K₀ m hK₀ hm
  exact MathlibExt.Probability.Statistics.NeymanPearson.exists_exact_size_most_powerful_finite
    _ _ hp_nonneg hq_nonneg hp_sum α hα0 hα1

end MathlibExt.Probability.Statistics.Tests
