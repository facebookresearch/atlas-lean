/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# Imputed dosage from diploid genotype probabilities

At an untyped biallelic marker, posterior probabilities `p 0`, `p 1` and `p 2` of zero, one and
two copies of a specified allele give the imputed dosage, the posterior expectation of the allele
count. `imputedDosage_eq_and_mem_Icc`: the imputed dosage equals `p 1 + 2 * p 2` and lies between
`0` and `2`.
-/

public section

namespace Domains.Biology.PopulationStructure.ImputedDosage

open MathlibExt.Probability.FiniteProbability

/-- **Imputed dosage from diploid genotype probabilities.** At an untyped biallelic marker let
$p_g$ be the posterior probability of $g$ copies of a specified allele, for $g \in \{0, 1, 2\}$,
so that the $p_g$ are nonnegative real numbers with $p_0 + p_1 + p_2 = 1$. The imputed dosage,
the posterior expectation of this count, satisfies

$$0 \le \sum_{g=0}^{2} g\,p_g = p_1 + 2p_2 \le 2.$$

Source: as stated on the repository page `graph/roadmap/Biology/population-structure/`
`li-stephens-haplotype-copying-model/imputed-diploid-dosage.md`, which credits
[C. Palmer and I. Pe’er, *Bias Characterization in Probabilistic Genotype Data and Improved
Signal Detection with Multiple Imputation* (Introduction, expected allele count; Methods,
“Standard Analysis Methods”, first paragraph, dosage formula and range)][palmer2016bias]
(not read; unverified). -/
theorem imputedDosage_eq_and_mem_Icc (p : Fin 3 → ℝ) (hp0 : ∀ g, 0 ≤ p g)
    (hp : ∑ g, p g = 1) :
    expectation p (fun g => ((g : ℕ) : ℝ)) = p 1 + 2 * p 2 ∧
      0 ≤ expectation p (fun g => ((g : ℕ) : ℝ)) ∧
        expectation p (fun g => ((g : ℕ) : ℝ)) ≤ 2 := by
  refine ⟨?_, Finset.sum_nonneg fun g _ => mul_nonneg (hp0 g) (Nat.cast_nonneg _), ?_⟩
  · simp only [expectation, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  · -- Each count is at most `2`, and the expectation of the constant `2` is `2`.
    calc expectation p (fun g => ((g : ℕ) : ℝ)) ≤ expectation p (fun _ => (2 : ℝ)) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (show ((g : ℕ) : ℝ) ≤ 2 by exact_mod_cast Nat.le_of_lt_succ g.isLt) (hp0 g)
      _ = 2 := expectation_const hp 2

end Domains.Biology.PopulationStructure.ImputedDosage
