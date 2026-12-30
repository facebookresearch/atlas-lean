/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationStructure.LiStephens
public import MathlibExt.Probability.FiniteProbability

/-!
# The diploid Li–Stephens copying prior

The two chromosomes of a diploid individual copy templates from the same reference panel as two
independent Li–Stephens chains. The hidden state is the ordered pair of templates.
-/

@[expose] public section

namespace Cslib.Bioinformatics.PopulationStructure.LiStephens

open Finset MathlibExt.Probability.FiniteProbability

/-- **Diploid Li–Stephens copying prior.** Fix $K \ge 1$ reference haplotypes and a switch
probability $\rho \in [0, 1]$. At each site the state is an ordered pair in $I^2$, where
$I = \{1, \dots, K\}$ (`Fin K`); each coordinate names the template copied by one chromosome, and
the same template may occur twice. The joint prior of two independent copies of the hidden chain of
the haploid model `hmm` is the pair $(\pi, P_\rho)$ of an initial distribution on $I^2$ and a
stochastic matrix on $I^2$, where for $i, j, a, b \in I$
$$\pi(i, j) = \frac{1}{K^2}, \qquad
P_\rho((i, j), (a, b)) = \tau_\rho(i, a)\, \tau_\rho(j, b),$$
and $\tau_\rho(i, a) = (1 - \rho) \mathbf{1}_{i = a} + \rho / K$ is the haploid copying transition
`trans`. The distribution $\pi$ and each row of $P_\rho$ have nonnegative weights of total mass one,
with no multiplicity factor for distinct templates.

The hidden chain does not depend on the alleles or on the mismatch probability of `hmm`, which are
set to `Bool` and `0` here.

Sources: Y. Li, C. J. Willer, J. Ding, P. Scheet and G. R. Abecasis, *MaCH: Using Sequence and
Genotype Data to Estimate Haplotypes and Unobserved Genotypes*, Genetic Epidemiology 34 (2010),
816–834, Appendix, "Hidden Markov Model" and "Parameter Estimation" (ordered templates, uniform
initial choice and transition table, with the same crossover parameter at each interval here);
S. R. Browning and B. L. Browning, *Rapid and Accurate Haplotype Phasing and Missing-Data Inference
for Whole-Genome Association Studies By Use of Localized Haplotype Clustering*, American Journal of
Human Genetics 81 (2007), 1084–1097, "The Induced HMM", last two paragraphs (ordered-pair product
convention for a cluster model). -/
noncomputable def diploidPrior {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    { prior : (Fin K × Fin K → ℝ) × (Fin K × Fin K → Fin K × Fin K → ℝ) //
      let (π, P) := prior
      (∀ i j, π (i, j) = 1 / (K : ℝ) ^ 2) ∧
      (∀ i j a b, P (i, j) (a, b) = trans ρ i a * trans ρ j b) ∧
      (∀ z, 0 ≤ π z) ∧ prob π univ = 1 ∧
      (∀ z w, 0 ≤ P z w) ∧ ∀ z, prob (P z) univ = 1 } :=
  let chain := hmm (A := Bool) K ρ 0
  ⟨(fun z => chain.init z.1 * chain.init z.2,
      fun z w => chain.trans z.1 w.1 * chain.trans z.2 w.2), by
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hK)
    have htrans (i a : Fin K) : 0 ≤ trans ρ i a :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hρ.2) (by split_ifs <;> norm_num))
        (div_nonneg hρ.1 K.cast_nonneg)
    refine ⟨fun i j => ?_, fun i j a b => rfl, fun z => ?_, ?_, fun z w => ?_, fun z => ?_⟩
    · change 1 / (K : ℝ) * (1 / K) = 1 / (K : ℝ) ^ 2
      rw [one_div_mul_one_div, sq]
    · exact mul_nonneg (one_div_nonneg.2 K.cast_nonneg) (one_div_nonneg.2 K.cast_nonneg)
    · rw [← univ_product_univ, prob_prod, prob, init_sum hK0, one_mul]
    · exact mul_nonneg (htrans _ _) (htrans _ _)
    · rw [← univ_product_univ, prob_prod, prob, prob]
      exact (congrArg₂ _ (trans_row_sum hK0 ρ z.1) (trans_row_sum hK0 ρ z.2)).trans (one_mul 1)⟩

end Cslib.Bioinformatics.PopulationStructure.LiStephens
