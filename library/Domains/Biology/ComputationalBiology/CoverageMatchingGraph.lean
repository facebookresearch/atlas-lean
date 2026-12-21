/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial

/-!
# Edge weights of the coverage matching graph

To assemble the haplotype fragments of an aneuploid region, a coverage matching graph has a vertex
for each allele of each SNP, and for two SNPs `sᵢ` and `sⱼ` in different fragments four edges
`(sᵢˣ, sⱼʸ)`, one for each pair of alleles `x, y ∈ {a, b}`. Their weights come from the read
coverages of the four alleles: with the coverage proportions `pᵢˣ` of `sᵢ` and `p(sⱼʸ)` of `sⱼ`,
the edge `(sᵢˣ, sⱼʸ)` has the weight `-1 / (p(sⱼʸ) log pᵢˣ) - 1 / (pᵢˣ log p(sⱼʸ))`. The four
weights are normalized to sum to one, and the edges are kept only when the weight supporting the
relative phase `aa|bb` and the weight supporting `ab|ba` are far enough apart. Alleles are
`Fin 2`, with `a = 0` and `b = 1`.

## Main definitions and results

* `edgeWeights τ cᵢ cⱼ`: the normalized weights of the four edges between `sᵢ` and `sⱼ`, given the
  allele coverages `cᵢ cⱼ : Fin 2 → ℕ`, when the edges are retained at the threshold `τ`, and
  `none` when they are removed.
* `edgeWeights_spec`: for positive coverages of `sᵢ`, the logarithm of the probability that a
  binomial law with `c(sⱼ)` trials and success probability `pᵢᵃ` gives `c(sⱼᵃ)` is the
  log-likelihood `c(sⱼᵃ) log pᵢᵃ + c(sⱼᵇ) log pᵢᵇ` plus the logarithm of the binomial coefficient;
  and for positive coverages of both SNPs the retained weights sum to one.

## References

* W. Pan, D. Gong, D. Sun and H. Luo, "HiCancer: accurate and complete cancer genome phasing with
  Hi-C reads", *Scientific Reports* 11 (2021), 6609, Methods, "Step3: post-phasing processing",
  "Assembly of haplotype fragments and gap filling". https://doi.org/10.1038/s41598-021-86104-6
-/

namespace Domains.Biology.ComputationalBiology.CoverageMatchingGraph

open ProbabilityTheory
open scoped unitInterval

/-- **Binomial coverage-matching weights for phasing aneuploid regions** (Pan, Gong, Sun and Luo
2021, Methods, "Assembly of haplotype fragments and gap filling"). Let `cᵢ cⱼ : Fin 2 → ℕ` be the
read coverages of the alleles `a = 0` and `b = 1` of SNPs `sᵢ` and `sⱼ` in different haplotype
fragments, with the coverage proportions `pᵢˣ = cᵢ x / (cᵢ a + cᵢ b)` of `sᵢ`, so that
`pᵢᵇ = 1 - pᵢᵃ` when `cᵢ a + cᵢ b ≠ 0`, and `p(sⱼʸ) = cⱼ y / c(sⱼ)` of `sⱼ`, where
`c(sⱼ) = cⱼ a + cⱼ b`. The edge
`(sᵢˣ, sⱼʸ)` has the component `wᵢ(sᵢˣ, sⱼʸ) = -1 / (p(sⱼʸ) log pᵢˣ)` and the symmetric component
with the roles of `sᵢ` and `sⱼ` exchanged, `wⱼ(sᵢˣ, sⱼʸ) = -1 / (p(sᵢˣ) log pⱼʸ)`, where
`p(sᵢˣ) = pᵢˣ` and `pⱼʸ = p(sⱼʸ)`, and its weight is `w = wᵢ + wⱼ`. For `x = y` these are the edges
of the relative phase `aa|bb`, with `wᵢ(sᵢᵃ, sⱼᵃ) = -1 / (p(sⱼᵃ) log pᵢᵃ)` and
`wᵢ(sᵢᵇ, sⱼᵇ) = -1 / (p(sⱼᵇ) log pᵢᵇ)`, and for `x ≠ y` the cross edges of `ab|ba`. The four
weights are normalized to sum to `1`, `v = w / ∑ w`. With `W_cis = v(sᵢᵃ, sⱼᵃ) + v(sᵢᵇ, sⱼᵇ)` and
`W_trans = v(sᵢᵃ, sⱼᵇ) + v(sᵢᵇ, sⱼᵃ)`, the edges between `sᵢ` and `sⱼ` are retained if and only if
`min(W_cis, W_trans) / max(W_cis, W_trans)` is at most the threshold `τ`: the value is `some v`
then and `none` otherwise.

`Real.log 0 = Real.log 1 = 0` and Lean's convention `x / 0 = 0` make the component
`wᵢ(sᵢˣ, sⱼʸ)` `0` when `pᵢˣ` is `0` or `1` or `p(sⱼʸ) = 0`, and likewise `wⱼ(sᵢˣ, sⱼʸ)` when
`p(sⱼʸ)` is `0` or `1` or `pᵢˣ = 0`; the normalized weights are `0` when all four weights are
`0`. -/
@[expose] public noncomputable def edgeWeights (τ : ℝ) (cᵢ cⱼ : Fin 2 → ℕ) :
    Option (Fin 2 → Fin 2 → ℝ) :=
  let pᵢ : Fin 2 → ℝ := fun x ↦ cᵢ x / (cᵢ 0 + cᵢ 1)
  let pⱼ : Fin 2 → ℝ := fun y ↦ cⱼ y / (cⱼ 0 + cⱼ 1)
  let w : Fin 2 → Fin 2 → ℝ := fun x y ↦
    -1 / (pⱼ y * Real.log (pᵢ x)) + -1 / (pᵢ x * Real.log (pⱼ y))
  let v : Fin 2 → Fin 2 → ℝ := fun x y ↦ w x y / ∑ x', ∑ y', w x' y'
  let cis := v 0 0 + v 1 1
  let trans := v 0 1 + v 1 0
  if min cis trans / max cis trans ≤ τ then some v else none

/-- A coverage proportion of an allele of a SNP whose two alleles both have positive coverage lies
strictly between `0` and `1`. -/
private lemma proportion_mem_Ioo {c : Fin 2 → ℕ} (hc : ∀ x, 0 < c x) (x : Fin 2) :
    (c x : ℝ) / (c 0 + c 1) ∈ Set.Ioo 0 1 := by
  have h0 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
  have h1 : (0 : ℝ) < c 1 := by exact_mod_cast hc 1
  refine ⟨div_pos (by exact_mod_cast hc x) (by positivity), (div_lt_one (by positivity)).2 ?_⟩
  fin_cases x <;> simp [hc]

/-- Positive weights divided by their total sum to one. -/
private lemma sum_div_sum_eq_one {w : Fin 2 → Fin 2 → ℝ} (hw : ∀ x y, 0 < w x y) :
    ∑ x, ∑ y, w x y / ∑ x', ∑ y', w x' y' = 1 := by
  simp_rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun x _ ↦ Finset.sum_pos (fun y _ ↦ hw x y)
    Finset.univ_nonempty) Finset.univ_nonempty).ne'

/-- **Binomial log-likelihood and normalization of the coverage-matching weights** (Pan, Gong, Sun
and Luo 2021, Methods, "Assembly of haplotype fragments and gap filling"). Let `cᵢ cⱼ : Fin 2 → ℕ`
be the coverages of the alleles `a = 0` and `b = 1` of SNPs `sᵢ` and `sⱼ`, with
`pᵢˣ = cᵢ x / (cᵢ a + cᵢ b)`, and suppose that both alleles of `sᵢ` have positive coverage. Then:

1. under the relative phase `aa|bb`, in which `c(sⱼᵃ)` is binomial with `N = c(sⱼ)` trials and
   success probability `pᵢᵃ`, the logarithm of the probability of the observed coverage `c(sⱼᵃ)`
   is the log-likelihood `ℓ(aa|bb) = c(sⱼᵃ) log pᵢᵃ + c(sⱼᵇ) log pᵢᵇ` plus `log (N choose c(sⱼᵃ))`,
   which does not depend on the proportions: for every `p ∈ [0, 1]` with `p = pᵢᵃ`,
   `log (Bin(N, p) {c(sⱼᵃ)}) = log (N choose c(sⱼᵃ)) + ℓ(aa|bb)`;
2. if both alleles of `sⱼ` also have positive coverage, then for every threshold `τ`, the
   normalized weights `v` of the edges between `sᵢ` and `sⱼ`, when they are retained
   (`edgeWeights τ cᵢ cⱼ = some v`), sum to `1`. -/
public theorem edgeWeights_spec (cᵢ cⱼ : Fin 2 → ℕ) (hᵢ : ∀ x, 0 < cᵢ x) :
    (∀ p : I, (p : ℝ) = cᵢ 0 / (cᵢ 0 + cᵢ 1) →
      Real.log (Bin(cⱼ 0 + cⱼ 1, p).real {cⱼ 0}) =
        Real.log ((cⱼ 0 + cⱼ 1).choose (cⱼ 0)) +
          (cⱼ 0 * Real.log (cᵢ 0 / (cᵢ 0 + cᵢ 1)) + cⱼ 1 * Real.log (cᵢ 1 / (cᵢ 0 + cᵢ 1)))) ∧
      ((∀ y, 0 < cⱼ y) → ∀ (τ : ℝ) (v : Fin 2 → Fin 2 → ℝ),
        edgeWeights τ cᵢ cⱼ = some v → ∑ x, ∑ y, v x y = 1) := by
  have hpᵢ := proportion_mem_Ioo hᵢ
  refine ⟨fun p hp ↦ ?_, fun hⱼ τ v hv ↦ ?_⟩
  · have h1p : 1 - (p : ℝ) = cᵢ 1 / (cᵢ 0 + cᵢ 1) := by
      have : (cᵢ 0 + cᵢ 1 : ℝ) ≠ 0 := by have := hᵢ 0; positivity
      rw [hp]
      field_simp
      ring
    have hC : ((cⱼ 0 + cⱼ 1).choose (cⱼ 0) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h0 := (pow_pos (hpᵢ 0).1 (cⱼ 0)).ne'
    rw [binomial_real_singleton, Nat.add_sub_cancel_left, h1p, ← hp,
      Real.log_mul (mul_ne_zero hC (hp ▸ h0)) (pow_pos (hpᵢ 1).1 _).ne',
      Real.log_mul hC (hp ▸ h0), Real.log_pow, Real.log_pow, hp]
    ring
  · have hpⱼ := proportion_mem_Ioo hⱼ
    -- Every weight is positive: both of its components are.
    have hw : ∀ x y : Fin 2,
        0 < -1 / ((cⱼ y : ℝ) / (cⱼ 0 + cⱼ 1) * Real.log ((cᵢ x : ℝ) / (cᵢ 0 + cᵢ 1))) +
          -1 / ((cᵢ x : ℝ) / (cᵢ 0 + cᵢ 1) * Real.log ((cⱼ y : ℝ) / (cⱼ 0 + cⱼ 1))) := by
      intro x y
      have hi := Real.log_neg (hpᵢ x).1 (hpᵢ x).2
      have hj := Real.log_neg (hpⱼ y).1 (hpⱼ y).2
      have := (hpᵢ x).1
      have := (hpⱼ y).1
      exact add_pos (div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by assumption) hi))
        (div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by assumption) hj))
    simp only [edgeWeights] at hv
    split_ifs at hv
    rw [← Option.some.inj hv]
    exact sum_div_sum_eq_one hw

end Domains.Biology.ComputationalBiology.CoverageMatchingGraph
