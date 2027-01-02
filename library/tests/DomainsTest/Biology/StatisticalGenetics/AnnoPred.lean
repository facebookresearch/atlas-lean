/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AnnoPred

/-!
# Tests for the annotation-informed spike-and-slab priors

Two SNPs carry one category, the whole genome, with coefficient estimate $\hat\tau = 1$. With
$p_0 = 1/2$ and $\hat H^2 = 1$, the annotation-scaled prior of each SNP has variance $1/2$, the
two variances add up to $\hat H^2 = 1$, and the prior is the point-normal prior
$\frac12 \mathcal N(0, 1) + \frac12 \delta_0$. With also $H_0^2 = 1$, the annotation-class prior has
causal proportion $1/2$ and slab variance $V = 1$, and the one class, both SNPs, has expected
heritability $1$. With a second category $\{0\}$ of coefficient $1$ and $\hat H^2 = 3$, the
annotation-scaled prior gives the two SNPs the unequal variances $2$ and $1$.
-/

namespace DomainsTest.Biology.StatisticalGenetics.AnnoPred

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.AnnoPred
open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore

/- One category, the whole genome of two SNPs. -/
private def wholeGenome : Fin 1 → Finset (Fin 2) := fun _ => Finset.univ

private noncomputable def tauPos :
    {τ : Fin 1 → ℝ // 0 < ∑ k, ∑ j with k ∈ wholeGenome j, τ j} :=
  ⟨fun _ => 1, by simp [wholeGenome]⟩

private noncomputable def half : Set.Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def one : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩

private theorem hσ : ∀ i, 0 ≤ ((one : ℝ) / (∑ k, ∑ j with k ∈ wholeGenome j, tauPos.1 j)) *
    ∑ j with i ∈ wholeGenome j, tauPos.1 j := by
  intro i
  simp [wholeGenome, tauPos, one]

/- Each SNP has prior variance `1 / 2`. -/
example (i : Fin 2) :
    Var[id; (annotationScaledPrior wholeGenome tauPos half one hσ i : Measure ℝ)] = 1 / 2 := by
  rw [(annotationScaledPrior_spec wholeGenome tauPos half one hσ).2.2.1 i]
  simp [wholeGenome, tauPos, one]

/- The prior variances add up to the heritability estimate `1`. -/
example :
    ∑ i, Var[id; (annotationScaledPrior wholeGenome tauPos half one hσ i : Measure ℝ)] = 1 :=
  (annotationScaledPrior_spec wholeGenome tauPos half one hσ).2.2.2.1

/- With only the whole-genome category, the prior is `½ N(0, 1) + ½ δ₀`. -/
example (i : Fin 2) :
    (annotationScaledPrior wholeGenome tauPos half one hσ i : Measure ℝ) =
      ENNReal.ofReal (1 / 2) • gaussianReal 0 1 + ENNReal.ofReal (1 / 2) • Measure.dirac 0 := by
  rw [(annotationScaledPrior_spec wholeGenome tauPos half one hσ).2.2.2.2 0 rfl
    (fun j hj => absurd (Subsingleton.elim j 0) hj) i]
  norm_num [half, one]

private noncomputable def tauNe :
    {τ : Fin 1 → ℝ // ∑ k, ∑ j with k ∈ wholeGenome j, τ j ≠ 0} :=
  ⟨fun _ => 1, by simp [wholeGenome]⟩

private theorem hp : ∀ i, ((half : ℝ) * 2 *
    (catH2 (fun k => ∑ j with k ∈ wholeGenome j, tauNe.1 j)
        (fun k j => if k ∈ wholeGenome j then (1 : ℝ) else 0)
        (fun j => if i ∈ wholeGenome j then 1 else 0) /
      (∑ k, ∑ j with k ∈ wholeGenome j, tauNe.1 j) * 1) /
    (catSize (fun k j => if k ∈ wholeGenome j then (1 : ℝ) else 0)
        (fun j => if i ∈ wholeGenome j then 1 else 0) * (one : ℝ))) ∈ Set.Icc 0 1 := by
  intro i
  simp [catH2, catSize, wholeGenome, tauNe, half, one]
  norm_num

/- With only the whole-genome category and `H₀² = Ĥ² = 1`, the causal proportion is `p₀ = 1/2`. -/
example (i : Fin 2) :
    (annotationClassPrior wholeGenome tauNe half 1 one hp i : Measure ℝ) =
      ENNReal.ofReal (1 / 2) • gaussianReal 0 1 + ENNReal.ofReal (1 - 1 / 2) • Measure.dirac 0 := by
  rw [((annotationClassPrior_spec wholeGenome tauNe half 1 one hp).2.2.2 0 rfl
    (fun j hj => absurd (Subsingleton.elim j 0) hj) i).2]
  norm_num [half, one]

/- The expected heritability of the class of SNP `i`, here both SNPs, is `Ĥ² = 1`. -/
example (i : Fin 2) :
    ∑ k with (fun j => if k ∈ wholeGenome j then (1 : ℝ) else 0) =
        (fun j => if i ∈ wholeGenome j then 1 else 0),
      ∫ x, x ^ 2 ∂(annotationClassPrior wholeGenome tauNe half 1 one hp k : Measure ℝ) = 1 := by
  have h := annotationClassPrior_spec wholeGenome tauNe half 1 one hp
  refine ((h.2.1 i).trans (h.2.2.1 i)).trans ?_
  simp [catH2, wholeGenome, tauNe]

/- Two categories: the whole genome and `{0}`, both with coefficient estimate `1`. -/
private def twoCategories : Fin 2 → Finset (Fin 2) := ![Finset.univ, {0}]

/- The per-SNP estimates are `2` for SNP `0` and `1` for SNP `1`; their total is `3`. -/
private theorem perSnp0 : ∑ j with (0 : Fin 2) ∈ twoCategories j, (fun _ => (1 : ℝ)) j = 2 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  norm_num [twoCategories]

private theorem perSnp1 : ∑ j with (1 : Fin 2) ∈ twoCategories j, (fun _ => (1 : ℝ)) j = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  norm_num [twoCategories]

private theorem total3 :
    ∑ k, ∑ j with k ∈ twoCategories j, (fun _ => (1 : ℝ)) j = 3 := by
  rw [Fin.sum_univ_two, perSnp0, perSnp1]
  norm_num

private noncomputable def tauTwo :
    {τ : Fin 2 → ℝ // 0 < ∑ k, ∑ j with k ∈ twoCategories j, τ j} :=
  ⟨fun _ => 1, by rw [total3]; norm_num⟩

private noncomputable def three : Set.Ioi (0 : ℝ) := ⟨3, by norm_num⟩

private theorem hσTwo : ∀ i, 0 ≤ ((three : ℝ) /
    (∑ k, ∑ j with k ∈ twoCategories j, tauTwo.1 j)) *
    ∑ j with i ∈ twoCategories j, tauTwo.1 j := by
  intro i
  change 0 ≤ (3 : ℝ) / (∑ k, ∑ j with k ∈ twoCategories j, (fun _ => (1 : ℝ)) j) *
    ∑ j with i ∈ twoCategories j, (fun _ => (1 : ℝ)) j
  rw [total3]
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, perSnp0]; norm_num
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, perSnp1]; norm_num

/- SNP `0`, in both categories, has prior variance `2`. -/
example :
    Var[id; (annotationScaledPrior twoCategories tauTwo half three hσTwo 0 : Measure ℝ)] = 2 := by
  rw [(annotationScaledPrior_spec twoCategories tauTwo half three hσTwo).2.2.1 0]
  change (3 : ℝ) / (∑ k, ∑ j with k ∈ twoCategories j, (fun _ => (1 : ℝ)) j) *
    ∑ j with (0 : Fin 2) ∈ twoCategories j, (fun _ => (1 : ℝ)) j = 2
  rw [total3, perSnp0]
  norm_num

/- SNP `1`, only in the whole genome, has prior variance `1`. -/
example :
    Var[id; (annotationScaledPrior twoCategories tauTwo half three hσTwo 1 : Measure ℝ)] = 1 := by
  rw [(annotationScaledPrior_spec twoCategories tauTwo half three hσTwo).2.2.1 1]
  change (3 : ℝ) / (∑ k, ∑ j with k ∈ twoCategories j, (fun _ => (1 : ℝ)) j) *
    ∑ j with (1 : Fin 2) ∈ twoCategories j, (fun _ => (1 : ℝ)) j = 1
  rw [total3, perSnp1]
  norm_num

end DomainsTest.Biology.StatisticalGenetics.AnnoPred
