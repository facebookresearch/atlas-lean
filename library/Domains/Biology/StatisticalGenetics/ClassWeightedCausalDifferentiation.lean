/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LocalAncestryHeritability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Causal-variant `F_ST` as a heritability-weighted average over variant classes

In the additive model of a two-way admixed population of
`Domains.Biology.StatisticalGenetics.LocalAncestryHeritability`, the causal-variant
differentiation `F_STC = ∑ₛ (βₛ² / h²) (p_{s,1} - p_{s,0})² / Var(gₛ)` is a weighted average of
per-SNP ratios with weights `βₛ² / h²`, where `h² = ∑ₛ βₛ²`. Partition the SNPs into classes
(for example rare and common variants) by a map `cls`. Each class `c` has its heritability
`h_c² = ∑_{cls s = c} βₛ²` and its class-specific differentiation
`F_ST^c = ∑_{cls s = c} (βₛ² / h_c²) (p_{s,1} - p_{s,0})² / Var(gₛ)`.

## Main results

- `causalDifferentiation_class_average`: `h² = ∑_c h_c²` and
  `F_STC = ∑_c (h_c² / h²) F_ST^c`; under the hypotheses of the exact local-ancestry heritability
  identity, `h_γ² = 2 θ (1 - θ) h² ∑_c (h_c² / h²) F_ST^c`; and the source's approximation of
  `F_ST^c` by the class average of the per-SNP ratios, written as the substitution it is.

## References

- N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
  characterize the heritability of complex traits", Nature Genetics 46 (2014), 1356–1362,
  Online Methods, equations (8)–(15), https://doi.org/10.1038/ng.3139.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.ClassWeightedCausalDifferentiation

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.LocalAncestryHeritabilityWanted

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {N : ℕ}

/-- The heritability `h_c² = ∑_{cls s = c} βₛ²` of the class `c` of SNPs under the class map `cls`:
the sum of the squared per-SNP coefficients `βₛ` over the SNPs `s` with `cls s = c`.

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), 1356–1362, Online
Methods, equation (14), https://doi.org/10.1038/ng.3139. -/
def classHeritability (cls : Fin N → ι) (β : Fin N → ℝ) (c : ι) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => cls s = c), β s ^ 2

/-- The class-specific differentiation
`F_ST^c = ∑_{cls s = c} (βₛ² / h_c²) (p_{s,1} - p_{s,0})² / Var(gₛ)` of the class `c`, with
`h_c² = classHeritability cls β c`, ancestral allele frequencies `p s 0`, `p s 1` and the genotype
variance `Var(gₛ)` under `μ`. Division is total: when all effects in the class vanish, it is zero.

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), 1356–1362, Online
Methods, equations (14) and (15), https://doi.org/10.1038/ng.3139. -/
noncomputable def classDifferentiation (μ : Measure Ω) (g : Fin N → Ω → ℝ)
    (p : Fin N → Fin 2 → unitInterval) (β : Fin N → ℝ) (cls : Fin N → ι) (c : ι) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => cls s = c),
    (β s ^ 2 / classHeritability cls β c) *
      (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)

/-- The class average `E_{s ∈ c}[(p_{s,1} - p_{s,0})² / Var(gₛ)]` of the per-SNP ratios over the
`N_c` SNPs `s` with `cls s = c`: their sum divided by `N_c` (zero for an empty class).

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), 1356–1362, Online
Methods, equations (11)–(13), https://doi.org/10.1038/ng.3139. -/
noncomputable def classAverageDifferentiation (μ : Measure Ω) (g : Fin N → Ω → ℝ)
    (p : Fin N → Fin 2 → unitInterval) (cls : Fin N → ι) (c : ι) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s => cls s = c),
      ((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ) /
    ((Finset.univ.filter (fun s => cls s = c)).card : ℝ)

private lemma snpHeritability_eq_sum [Fintype ι] (cls : Fin N → ι) (β : Fin N → ℝ) :
    snpHeritability β = ∑ c, classHeritability cls β c := by
  unfold snpHeritability classHeritability
  exact (Finset.sum_fiberwise Finset.univ cls (fun s => β s ^ 2)).symm

private lemma sq_eq_zero_of_classHeritability_eq_zero (cls : Fin N → ι) (β : Fin N → ℝ)
    {s : Fin N} (h0 : classHeritability cls β (cls s) = 0) : β s ^ 2 = 0 := by
  have hle : β s ^ 2 ≤ classHeritability cls β (cls s) :=
    Finset.single_le_sum (f := fun t => β t ^ 2) (fun t _ => sq_nonneg (β t))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩)
  exact le_antisymm (h0 ▸ hle) (sq_nonneg _)

private lemma causalDifferentiation_eq_sum [Fintype ι] (μ : Measure Ω) (g : Fin N → Ω → ℝ)
    (p : Fin N → Fin 2 → unitInterval) (β : Fin N → ℝ) (cls : Fin N → ι) :
    causalDifferentiation μ g p β =
      ∑ c, (classHeritability cls β c / snpHeritability β) *
        classDifferentiation μ g p β cls c := by
  unfold causalDifferentiation
  rw [← Finset.sum_fiberwise Finset.univ cls]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold classDifferentiation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcs : cls s = c := (Finset.mem_filter.mp hs).2
  subst hcs
  by_cases h0 : classHeritability cls β (cls s) = 0
  · have hb : β s ^ 2 = 0 := sq_eq_zero_of_classHeritability_eq_zero cls β h0
    simp [hb]
  · field_simp

private lemma classDifferentiation_eq_div (μ : Measure Ω) (g : Fin N → Ω → ℝ)
    (p : Fin N → Fin 2 → unitInterval) (β : Fin N → ℝ) (cls : Fin N → ι) (c : ι) :
    classDifferentiation μ g p β cls c =
      (∑ s ∈ Finset.univ.filter (fun s => cls s = c),
          β s ^ 2 * (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)) /
        classHeritability cls β c := by
  unfold classDifferentiation
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Causal-variant `F_ST` as a heritability-weighted average over variant classes.** Let
`β : Fin N → ℝ` be the per-SNP coefficients of the standardized additive model, `h² = ∑ₛ βₛ²`
(`snpHeritability`), and `F_STC` the causal-variant differentiation
(`causalDifferentiation μ g p β`) for genotypes `g`, ancestral allele frequencies `p` and a
measure `μ`. Partition the SNPs into classes by a map `cls` to a finite type, and for each class
`c` let `h_c²` be its heritability (`classHeritability`), `F_ST^c` its class-specific
differentiation (`classDifferentiation`), `N_c` its number of SNPs and `E_c` the class average of
the per-SNP ratios `(p_{s,1} - p_{s,0})² / Var(gₛ)` (`classAverageDifferentiation`). Then:

* `h² = ∑_c h_c²`;
* `F_STC = ∑_c (h_c² / h²) F_ST^c`;
* (exact identity) in the two-way admixture model of `ancestryHeritability_eq`, with global
  ancestry `Θ` equal to its mean `θ ∈ (0, 1)` almost surely, a variance-one additive phenotype
  `y = ∑ₛ βₛ ḡₛ + ε` whose environmental noise `ε` is square-integrable and independent of the
  joint genotype and ancestry dosage vectors, and uncorrelated local ancestry dosages at distinct
  SNPs with nonzero effects, the heritability explained by local ancestry is
  `h_γ² = 2 θ (1 - θ) h² ∑_c (h_c² / h²) F_ST^c`;
* (class average) for every class `c` and every real `b` with `N_c b ≠ 0`, if
  `h_c² = N_c b` and `∑_{cls s = c} βₛ² (p_{s,1} - p_{s,0})² / Var(gₛ) = N_c b E_c`, then
  `F_ST^c = E_c`;
* (one class) if every SNP lies in a single class `c₀`, then `h_{c₀}² = h²` and
  `F_ST^{c₀} = F_STC`, so the class average statement applies to `F_STC` itself, with `E_{c₀}`
  the average-of-ratios `F_ST` over all SNPs.

Division is total: a class with no effect has `F_ST^c = 0`, and all three averages vanish when
every effect is zero. The class-average clause is the source's approximation written as the
substitution it makes: it assumes the two approximations `h_c² ≈ N_c E[β²]` and
`∑_{cls s = c} βₛ² (p_{s,1} - p_{s,0})² / Var(gₛ) ≈ N_c E[β²] E_c` hold with equality, with `b`
in the role of `E[β²]`, and draws the conclusion `F_ST^c ≈ E_c` as an equality. It asserts nothing
about effect sizes that are random or independent of the allele frequencies. For varying global
ancestry the statement asserts no identity, as `ancestryHeritability_eq` asserts none.

Source: N. Zaitlen, B. Pasaniuc, S. Sankararaman et al., "Leveraging population admixture to
characterize the heritability of complex traits", Nature Genetics 46 (2014), 1356–1362, Online
Methods, equations (8)–(15), https://doi.org/10.1038/ng.3139. The source states equations (8)
and (10) as approximations without the hypothesis of uncorrelated local ancestry; the exact
identity clause uses `ancestryHeritability_eq`, which adds that hypothesis. -/
public theorem causalDifferentiation_class_average [Fintype ι] (cls : Fin N → ι) :
    (∀ β : Fin N → ℝ, snpHeritability β = ∑ c, classHeritability cls β c) ∧
    (∀ (μ : Measure Ω) (g : Fin N → Ω → ℝ) (p : Fin N → Fin 2 → unitInterval)
        (β : Fin N → ℝ),
      causalDifferentiation μ g p β =
        ∑ c, (classHeritability cls β c / snpHeritability β) *
          classDifferentiation μ g p β cls c) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Θ : Ω → unitInterval) (θ : ℝ), Measurable Θ →
        (0 < θ ∧ θ < 1) → (∫ ω, (Θ ω : ℝ) ∂μ) = θ →
        ∀ (p : Fin N → Fin 2 → unitInterval),
        (∀ s k, 0 < (p s k : ℝ) ∧ (p s k : ℝ) < 1) →
        ∀ (A : Fin N → Fin 2 → Ω → Fin 2), (∀ s h, Measurable (A s h)) →
        (∀ s, ∀ᵐ q ∂μ.map Θ,
          condDistrib (fun ω => (A s 0 ω, A s 1 ω)) Θ μ q =
            (bernoulliMeasure (1 : Fin 2) 0 q).prod (bernoulliMeasure (1 : Fin 2) 0 q)) →
        ∀ (Z : Fin N → Fin 2 → Fin 2 → Ω → Fin 2), (∀ s h k, Measurable (Z s h k)) →
        (∀ s h k, HasLaw (Z s h k) (bernoulliMeasure (1 : Fin 2) 0 (p s k)) μ) →
        (∀ s, iIndepFun (fun hk : Fin 2 × Fin 2 => Z s hk.1 hk.2) μ) →
        (∀ s, IndepFun (fun ω (hk : Fin 2 × Fin 2) => Z s hk.1 hk.2 ω)
          (fun ω => (Θ ω, fun sh : Fin N × Fin 2 => A sh.1 sh.2 ω)) μ) →
        (∀ᵐ ω ∂μ, (Θ ω : ℝ) = θ) →
        ∀ (β : Fin N → ℝ) (ε : Ω → ℝ), MemLp ε 2 μ →
        IndepFun ε
          (fun ω => (fun s => genotypeDosage A Z s ω, fun s => ancestryDosage A s ω)) μ →
        variance (phenotype μ (genotypeDosage A Z) β ε) μ = 1 →
        (∀ s t, s ≠ t → β s ≠ 0 → β t ≠ 0 →
          covariance (ancestryDosage A s) (ancestryDosage A t) μ = 0) →
        ancestryHeritability μ (ancestryDosage A) (phenotype μ (genotypeDosage A Z) β ε) =
          2 * θ * (1 - θ) * snpHeritability β *
            ∑ c, (classHeritability cls β c / snpHeritability β) *
              classDifferentiation μ (genotypeDosage A Z) p β cls c) ∧
    (∀ (μ : Measure Ω) (g : Fin N → Ω → ℝ) (p : Fin N → Fin 2 → unitInterval)
        (β : Fin N → ℝ) (c : ι) (b : ℝ),
      ((Finset.univ.filter (fun s => cls s = c)).card : ℝ) * b ≠ 0 →
      classHeritability cls β c = ((Finset.univ.filter (fun s => cls s = c)).card : ℝ) * b →
      (∑ s ∈ Finset.univ.filter (fun s => cls s = c),
          β s ^ 2 * (((p s 1 : ℝ) - (p s 0 : ℝ)) ^ 2 / variance (g s) μ)) =
        ((Finset.univ.filter (fun s => cls s = c)).card : ℝ) * b *
          classAverageDifferentiation μ g p cls c →
      classDifferentiation μ g p β cls c = classAverageDifferentiation μ g p cls c) ∧
    (∀ (c₀ : ι), (∀ s, cls s = c₀) →
      ∀ (μ : Measure Ω) (g : Fin N → Ω → ℝ) (p : Fin N → Fin 2 → unitInterval)
        (β : Fin N → ℝ),
      classHeritability cls β c₀ = snpHeritability β ∧
        classDifferentiation μ g p β cls c₀ = causalDifferentiation μ g p β) := by
  refine ⟨snpHeritability_eq_sum cls,
    fun μ g p β => causalDifferentiation_eq_sum μ g p β cls, ?_, ?_, ?_⟩
  · intro μ _ Θ θ hΘ hθ hmean p hp A hA hlaw Z hZ hZlaw hZind hZA hconst β ε hε hind hvar hcov
    rw [← causalDifferentiation_eq_sum μ (genotypeDosage A Z) p β cls]
    exact ((ancestryHeritability_eq μ Θ θ hΘ hθ hmean p hp A hA hlaw Z hZ hZlaw hZind
      hZA).2 hconst).2 β ε hε hind hvar hcov
  · intro μ g p β c b hne hh hsum
    rw [classDifferentiation_eq_div, hsum, hh]
    exact mul_div_cancel_left₀ _ hne
  · intro c₀ hc₀ μ g p β
    have hfilter : Finset.univ.filter (fun s => cls s = c₀) = Finset.univ :=
      Finset.filter_true_of_mem fun s _ => hc₀ s
    have hH : classHeritability cls β c₀ = snpHeritability β := by
      unfold classHeritability snpHeritability
      rw [hfilter]
    refine ⟨hH, ?_⟩
    unfold classDifferentiation causalDifferentiation
    rw [hfilter, hH]

end Domains.Biology.StatisticalGenetics.ClassWeightedCausalDifferentiation
