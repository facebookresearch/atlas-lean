/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Kernel.Composition.MeasureComp
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Local-ancestry mixture model for a dominant causal allele

At a locus, an individual of a population admixed from two sources `E` and `A` has `k` haplotypes
of ancestry `E` and `2 - k` of ancestry `A`. A biallelic causal variant has its allele `H` at
frequency `P_E` on haplotypes of ancestry `E` and `P_A` on those of ancestry `A`, the two
haplotypes carrying it independently, and the phenotype is normal, with mean `μ_H` and standard
deviation `σ_H` in carriers of at least one `H` allele and with mean `μ_L` and standard deviation
`σ_L` in non-carriers. Given `k`, the phenotype is then a two-component normal mixture, the
carriers' component having as weight the carrier probability
`1 - (1 - P_E) ^ k * (1 - P_A) ^ (2 - k)`.

## Main definitions

* `model k P_E P_A μ_H σ_H μ_L σ_L`: the joint law of the two haplotypes' alleles and the
  phenotype of an individual with local ancestry `k`.

## Main statements

* `localAncestry_mixture`: the carrier probability, the mixture density of the phenotype, the
  product density of the phenotypes of independent individuals, and the difference of the mean
  phenotypes at local ancestries `2` and `0`, with its bound.

## Implementation notes

* Local ancestry is `k : Fin 3`, the number of haplotypes of ancestry `E`; haplotype `j : Fin 2`
  has ancestry `E` when `j < k` and ancestry `A` otherwise.
* An allele is a `Bool`, `true` for `H`, and allele frequencies lie in `unitInterval`. Standard
  deviations lie in `ℝ≥0`: the normal law with mean `μ` and standard deviation `σ` is
  `gaussianReal μ (σ ^ 2)`, and its density is `gaussianPDFReal μ (σ ^ 2)`.
* The law of the phenotype given the alleles is a kernel built with
  `ProbabilityTheory.Kernel.ofFunOfCountable`, and `model` is the composition-product of the
  alleles' law with it.

## References

* D. Reich, M. A. Nalls, W. H. L. Kao et al., *Reduced neutrophil count in people of African
  descent is due to a regulatory variant in the Duffy antigen receptor for chemokines gene*,
  PLoS Genetics 5 (2009), e1000360, <https://doi.org/10.1371/journal.pgen.1000360>, Results
  (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.LocalAncestryMixture

open MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal

/-- **Haplotype alleles and phenotype of an admixed individual.** For an individual of a population
admixed from two sources $E$ and $A$ with $k \in \{0, 1, 2\}$ haplotypes of ancestry $E$ at a locus,
the joint law of the alleles of its two haplotypes (`true` for the allele $H$) and of its phenotype.
Haplotype $j \in \{0, 1\}$ has ancestry $E$ when $j < k$ and $A$ otherwise, and the two haplotypes
carry $H$ independently, with probability $P_E \in [0, 1]$ on ancestry $E$ and $P_A \in [0, 1]$ on
ancestry $A$. Given the alleles, the phenotype is normal with mean $\mu_H$ and standard deviation
$\sigma_H \ge 0$ when at least one of the two alleles is $H$, and normal with mean $\mu_L$ and
standard deviation $\sigma_L \ge 0$ otherwise, a standard deviation $0$ giving the point mass at the
mean. -/
noncomputable def model (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) :
    Measure ((Fin 2 → Bool) × ℝ) :=
  Measure.pi (fun j : Fin 2 ↦ bernoulliMeasure true false (if (j : ℕ) < k then PE else PA)) ⊗ₘ
    Kernel.ofFunOfCountable fun a ↦
      if ∃ j, a j = true then gaussianReal μH (σH ^ 2) else gaussianReal μL (σL ^ 2)

-- The law of the two haplotypes' alleles in `model`.
private noncomputable abbrev alleleLaw (k : Fin 3) (PE PA : I) : Measure (Fin 2 → Bool) :=
  Measure.pi fun j : Fin 2 ↦ bernoulliMeasure true false (if (j : ℕ) < k then PE else PA)

-- The law of the phenotype given the alleles in `model`.
private noncomputable abbrev phenotypeKernel (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) :
    Kernel (Fin 2 → Bool) ℝ :=
  Kernel.ofFunOfCountable fun a ↦
    if ∃ j, a j = true then gaussianReal μH (σH ^ 2) else gaussianReal μL (σL ^ 2)

-- The allele pairs with at least one allele `H`.
private abbrev carriers : Set (Fin 2 → Bool) := {a | ∃ j, a j = true}

-- The probability that neither haplotype carries the allele `H`.
private noncomputable def noCarrierProb (k : Fin 3) (PE PA : I) : ℝ :=
  (1 - (PE : ℝ)) ^ (k : ℕ) * (1 - (PA : ℝ)) ^ (2 - (k : ℕ))

private lemma model_eq (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) :
    model k PE PA μH σH μL σL = alleleLaw k PE PA ⊗ₘ phenotypeKernel μH σH μL σL := rfl

private lemma noCarrierProb_nonneg (k : Fin 3) (PE PA : I) : 0 ≤ noCarrierProb k PE PA :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr PE.2.2) _) (pow_nonneg (sub_nonneg.mpr PA.2.2) _)

private lemma noCarrierProb_le_one (k : Fin 3) (PE PA : I) : noCarrierProb k PE PA ≤ 1 := by
  have hE : (1 - (PE : ℝ)) ^ (k : ℕ) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr PE.2.2) (by linarith [PE.2.1])
  have hA : (1 - (PA : ℝ)) ^ (2 - (k : ℕ)) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr PA.2.2) (by linarith [PA.2.1])
  calc noCarrierProb k PE PA ≤ 1 * 1 :=
        mul_le_mul hE hA (pow_nonneg (sub_nonneg.mpr PA.2.2) _) zero_le_one
    _ = 1 := one_mul 1

private instance isMarkovKernel_phenotypeKernel (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) :
    IsMarkovKernel (phenotypeKernel μH σH μL σL) :=
  ⟨fun a ↦ by
    change IsProbabilityMeasure (if ∃ j, a j = true then _ else _)
    split_ifs <;> infer_instance⟩

private instance isProbabilityMeasure_model (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ)
    (σL : ℝ≥0) : IsProbabilityMeasure (model k PE PA μH σH μL σL) := by
  rw [model_eq]
  infer_instance

private lemma measurableSet_carriers : MeasurableSet carriers :=
  (Set.to_countable _).measurableSet

private lemma alleleLaw_real_compl_carriers (k : Fin 3) (PE PA : I) :
    (alleleLaw k PE PA).real carriersᶜ = noCarrierProb k PE PA := by
  have hset : carriersᶜ = Set.univ.pi fun _ : Fin 2 ↦ {false} := by
    ext a
    simp [carriers]
  have hber (p : I) : (bernoulliMeasure true false p {false}).toReal = 1 - p := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp)
      (Set.mem_singleton false)]
    simp [coe_symm_eq]
  rw [hset, measureReal_def, alleleLaw, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [hber]
  fin_cases k <;> simp [Fin.prod_univ_two, noCarrierProb, sq]

private lemma alleleLaw_carriers (k : Fin 3) (PE PA : I) :
    alleleLaw k PE PA carriers = ENNReal.ofReal (1 - noCarrierProb k PE PA) := by
  rw [← ofReal_measureReal, ← alleleLaw_real_compl_carriers,
    probReal_compl_eq_one_sub measurableSet_carriers, sub_sub_cancel]

private lemma alleleLaw_compl_carriers (k : Fin 3) (PE PA : I) :
    alleleLaw k PE PA carriersᶜ = ENNReal.ofReal (noCarrierProb k PE PA) := by
  rw [← ofReal_measureReal, alleleLaw_real_compl_carriers]

private lemma model_real_carriers (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ)
    (σL : ℝ≥0) :
    (model k PE PA μH σH μL σL).real {x | ∃ j, x.1 j = true} = 1 - noCarrierProb k PE PA := by
  have hfst : {x : (Fin 2 → Bool) × ℝ | ∃ j, x.1 j = true} = Prod.fst ⁻¹' carriers := rfl
  rw [hfst, measureReal_def, ← Measure.fst_apply measurableSet_carriers, model_eq,
    Measure.fst_compProd, alleleLaw_carriers,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (noCarrierProb_le_one k PE PA))]

private lemma map_snd_model (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0) :
    (model k PE PA μH σH μL σL).map Prod.snd =
      ENNReal.ofReal (1 - noCarrierProb k PE PA) • gaussianReal μH (σH ^ 2) +
        ENNReal.ofReal (noCarrierProb k PE PA) • gaussianReal μL (σL ^ 2) := by
  rw [← Measure.snd, model_eq, Measure.snd_compProd]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hk (a : Fin 2 → Bool) : phenotypeKernel μH σH μL σL a s =
      carriers.indicator (fun _ ↦ gaussianReal μH (σH ^ 2) s) a +
        carriersᶜ.indicator (fun _ ↦ gaussianReal μL (σL ^ 2) s) a := by
    change (if ∃ j, a j = true then gaussianReal μH (σH ^ 2) else gaussianReal μL (σL ^ 2)) s = _
    by_cases ha : a ∈ carriers
    · rw [ite_eq_left (show ∃ j, a j = true from ha), Set.indicator_of_mem ha,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha), add_zero]
    · rw [ite_eq_right (show ¬∃ j, a j = true from ha), Set.indicator_of_notMem ha,
        Set.indicator_of_mem (Set.mem_compl ha), zero_add]
  simp_rw [hk]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_carriers),
    lintegral_indicator_const measurableSet_carriers,
    lintegral_indicator_const measurableSet_carriers.compl, alleleLaw_carriers,
    alleleLaw_compl_carriers]
  simp [mul_comm]

private lemma integral_snd_model (k : Fin 3) (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ)
    (σL : ℝ≥0) :
    ∫ x, x.2 ∂model k PE PA μH σH μL σL =
      (1 - noCarrierProb k PE PA) * μH + noCarrierProb k PE PA * μL := by
  have hmap := integral_map (μ := model k PE PA μH σH μL σL) (φ := Prod.snd)
    (f := fun y : ℝ ↦ y) measurable_snd.aemeasurable aestronglyMeasurable_id
  have hint (μ : ℝ) (v : ℝ≥0) : Integrable (fun y : ℝ ↦ y) (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  rw [← hmap, map_snd_model,
    integral_add_measure ((hint _ _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_id_gaussianReal,
    integral_id_gaussianReal, ENNReal.toReal_ofReal (sub_nonneg.mpr (noCarrierProb_le_one k PE PA)),
    ENNReal.toReal_ofReal (noCarrierProb_nonneg k PE PA), smul_eq_mul, smul_eq_mul]

/-- **Local-ancestry mixture model for a dominant causal allele.** An individual of a population
admixed from two sources $E$ and $A$ has $k \in \{0, 1, 2\}$ haplotypes of ancestry $E$ at a locus
and $2 - k$ of ancestry $A$. Its two haplotypes carry the allele $H$ independently, with probability
$P_E \in [0, 1]$ on ancestry $E$ and $P_A \in [0, 1]$ on ancestry $A$, and given the alleles its
phenotype is normal with mean $\mu_H \in \mathbb{R}$ and standard deviation $\sigma_H > 0$ when at
least one of them is $H$, and normal with mean $\mu_L \in \mathbb{R}$ and standard deviation
$\sigma_L > 0$ otherwise: this joint law of the alleles and the phenotype is `model`. For
$k \in \{0, 1, 2\}$ put $c_k = 1 - (1 - P_E)^k (1 - P_A)^{2-k}$ and
$g_k(y) = c_k\,\varphi(y; \mu_H, \sigma_H) + (1 - c_k)\,\varphi(y; \mu_L, \sigma_L)$, where
$\varphi(\cdot\,; \mu, \sigma)$ is the normal density with mean $\mu$ and standard deviation
$\sigma$. Then:
* for every $k$, the probability that at least one of the two haplotypes carries $H$ is $c_k$;
* for every $k$, the phenotype has the density $g_k$ with respect to Lebesgue measure;
* for independent individuals $n = 1, \dots, N$ with local ancestries $k_n$ (the product of their
  laws), the phenotypes $(y_1, \dots, y_N)$ have the density $\prod_n g_{k_n}(y_n)$ with respect
  to Lebesgue measure on $\mathbb{R}^N$, so that at observed $(k_n, y_n)$ the likelihood of the
  six parameters $(P_E, P_A, \mu_H, \sigma_H, \mu_L, \sigma_L)$ is $\prod_n g_{k_n}(y_n)$;
* writing $\mathbb{E}[Y \mid k]$ for the mean phenotype in the model with local ancestry $k$,

    $$\mathbb{E}[Y \mid k = 2] - \mathbb{E}[Y \mid k = 0]
    = (\mu_H - \mu_L)\bigl[(1 - P_A)^2 - (1 - P_E)^2\bigr]
    = (\mu_H - \mu_L)(P_E - P_A)(2 - P_E - P_A),$$

  and this difference is at most $2\,|\mu_H - \mu_L|\,|P_E - P_A|$ in absolute value.

Source: D. Reich, M. A. Nalls, W. H. L. Kao et al., *Reduced neutrophil count in people of African
descent is due to a regulatory variant in the Duffy antigen receptor for chemokines gene*, PLoS
Genetics 5 (2009), e1000360, <https://doi.org/10.1371/journal.pgen.1000360>, Results, the
six-parameter model and its likelihood (not read; unverified). The carrier probability, the
mixture density, the product density, the difference of the means and its bound are derived here
from the model. -/
theorem localAncestry_mixture (PE PA : I) (μH : ℝ) (σH : ℝ≥0) (μL : ℝ) (σL : ℝ≥0)
    (hσH : σH ≠ 0) (hσL : σL ≠ 0) :
    let c : Fin 3 → ℝ := fun k ↦ 1 - (1 - (PE : ℝ)) ^ (k : ℕ) * (1 - (PA : ℝ)) ^ (2 - (k : ℕ))
    let g : Fin 3 → ℝ → ℝ := fun k y ↦
      c k * gaussianPDFReal μH (σH ^ 2) y + (1 - c k) * gaussianPDFReal μL (σL ^ 2) y
    (∀ k, (model k PE PA μH σH μL σL).real {x | ∃ j, x.1 j = true} = c k) ∧
    (∀ k, (model k PE PA μH σH μL σL).map Prod.snd =
      volume.withDensity fun y ↦ ENNReal.ofReal (g k y)) ∧
    (∀ (N : ℕ) (k : Fin N → Fin 3),
      (Measure.pi fun n ↦ model (k n) PE PA μH σH μL σL).map (fun x n ↦ (x n).2) =
        volume.withDensity fun y ↦ ENNReal.ofReal (∏ n, g (k n) (y n))) ∧
    (∫ x, x.2 ∂model 2 PE PA μH σH μL σL) - ∫ x, x.2 ∂model 0 PE PA μH σH μL σL =
      (μH - μL) * ((1 - (PA : ℝ)) ^ 2 - (1 - (PE : ℝ)) ^ 2) ∧
    (μH - μL) * ((1 - (PA : ℝ)) ^ 2 - (1 - (PE : ℝ)) ^ 2) =
      (μH - μL) * ((PE : ℝ) - PA) * (2 - PE - PA) ∧
    |(∫ x, x.2 ∂model 2 PE PA μH σH μL σL) - ∫ x, x.2 ∂model 0 PE PA μH σH μL σL| ≤
      2 * |μH - μL| * |(PE : ℝ) - PA| := by
  intro c g
  have hc (k : Fin 3) : c k = 1 - noCarrierProb k PE PA := rfl
  have hg_nonneg (k : Fin 3) (y : ℝ) : 0 ≤ g k y := by
    have h0 := noCarrierProb_nonneg k PE PA
    have h1 := noCarrierProb_le_one k PE PA
    exact add_nonneg
      (mul_nonneg (by rw [hc]; linarith) (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (by rw [hc]; linarith) (gaussianPDFReal_nonneg _ _ _))
  have hg_meas (k : Fin 3) : Measurable fun y ↦ ENNReal.ofReal (g k y) :=
    (((measurable_gaussianPDFReal _ _).const_mul _).add
      ((measurable_gaussianPDFReal _ _).const_mul _)).ennreal_ofReal
  have hdens (k : Fin 3) : (model k PE PA μH σH μL σL).map Prod.snd =
      volume.withDensity fun y ↦ ENNReal.ofReal (g k y) := by
    rw [map_snd_model, gaussianReal_of_var_ne_zero _ (pow_ne_zero 2 hσH),
      gaussianReal_of_var_ne_zero _ (pow_ne_zero 2 hσL),
      ← withDensity_smul _ (measurable_gaussianPDF _ _),
      ← withDensity_smul _ (measurable_gaussianPDF _ _),
      ← withDensity_add_left ((measurable_gaussianPDF _ _).const_smul _)]
    congr 1
    funext y
    have h0 := noCarrierProb_nonneg k PE PA
    have h1 := noCarrierProb_le_one k PE PA
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF, g, hc, sub_sub_cancel]
    rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (gaussianPDFReal_nonneg _ _ _))
        (mul_nonneg h0 (gaussianPDFReal_nonneg _ _ _)),
      ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul h0]
  have hmean := integral_snd_model 2 PE PA μH σH μL σL
  have hmean₀ := integral_snd_model 0 PE PA μH σH μL σL
  have hdiff : (∫ x, x.2 ∂model 2 PE PA μH σH μL σL) - ∫ x, x.2 ∂model 0 PE PA μH σH μL σL =
      (μH - μL) * ((1 - (PA : ℝ)) ^ 2 - (1 - (PE : ℝ)) ^ 2) := by
    rw [hmean, hmean₀]
    simp only [noCarrierProb]
    norm_num
    ring
  have hfactor : (μH - μL) * ((1 - (PA : ℝ)) ^ 2 - (1 - (PE : ℝ)) ^ 2) =
      (μH - μL) * ((PE : ℝ) - PA) * (2 - PE - PA) := by ring
  refine ⟨fun k ↦ model_real_carriers k PE PA μH σH μL σL, hdens, fun N k ↦ ?_, hdiff, hfactor, ?_⟩
  · have hsf (n : Fin N) : SigmaFinite ((model (k n) PE PA μH σH μL σL).map Prod.snd) :=
      inferInstance
    have (n : Fin N) : SigmaFinite (volume.withDensity fun y ↦ ENNReal.ofReal (g (k n) y)) := by
      rw [← hdens]
      exact hsf n
    rw [Measure.pi_map_pi (hμ := hsf) (fun n ↦ measurable_snd.aemeasurable)]
    simp_rw [hdens]
    rw [Measure.pi_withDensity (fun n ↦ hg_meas (k n)), ← volume_pi]
    congr 1
    funext y
    rw [ENNReal.ofReal_prod_of_nonneg (fun n _ ↦ hg_nonneg _ _)]
  · have h2 : |2 - (PE : ℝ) - PA| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [PE.2.1, PE.2.2, PA.2.1, PA.2.2]
    rw [hdiff, hfactor, abs_mul, abs_mul]
    calc |μH - μL| * |(PE : ℝ) - PA| * |2 - (PE : ℝ) - PA|
        ≤ |μH - μL| * |(PE : ℝ) - PA| * 2 := by gcongr
      _ = 2 * |μH - μL| * |(PE : ℝ) - PA| := by ring

end Domains.Biology.StatisticalGenetics.LocalAncestryMixture
