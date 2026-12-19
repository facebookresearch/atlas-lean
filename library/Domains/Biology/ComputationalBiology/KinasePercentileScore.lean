/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix
public import MathlibExt.Probability.Statistics.Nonparametric.EmpiricalCDFPointwise

/-!
# Percentile score of a kinase-substrate pair

A kinase with densitometry matrix `P` scores a peptide `s` by `substrateScore P R q s`, the
multiplicative score under its column-normalized specificity matrix. Raw scores of different
kinases are on different scales, so each kinase's score of a candidate substrate is compared with
the scores it gives to a reference set of experimentally identified phosphorylation sites, the
peptides `ref i` for `i : Fin n`. With `F` the empirical distribution function of the reference
scores, `ProbabilityTheory.empCDF`, the percentile score of `s` is
`100 * F (substrateScore P R q s)`, the percentage of reference sites that the kinase scores at most
as high as `s`.

## Main definitions and results

* `percentileScore`: the percentile score `100 * F (S s)` of a peptide `s` for a kinase with
  score `S = substrateScore P R q` and reference sites `ref : Fin n → J → A`.
* `percentileScore_spec`: every percentile score lies in `[0, 100]`; and for a panel of kinases
  with densitometry matrices `P k`, `k : Fin K`, the order of any two of them by their percentile
  scores at a site does not change when the raw scores of each kinase `k` are composed with a
  strictly increasing map `φ k : ℝ → ℝ`.

## References

* J. L. Johnson, T. M. Yaron, E. M. Huntsman et al., "An atlas of substrate specificities for the
  human serine/threonine kinome", *Nature* 613 (2023), 759–766, Methods, "Substrate scoring" and
  "Kinase enrichment analysis". https://doi.org/10.1038/s41586-022-05575-3
* M. B. Yaffe, G. G. Leparc, J. Lai, T. Obata, S. Volinia and L. C. Cantley, "A motif-based
  profile scanning approach for genome-wide prediction of signaling pathways", *Nature
  Biotechnology* 19 (2001), 348–353, which Johnson et al. cite for the percentile ranking of a
  substrate within a kinase's score distribution. https://doi.org/10.1038/86737
-/

namespace Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix

open ProbabilityTheory

variable {A J : Type*} [Fintype J]

/-- **Percentile score of a kinase-substrate pair** (Johnson et al. 2023, Methods, "Substrate
scoring", after Yaffe et al. 2001). Fix a kinase, given by its densitometry matrix
`P : Matrix A J ℝ`, the randomized residues `R` and a background `q`, so that it scores a peptide
`s : J → A` by `S s = substrateScore P R q s` under its specificity matrix
`M a j = P a j / ∑ b ∈ R, P b j`. Fix a reference set of `n` experimentally identified
phosphorylation sites, the peptides `ref i` for `i : Fin n`, and let

`F t = (1 / n) * #{i | S (ref i) ≤ t}`

be the empirical distribution function of the scores of the reference set
(`ProbabilityTheory.empCDF`). The percentile score of a candidate substrate `s` for this kinase is

`100 * F (S s)`,

the percentage of reference sites that the kinase scores at most `S s`: the rank of `s` within the
kinase's own score distribution over the reference phosphoproteome. Lean's convention `x / 0 = 0`
makes the percentile score `0` when the reference set is empty (`n = 0`). -/
@[expose] public noncomputable def percentileScore (P : Matrix A J ℝ) (R : Finset A) (q : A → ℝ)
    {n : ℕ} (ref : Fin n → J → A) (s : J → A) : ℝ :=
  100 * empCDF (fun i ↦ substrateScore P R q (ref i)) (substrateScore P R q s)

/-- The empirical distribution function takes values in `[0, 1]`. -/
private lemma empCDF_mem_Icc {n : ℕ} (X : Fin n → ℝ) (t : ℝ) : empCDF X t ∈ Set.Icc 0 1 := by
  refine ⟨by unfold empCDF; positivity, div_le_one_of_le₀ ?_ n.cast_nonneg⟩
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- The empirical distribution function is unchanged when the sample and the point where it is
evaluated are composed with the same strictly increasing map. -/
private lemma empCDF_comp_of_strictMono {n : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ) (X : Fin n → ℝ)
    (t : ℝ) : empCDF (fun i ↦ φ (X i)) (φ t) = empCDF X t := by
  simp only [empCDF, hφ.le_iff_le]

/-- **Range and reparametrization invariance of kinase percentile scores** (Johnson et al. 2023,
Methods, "Substrate scoring" and "Kinase enrichment analysis"). Let `R` be the randomized
residues, `q` a background and `ref : Fin n → J → A` a reference set of `n` sites, and write
`F_X` for the empirical distribution function of a sample `X : Fin n → ℝ`
(`ProbabilityTheory.empCDF`). Then:

1. for every kinase, with densitometry matrix `P`, and every peptide `s`, the percentile score
   `percentileScore P R q ref s` lies in `[0, 100]`;
2. for a panel of `K` kinases with densitometry matrices `P k`, `k : Fin K`, and maps
   `φ k : ℝ → ℝ` that are each strictly increasing, the ordering of the kinases by their percentile
   scores at any peptide `s` is the same whether the percentile scores are computed from the raw
   scores `S_k = substrateScore (P k) R q` or from the reparametrized scores `φ k ∘ S_k`: for all
   `k l : Fin K`, `100 * F_{X_k} (φ k (S_k s)) ≤ 100 * F_{X_l} (φ l (S_l s))` if and only if
   `percentileScore (P k) R q ref s ≤ percentileScore (P l) R q ref s`, where
   `X_k i = φ k (S_k (ref i))` are the reparametrized scores of the reference set. -/
public theorem percentileScore_spec (R : Finset A) (q : A → ℝ) {n : ℕ} (ref : Fin n → J → A) :
    (∀ (P : Matrix A J ℝ) (s : J → A), percentileScore P R q ref s ∈ Set.Icc 0 100) ∧
      ∀ (K : ℕ) (P : Fin K → Matrix A J ℝ) (φ : Fin K → ℝ → ℝ), (∀ k, StrictMono (φ k)) →
        ∀ (s : J → A) (k l : Fin K),
          (100 * empCDF (fun i ↦ φ k (substrateScore (P k) R q (ref i)))
              (φ k (substrateScore (P k) R q s)) ≤
            100 * empCDF (fun i ↦ φ l (substrateScore (P l) R q (ref i)))
              (φ l (substrateScore (P l) R q s))) ↔
          percentileScore (P k) R q ref s ≤ percentileScore (P l) R q ref s := by
  refine ⟨fun P s ↦ ?_, fun K P φ hφ s k l ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ :=
      empCDF_mem_Icc (fun i ↦ substrateScore P R q (ref i)) (substrateScore P R q s)
    exact ⟨by unfold percentileScore; positivity, by unfold percentileScore; linarith⟩
  · rw [empCDF_comp_of_strictMono (hφ k), empCDF_comp_of_strictMono (hφ l)]
    rfl

end Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix
