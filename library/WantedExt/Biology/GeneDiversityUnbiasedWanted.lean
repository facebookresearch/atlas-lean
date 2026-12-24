/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Unbiased estimation of gene diversity in samples of relatives -/

@[expose] public section

namespace WantedExt.Biology.GeneDiversityUnbiasedWanted

open Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
open scoped BigOperators

/-- **Unbiased gene diversity from linear allele-frequency estimates.** At a locus with `I > 0`
alleles, the frequencies `p` lie in `[0,1]` and sum to one, and `H = populationGeneDiversity p`.
The `n > 0` individuals have positive integer ploidies `m`. Under the identity-by-descent law
`IBDClassModel m p q μ`, the observed types are `observedTypes m classes types`. The supplied
symmetric matrix `K`, whose entries lie in `[0,1]`, is the kinship matrix of uniform, independent
copy draws under `q`, including when both draws are from the same individual.

For every deterministic weight vector `w` in `[0,1]` with sum one, let `pHat` be the linear
allele-frequency estimate and `rho` the weighted mean kinship `wᵀ K w`. Expectations `expect`
are finite sums against the joint class and type law `μ`. At each allele `i`,
`E[pHatᵢ] = pᵢ` and `E[pHatᵢ²] = pᵢ² + rho pᵢ (1 - pᵢ)`. Thus the uncorrected statistic
`1 - ∑ i, pHatᵢ²` has expectation `(1 - rho) H`. When `rho < 1`, the kinship-corrected
estimator returns `some` real value at every outcome and the expectation of that value is `H`.

The correction is also unbiased under sample-proportion weights `mₖ / ∑ⱼ mⱼ` when their
weighted mean kinship is below one. For positive definite `K`, the same holds for the
minimum-variance allele-frequency weights `K⁻¹ 1 / (1ᵀ K⁻¹ 1)` when those weights lie in
`[0,1]` and their weighted mean kinship is below one. This is an unbiasedness statement,
not a claim that the resulting diversity estimator has minimum variance.

Source: A. M. Harris and M. DeGiorgio, "An unbiased estimator of gene diversity with improved
variance for samples containing related and inbred individuals of any ploidy", G3: Genes,
Genomes, Genetics 7(2) (2017), 671–691, Methods following Eq. (5), Proposition 1 (Eq. (6)),
Corollaries 2 and 3 (Eqs. (7)–(8)), and Appendix (Eq. (A1) and proofs of Proposition 1 and
Corollaries 2–3), https://doi.org/10.1534/g3.116.037168. The minimum-variance weights are due to
M. S. McPeek, X. Wu and C. Ober, "Best linear unbiased allele-frequency estimation in complex
pedigrees", Biometrics 60(2) (2004), 359–367, as reported before Corollary 3. Harris and DeGiorgio
give real-valued formulas; they do not state the `Option`-valued formulation of the correction. -/
public theorem_wanted kinship_corrected_gene_diversity_unbiased {I n : ℕ}
    (hI : 0 < I) (hn : 0 < n) (p : Fin I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hpSum : ∑ i, p i = 1) (m : Fin n → ℕ) (hm : ∀ k, 0 < m k)
    (q : PMF (Copy m → Copy m))
    (μ : PMF ((Copy m → Copy m) × (Copy m → Fin I))) (hIBD : IBDClassModel m p q μ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K = kinshipMatrix m q)
    (hSymm : ∀ j k, K j k = K k j) (hBounds : ∀ j k, 0 ≤ K j k ∧ K j k ≤ 1) :
    let Outcome := (Copy m → Copy m) × (Copy m → Fin I)
    let observed (ω : Outcome) := observedTypes m ω.1 ω.2
    let expect (F : Outcome → ℝ) := ∑ ω : Outcome, (μ ω).toReal * F ω
    let H := populationGeneDiversity p
    let unbiased (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (hvSum : ∑ j, v j = 1) :=
      ∃ estimate : Outcome → ℝ,
        (∀ ω, kinshipCorrectedGeneDiversity I n hI hn p hp hpSum m hm q μ hIBD K hK hSymm hBounds
          v hv hvSum (observed ω) = some (estimate ω)) ∧ expect estimate = H
    let sampleWeights (j : Fin n) := (m j : ℝ) / ∑ k : Fin n, (m k : ℝ)
    let ones : Fin n → ℝ := fun _ => 1
    let inverseOnes := (K⁻¹).mulVec ones
    let blueWeights (j : Fin n) := inverseOnes j / dotProduct ones inverseOnes
    (∀ (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hwSum : ∑ j, w j = 1),
      let rho := weightedMeanKinship w K
      let pHat (ω : Outcome) (i : Fin I) := linearAlleleFrequency m w (observed ω) i
      (∀ i, expect (fun ω => pHat ω i) = p i ∧
        expect (fun ω => pHat ω i ^ 2) = p i ^ 2 + rho * p i * (1 - p i)) ∧
      expect (fun ω => 1 - ∑ i, pHat ω i ^ 2) = (1 - rho) * H ∧
      (rho < 1 → unbiased w hw hwSum)) ∧
    (weightedMeanKinship sampleWeights K < 1 → ∃ hv hvSum, unbiased sampleWeights hv hvSum) ∧
    (K.PosDef → (∀ j, 0 ≤ blueWeights j ∧ blueWeights j ≤ 1) →
      weightedMeanKinship blueWeights K < 1 → ∃ hv hvSum, unbiased blueWeights hv hvSum)

end WantedExt.Biology.GeneDiversityUnbiasedWanted
