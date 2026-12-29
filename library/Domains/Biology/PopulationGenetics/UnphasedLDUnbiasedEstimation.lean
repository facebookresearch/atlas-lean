/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.UnphasedLD

/-! # The unphased squared linkage disequilibrium estimator -/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.UnphasedLD

open Finset MvPolynomial ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)

/-- Let `f` be real weights on `AB`, `Ab`, `aB`, `ab` summing to one. The independent pairing
formula `genotypeProb f` gives the nine weights `g_{ij}` of the observed counts `i,j ∈ {0,1,2}`
of `A,B`. The split weight `x_ht` sums `g_{ij}` against the product of the fractions of `h,t`
in that observation, without inferring phase. The gametic linkage disequilibrium is
`D = 2 (x_AB x_ab − x_Ab x_aB)`, and `4 (x_AB x_ab − x_Ab x_aB)²` is homogeneous of degree four
in the nine genotype variables. For `n ≥ 4`, replacing each monomial `∏_s g_s^{α_s}` by
`(∏_s (N_s)_{α_s}) / (n)₄`, where `(m)ᵣ` is the falling factorial, gives an estimator whose
multinomial sum is `D²`. For nonnegative `f`, this is the expected estimate from the genotype
counts `N` of `n` independent diploids.

Source: A. P. Ragsdale and S. Gravel, *Unbiased Estimation of Linkage Disequilibrium from
Unphased Data*, Molecular Biology and Evolution 37 (2020), 923–932
(Table 2; Materials and Methods, “Estimating Statistics from Unphased Data,” (4), the subsequent
quartic, and (5)) (not read; unverified). -/
theorem unbiased_squaredLD_from_unphased_genotypes {f : Bool × Bool → ℝ} (hf : ∑ h, f h = 1) :
    (2 * linkageDiseq (fun h => eval (genotypeProb f) (splitWeight h)) = linkageDiseq f) ∧
      squaredLDPolynomial.IsHomogeneous 4 ∧
      (∀ n : ℕ, 4 ≤ n →
        ∑ N ∈ piAntidiag univ n, squaredLDEstimator n N * multinomialReal n (genotypeProb f) N =
          linkageDiseq f ^ 2) :=
  ⟨twice_split_determinant hf, squaredLDPolynomial_homogeneous, fun _ hn =>
    unbiased_squaredLD hn hf⟩

end Domains.Biology.PopulationGenetics.UnphasedLD
