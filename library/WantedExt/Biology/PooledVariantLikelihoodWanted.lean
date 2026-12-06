/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Binomial

/-! # Likelihood of variant proportions in pooled viral sequencing -/

@[expose] public section

namespace WantedExt.Biology.PooledVariantLikelihoodWanted

open scoped BigOperators ENNReal

/-- Alternate-allele probability at a marker site in a mixture of viral variants. -/
noncomputable def alternateProbability {s v : ℕ}
    (P : Fin s → Fin v → Set.Icc (0 : ℝ) 1)
    (w : Convexity.StdSimplex ℝ (Fin v)) (i : Fin s) : Set.Icc (0 : ℝ) 1 :=
  ⟨∑ j, (P i j : ℝ) * w.weights j, by
    constructor
    · exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (P i j).property.1 (Convexity.StdSimplex.weights_nonneg j)
    · calc
        ∑ j, (P i j : ℝ) * w.weights j ≤ ∑ j, w.weights j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_of_le_one_left (Convexity.StdSimplex.weights_nonneg j) (P i j).property.2
        _ = 1 := w.total_of_fintype⟩

/-- Likelihood of alternate/reference counts, conditional on the coverage at each site,
for reads drawn independently within and across sites. Latent variant assignments are
marginalized; each site's alternate count has a binomial distribution. -/
noncomputable def countLikelihood {s v : ℕ}
    (P : Fin s → Fin v → Set.Icc (0 : ℝ) 1) (cAlt cRef : Fin s → ℕ)
    (w : Convexity.StdSimplex ℝ (Fin v)) : ℝ≥0∞ :=
  ∏ i, ProbabilityTheory.binomial (cAlt i + cRef i) (alternateProbability P w i) {cAlt i}

/-- For independent sequencing reads from a pooled mixture of finitely many viral variants,
the log-likelihood of the observed alternate/reference counts is the sum of their count-weighted
log mixture-allele probabilities, up to an additive constant independent of the variant weights.
The signature entries lie in `[0, 1]`, and `w` belongs to the standard simplex. Coverage is fixed
at each site but may vary between sites. For the count observation model the constant is the
sum of the logarithms of the binomial coefficients. `ENNReal.log` has `log 0 = -∞`, and
multiplication in `EReal` gives `0 * log 0 = 0`, so boundary proportions and zero coverage are
included.

Source: R. Valieris, R. Drummond, A. Defelicibus, E. Dias-Neto, R. A. Rosales and I. Tojal da Silva,
"A mixture model for determining SARS-Cov-2 variant composition in pooled samples",
Bioinformatics 38(7) (2022), 1809–1815, Section 2, Lemma 1, Equation (3), and Appendix A,
https://doi.org/10.1093/bioinformatics/btac047; arXiv:2110.01117v1 (2021), Section 2, Lemma 1,
Equation (3), https://doi.org/10.48550/arXiv.2110.01117. -/
public theorem_wanted countLogLikelihood_eq {s v : ℕ}
    (P : Fin s → Fin v → Set.Icc (0 : ℝ) 1) (cAlt cRef : Fin s → ℕ)
    (w : Convexity.StdSimplex ℝ (Fin v)) :
    ENNReal.log (countLikelihood P cAlt cRef w) =
      ((∑ i, Real.log (((cAlt i + cRef i).choose (cAlt i) : ℕ) : ℝ) : ℝ) : EReal) +
        (∑ i, (cAlt i : EReal) *
          ENNReal.log (ENNReal.ofReal (∑ j, (P i j : ℝ) * w.weights j))) +
        (∑ i, (cRef i : EReal) *
          ENNReal.log (ENNReal.ofReal (1 - ∑ j, (P i j : ℝ) * w.weights j)))

end WantedExt.Biology.PooledVariantLikelihoodWanted
