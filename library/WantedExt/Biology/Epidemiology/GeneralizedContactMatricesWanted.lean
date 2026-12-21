/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Monotonicity of the reproduction number under stratification

The repository page on generalized contact matrices states that refining the population groups
of an SEIR model by one more attribute never decreases the spectral radius of the weighted
contact matrix, and so never decreases the basic reproduction number
$\mathcal R_0 = (\Phi / \Gamma) \rho(\tilde G)$. This module records that claim as a wanted
theorem. The proved parts of the page, the reproduction number and the equality under random
mixing, are in `Domains.Biology.Epidemiology.GeneralizedContactMatrices`.
-/

public section

open Matrix

namespace WantedExt.Biology.Epidemiology.GeneralizedContactMatricesWanted

/-- **Monotonicity under stratification.** Let $\tilde C = R N^{-1}$, where $R$ is a symmetric
nonnegative matrix of total contacts between age groups $i$ of a finite set and
$N = \mathrm{diag}(N_i)$ with group sizes $N_i > 0$. Refine each group $i$ by one more attribute
into subgroups $(i, \alpha)$, with $\alpha$ in a finite set, and let $\tilde G = R_G N_G^{-1}$,
where $R_G$ is a symmetric nonnegative matrix of total contacts between subgroups and
$N_G = \mathrm{diag}(N_{i\alpha})$ with subgroup sizes $N_{i\alpha} > 0$. Suppose the refinement
is consistent with the groups:

$$\sum_{\alpha, \beta} (R_G)_{i\alpha, j\beta} = R_{ij}, \qquad
\sum_{\alpha, \beta} (N_G)_{i\alpha, j\beta} = N_{ij}.$$

The repository page states that then $\rho(\tilde G) \ge \rho(\tilde C)$, where $\rho$ is the
spectral radius, the largest modulus of a complex eigenvalue, and that, iterating over further
attributes, adding attributes never decreases $\mathcal R_0 = (\Phi / \Gamma) \rho(\tilde G)$.

Source: as stated on the repository page [Basic reproduction number of generalized contact
matrices](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/age-structured-transmission-and-contact-matrices/basic-reproduction-number-of-generalized-contact-matrices.md),
which credits [A. Manna, L. Dall'Amico, M. Tizzoni, M. Karsai and N. Perra, *Generalized contact
matrices allow integrating socioeconomic variables into epidemic models* (Results (Generalized
contact matrices, Epidemic model Eq. (1), Spectral properties of generalized contact matrices
and the basic reproductive number, Theorem 1 and the random-mixing
corollary))][manna2024generalized] (not read; unverified). -/
theorem_wanted spectralRadius_le_of_refinement {K A : Type*} [Fintype K] [DecidableEq K]
    [Fintype A] [DecidableEq A] (R : Matrix K K ℝ) (N : K → ℝ) (RG : Matrix (K × A) (K × A) ℝ)
    (NG : K × A → ℝ) (hR : R.IsSymm) (hR₀ : ∀ i j, 0 ≤ R i j) (hN : ∀ i, 0 < N i)
    (hRG : RG.IsSymm) (hRG₀ : ∀ p q, 0 ≤ RG p q) (hNG : ∀ p, 0 < NG p)
    (hRsum : ∀ i j, ∑ α, ∑ β, RG (i, α) (j, β) = R i j)
    (hNsum : ∀ i j, ∑ α, ∑ β, diagonal NG (i, α) (j, β) = diagonal N i j) :
    spectralRadius ℂ ((R * (diagonal N)⁻¹).map (algebraMap ℝ ℂ)) ≤
      spectralRadius ℂ ((RG * (diagonal NG)⁻¹).map (algebraMap ℝ ℂ))

end WantedExt.Biology.Epidemiology.GeneralizedContactMatricesWanted
