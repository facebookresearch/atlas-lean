/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Domains.Biology.PopulationGenetics.AdmixedHeterozygosity
import Mathlib.Basic.Real.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Maximum heterozygosity of an admixed population over the admixture simplex

The source distributions, the frequency matrix `P`, the admixed heterozygosity
`H(γ) = 1 - ‖P γ‖²` and the matrix `A = 𝟙 𝟙ᵀ - Pᵀ P` are those of
`Domains.Biology.PopulationGenetics.AdmixedHeterozygosity`; heterozygosity is the gene diversity
`KinshipCorrectedGeneDiversity.populationGeneDiversity` (expected heterozygosity). Admixture
fractions range over `StdSimplex ℝ (Fin K)`, the nonnegative weight vectors summing to one, on
which `H(γ) = γᵀ A γ`.
-/

open Convexity Matrix
open Domains.Biology.PopulationGenetics.AdmixedHeterozygosity
open Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity (populationGeneDiversity)

namespace WantedExt.Biology.PopulationGenetics.AdmixedHeterozygosity

/-- **Maximum admixed heterozygosity over the simplex.** The ATLAS page attributes the following
to Boca, Huang and Rosenberg. Take $K$ source distributions $p_k$ on $J$ allelic types, let $P$
be the $J\times K$ matrix with columns $p_k$, let $H_k = 1-\sum_j p_{k,j}^2$ be the
heterozygosity (gene diversity) of source $k$, $A = \mathbf 1\mathbf
1^\top - P^\top P$, and let $H(\gamma) = 1 - \lVert P\gamma\rVert^2$ be the heterozygosity of the
admixed population with fractions $\gamma$ in the standard simplex $\Delta$ (the weight vectors
of `StdSimplex ℝ (Fin K)`). A maximizer is a point $\gamma \in \Delta$ with
$H(\nu) \le H(\gamma)$ for every $\nu \in \Delta$. For a set $S$ of
sources, $P_S$ keeps the columns in $S$, $A_S$ is the principal submatrix of $A$ on $S$, and
$s_S = \mathbf 1^\top (P_S^\top P_S)^{-1}\mathbf 1$; write $s = s_{\{1,\dots,K\}}$ and
$\gamma^* = (P^\top P)^{-1}\mathbf 1 / s$.

* With no further hypothesis: $H(e_k) = H_k$ at every vertex $e_k$, and every maximizer of $H$
  over $\Delta$ has nonempty support.

Suppose now that $P$ has rank $K$.

* If $s \ne 1$, then $\gamma^* = A^{-1}\mathbf 1 / (\mathbf 1^\top A^{-1}\mathbf 1)$.
* If $\gamma^* \in \Delta$, then $H$ attains its maximum over $\Delta$ at $\gamma^*$, with
  $H(\gamma^*) = 1 - 1/s$, and if moreover $s \ne 1$, then
  $H(\gamma^*) = 1/(\mathbf 1^\top A^{-1}\mathbf 1)$.
* If $\gamma^* \notin \Delta$, then every maximizer of $H$ over $\Delta$ has a zero coordinate,
  so lies on the boundary of $\Delta$.
* If $K \ge 1$, then $H$ has exactly one maximizer over $\Delta$.
* If $s_S \ne 1$ for every nonempty $S$, then every maximizer $\gamma$ of $H$ over $\Delta$,
  with support $S^*$, has $\gamma_k = (A_{S^*}^{-1}\mathbf 1)_k / (\mathbf 1^\top
  A_{S^*}^{-1}\mathbf 1)$ for every $k \in S^*$.

Finally, for every $K \ge 2$ there are $J$ and sources with $P$ of rank $K$ and some
$\gamma \in \Delta$ with $H(\gamma) > H_k$ for every $k$, and there are $J$ and sources with
$P$ of rank $K$ for which no $\gamma \in \Delta$ has $H(\gamma) > H_k$ for every $k$.

The rank hypothesis is the page's setting: it makes $P^\top P$ and every $P_S^\top P_S$
invertible (Lean's inverse of a singular matrix is zero). The hypothesis $s \ne 1$ is used only
for the formulas with $A^{-1}$, and $K \ge 1$ only for the existence of a maximizer, since
$\Delta$ is empty when $K = 0$.

Source: [S. M. Boca, L. Huang and N. A. Rosenberg, *On the heterozygosity of an admixed
population* (§3, Proposition 4, Theorem 5 and Corollary 6)][boca2020heterozygosity]. -/
theorem_wanted maximum_admixed_heterozygosity_over_simplex {K : ℕ} :
    (∀ {J : ℕ} (source : Fin K → StdSimplex ℝ (Fin J)),
      let P := sourceMatrix source
      let A := admixtureMatrix source
      let H := admixedHeterozygosity source
      let IsMax : StdSimplex ℝ (Fin K) → Prop := fun w =>
        ∀ v : StdSimplex ℝ (Fin K), H v.weights ≤ H w.weights
      let s : Finset (Fin K) → ℝ := fun S =>
        let PS := P.submatrix id ((↑) : S → Fin K)
        1 ⬝ᵥ ((PSᵀ * PS)⁻¹ *ᵥ 1)
      let γstar : Fin K → ℝ := fun k => ((Pᵀ * P)⁻¹ *ᵥ 1) k / s Finset.univ
      (∀ k, H (Pi.single k 1) = populationGeneDiversity (source k).weights) ∧
      (∀ w, IsMax w → (Finset.univ.filter fun k => (w.weights : Fin K → ℝ) k ≠ 0).Nonempty) ∧
      (P.rank = K →
        (s Finset.univ ≠ 1 → γstar = fun k => (A⁻¹ *ᵥ 1) k / (1 ⬝ᵥ (A⁻¹ *ᵥ 1))) ∧
        ((∃ w : StdSimplex ℝ (Fin K), (w.weights : Fin K → ℝ) = γstar) →
          (∀ v : StdSimplex ℝ (Fin K), H v.weights ≤ H γstar) ∧
          H γstar = 1 - 1 / s Finset.univ ∧
          (s Finset.univ ≠ 1 → H γstar = 1 / (1 ⬝ᵥ (A⁻¹ *ᵥ 1)))) ∧
        ((¬ ∃ w : StdSimplex ℝ (Fin K), (w.weights : Fin K → ℝ) = γstar) →
          ∀ w, IsMax w → ∃ k, w.weights k = 0) ∧
        (0 < K → ∃! w, IsMax w) ∧
        ((∀ S : Finset (Fin K), S.Nonempty → s S ≠ 1) →
          ∀ w, IsMax w →
            let γ : Fin K → ℝ := w.weights
            let S := Finset.univ.filter fun k => γ k ≠ 0
            let AS := A.submatrix ((↑) : S → Fin K) ((↑) : S → Fin K)
            ∀ k : S, γ k = (AS⁻¹ *ᵥ 1) k / (1 ⬝ᵥ (AS⁻¹ *ᵥ 1))))) ∧
    (2 ≤ K →
      (∃ (J : ℕ) (source : Fin K → StdSimplex ℝ (Fin J)), (sourceMatrix source).rank = K ∧
        ∃ γ : StdSimplex ℝ (Fin K), ∀ k,
          populationGeneDiversity (source k).weights < admixedHeterozygosity source γ.weights) ∧
      ∃ (J : ℕ) (source : Fin K → StdSimplex ℝ (Fin J)), (sourceMatrix source).rank = K ∧
        ∀ γ : StdSimplex ℝ (Fin K), ¬ ∀ k,
          populationGeneDiversity (source k).weights < admixedHeterozygosity source γ.weights)

end WantedExt.Biology.PopulationGenetics.AdmixedHeterozygosity
