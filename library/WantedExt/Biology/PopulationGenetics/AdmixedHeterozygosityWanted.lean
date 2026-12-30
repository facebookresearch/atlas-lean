/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Domains.Biology.PopulationGenetics.FstMostFrequentAllele
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Heterozygosity of an admixed population

The columns of the frequency matrix are probability vectors. The pairwise fixation index
uses `FstMostFrequentAllele.fst` on the two selected columns with equal weights.
-/

open Convexity Matrix
open Domains.Biology.PopulationGenetics

namespace WantedExt.Biology.PopulationGenetics.AdmixedHeterozygosity

/-- **Heterozygosity of an admixed population.** The ATLAS page attributes the following to
Boca, Huang and Rosenberg. Take $K$ source distributions $p_k$ on $J$ allelic types. The bounds
$J,K\ge 2$ retain the source setting even for identities that make sense in smaller dimensions.
Write $P$ for the matrix with columns $p_k$, $H(p)=1-\sum_j p_j^2$, $H_k=H(p_k)$,
and $C_{k\ell}=1-p_k\cdot p_\ell$.
For independent draws from sources $k,\ell$, the mismatch probability is $C_{k\ell}$, with
$C_{kk}=H_k$.

In the source model every type occurs in at least one source and $P$ has rank $K$, so $K\le J$.
For any probability vector $\gamma$ of admixture fractions the page gives

$$H(P\gamma)=\sum_k\gamma_k^2 H_k+2\sum_{k<\ell}\gamma_k\gamma_\ell C_{k\ell}
=\gamma^\top A\gamma,\qquad A=(C_{k\ell})=\mathbf 1\mathbf 1^\top-P^\top P.$$

For distinct indices $k,\ell$, put $C=C_{k\ell}$. The page states that $C>0$ exactly when
the sources are not the same point mass. In this case, for $H_S=(H_k+H_\ell)/2$ and
$H_T=H((p_k+p_\ell)/2)$, it gives $H_T=(H_k+H_\ell+2C)/4>0$ and the pairwise index
$F=(H_T-H_S)/H_T=(2C-H_k-H_\ell)/(2C+H_k+H_\ell)$. If $F<1$ then
$C=H_S(1+F)/(1-F)$. If $F=1$ then $H_k=H_\ell=0$, $C=1$, and the sources are point masses
on distinct types.

Source: [S. M. Boca, L. Huang and N. A. Rosenberg, *On the heterozygosity of an admixed
population* (PMC7710588, §§2.1–2.4, Definitions 1–2, Eqs. 1–4, 6–9 and 11, Appendix 2, proof
of Corollary 9) (not read; unverified)][boca2020heterozygosity]. -/
theorem_wanted admixed_heterozygosity_and_pairwise_fst {J K : ℕ} (_hJ : 2 ≤ J) (_hK : 2 ≤ K)
    (source : Fin K → StdSimplex ℝ (Fin J)) :
    let p : Fin K → Fin J → ℝ := fun k => (source k).weights
    let P := (Matrix.of p)ᵀ
    let het := fun x : Fin J → ℝ => 1 - ∑ j, x j ^ 2
    let H := fun k => het (p k)
    let A := Matrix.of fun k ℓ => 1 - p k ⬝ᵥ p ℓ
    (∀ k ℓ, A k ℓ = ∑ i, ∑ j with j ≠ i, p k i * p ℓ j) ∧
    (∀ k, A k k = H k) ∧
    (P.rank = K → (∀ j, ∃ k, 0 < p k j) →
      K ≤ J ∧ A = vecMulVec 1 1 - Pᵀ * P ∧
      ∀ weights : StdSimplex ℝ (Fin K),
        let γ : Fin K → ℝ := weights.weights
        het (P *ᵥ γ) = (∑ k, γ k ^ 2 * H k) +
          2 * ∑ k, ∑ ℓ with k < ℓ, γ k * γ ℓ * A k ℓ ∧
        het (P *ᵥ γ) = γ ⬝ᵥ (A *ᵥ γ)) ∧
    ∀ k ℓ, k ≠ ℓ →
      let C := A k ℓ
      (0 < C ↔ ¬ ∃ j, source k = .single j ∧ source ℓ = .single j) ∧
      (0 < C →
        let HT := het fun j => (p k j + p ℓ j) / 2
        let HS := (H k + H ℓ) / 2
        let F := FstMostFrequentAllele.fst ![p k, p ℓ]
        HT = (H k + H ℓ + 2 * C) / 4 ∧ 0 < HT ∧
        F = (HT - HS) / HT ∧ F = (2 * C - H k - H ℓ) / (2 * C + H k + H ℓ) ∧
        (F < 1 → C = HS * ((1 + F) / (1 - F))) ∧
        (F = 1 → H k = 0 ∧ H ℓ = 0 ∧ C = 1 ∧
          ∃ i j, i ≠ j ∧ source k = .single i ∧ source ℓ = .single j))

end WantedExt.Biology.PopulationGenetics.AdmixedHeterozygosity
