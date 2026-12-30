/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.FStatistics
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Admixed heterozygosity is at least the smallest source heterozygosity

Take `K ≥ 2` source distributions `p k` on `J ≥ 2` allelic types, with heterozygosity
`H(x) = 1 - ∑ j, x j ^ 2`. `admixed_heterozygosity_ge_min_source`: for every vector `γ` of
admixture fractions, the heterozygosity `H(P γ)` of the admixed population is at least the
smallest source heterozygosity `min_k H(p k)`, with equality at each vertex of the simplex that
puts all weight on a source of smallest heterozygosity.
-/

public section

namespace Domains.Biology.PopulationStructure.AdmixedHeterozygosity

open Convexity Matrix
open MathlibExt.Biology.PopulationGenetics.FStatistics (meanFreq hetSub hetTotal
  hetSub_le_hetTotal)

/-- **Admixed heterozygosity is at least the smallest source heterozygosity.** Take $J \ge 2$
allelic types and $K \ge 2$ arbitrary source distributions $p_1, \dots, p_K$ on them, with no rank
or coverage condition, write $P$ for the matrix with columns $p_k$, $H(x) = 1 - \sum_j x_j^2$ and
$H_k = H(p_k)$, and let $H_m = \min_k H_k$. For every vector $\gamma$ of admixture fractions,
nonnegative and summing to one,

$$H(P\gamma) \ge H_m,$$

with equality at each vertex of the simplex that puts all weight on a source $k$ with
$H_k = H_m$. No admixture is less heterozygous than its least heterozygous source.

The bounds $J \ge 2$ and $K \ge 2$ are the page's setting; the proof does not use them, since it
bounds $H(P\gamma)$ below by the $\gamma$-weighted mean of the $H_k$, which needs no lower bound on
the numbers of types or sources.

Source: as stated on the repository page `graph/roadmap/Biology/population-structure/`
`diversity-and-ancestry-of-admixed-populations/heterozygosity-of-admixed-populations/`
`admixed-heterozygosity-is-at-least-the-least-source-heterozygosity.md`, which credits
[S. M. Boca, L. Huang and N. A. Rosenberg, *On the heterozygosity of an admixed population*
(author manuscript PMC7710588: Section 3.1, Proposition 3 and its proof, within the admixture
model of Section 2.4; the tie remark; and the closing paragraph of Section
3.1)][boca2020heterozygosity] (not read; unverified).
-/
theorem admixed_heterozygosity_ge_min_source {J K : ℕ} (_hJ : 2 ≤ J) (_hK : 2 ≤ K)
    (source : Fin K → StdSimplex ℝ (Fin J)) :
    let p : Fin K → Fin J → ℝ := fun k => (source k).weights
    let P := (Matrix.of p)ᵀ
    let het := fun x : Fin J → ℝ => 1 - ∑ j, x j ^ 2
    let H := fun k => het (p k)
    (∀ weights : StdSimplex ℝ (Fin K),
        let γ : Fin K → ℝ := weights.weights
        (⨅ k, H k) ≤ het (P *ᵥ γ)) ∧
      ∀ k, H k = ⨅ k', H k' →
        het (P *ᵥ ((StdSimplex.single k : StdSimplex ℝ (Fin K)).weights : Fin K → ℝ)) =
          ⨅ k', H k' := by
  intro p P het H
  have hp1 : ∀ k, ∑ j, p k j = 1 := fun k => (source k).total_of_fintype
  -- The admixed frequency of type `j` is the mean of the source frequencies of `j`.
  have hmul : ∀ (γ : Fin K → ℝ) (j : Fin J), (P *ᵥ γ) j = meanFreq γ fun k => p k j := by
    intro γ j
    simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, meanFreq]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨fun w => ?_, fun k hk => ?_⟩
  · intro γ
    have hγ0 : ∀ k, 0 ≤ γ k := fun k => w.weights_nonneg k
    have hγ1 : ∑ k, γ k = 1 := w.total_of_fintype
    -- Summing the Wahlund effect over the types bounds the mean source heterozygosity.
    have hW : ∑ j, hetSub γ (fun k => p k j) ≤ ∑ j, hetTotal γ (fun k => p k j) :=
      Finset.sum_le_sum fun j _ => hetSub_le_hetTotal γ _ hγ0 hγ1
    have hL : ∑ j, hetSub γ (fun k => p k j) = 2 * ∑ k, γ k * H k := by
      simp only [hetSub]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : ∑ j, γ k * (2 * p k j * (1 - p k j)) =
          2 * γ k * ∑ j, p k j - 2 * γ k * ∑ j, p k j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hp1 k]
      simp only [H, het]
      ring
    have hsum : ∑ j, (P *ᵥ γ) j = 1 := by
      simp only [hmul, meanFreq]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hp1, mul_one, hγ1]
    have hR : ∑ j, hetTotal γ (fun k => p k j) = 2 * het (P *ᵥ γ) := by
      simp only [hetTotal, ← hmul]
      have h2 : ∑ j, 2 * (P *ᵥ γ) j * (1 - (P *ᵥ γ) j) =
          2 * ∑ j, (P *ᵥ γ) j - 2 * ∑ j, (P *ᵥ γ) j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hsum]
      simp only [het]
      ring
    -- The mean source heterozygosity is at least the smallest one.
    have hmin : (⨅ k, H k) ≤ ∑ k, γ k * H k := by
      calc (⨅ k, H k) = ∑ k, γ k * ⨅ k', H k' := by rw [← Finset.sum_mul, hγ1, one_mul]
        _ ≤ ∑ k, γ k * H k := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range H) k) (hγ0 k)
    linarith
  · -- At the vertex for source `k` the admixed population is source `k` itself.
    have hv : (P *ᵥ ((StdSimplex.single k : StdSimplex ℝ (Fin K)).weights : Fin K → ℝ)) = p k := by
      ext j
      simp [P, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [hv]
    exact hk

end Domains.Biology.PopulationStructure.AdmixedHeterozygosity
