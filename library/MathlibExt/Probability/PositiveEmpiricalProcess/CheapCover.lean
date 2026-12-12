/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PositiveEmpiricalProcess.Basic

import MathlibExt.Probability.PositiveEmpiricalProcess.MultisetCover
import MathlibExt.Probability.PositiveEmpiricalProcess.TupleCounts

/-!
# Cheap covers of large scores

The multiset analogue of the Park–Pham theorem on selector processes: the count multisets of
$N$ samples whose score is a large multiple of an upper bound for the expected score admit a
cover of small total cost.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Cheap covers of large scores.** Let $\mu$ be a probability vector on a finite type
$\Omega$, $N > 0$ and $\Lambda$ a finite set of nonnegative weight functions on $\Omega$. For a
multiset $W$ on $\Omega$ let
$\operatorname{score}(W) = \max_{\lambda \in \Lambda} \sum_x W(x) \lambda(x)$ ($0$ if $\Lambda$ is
empty), and for $y \in \Omega^N$ let $\operatorname{count} y$ be its count multiset,
$(\operatorname{count} y)(x) = \#\{j : y_j = x\}$. Let $\theta > 0$ with
$\sum_{y \in \Omega^N} \prod_j \mu(y_j) \operatorname{score}(\operatorname{count} y) \le \theta$.
Then there is a finite set $\mathcal{G}$ of multisets such that the count multiset
of every $y \in \Omega^N$ with score at least $1024 \theta$ contains a member of $\mathcal{G}$,
and $\sum_{G \in \mathcal{G}} \prod_x (e N \mu(x))^{G(x)} / G(x)! \le 1/2$.

Source: J. Park and H. T. Pham, *On a conjecture of Talagrand on selector processes and a
consequence on positive empirical processes*, Ann. of Math. 199 (2024), Theorem 3.1 (states a cover
of every multiset whose score is at least $L$ times the expected score, for some constant $L > 0$
and any collection of nonnegative weights); the source does not state the constant $1024$ or the
form with an upper bound $\theta$ of the expected score. -/
public theorem exists_cheap_cover {μ : Ω → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {N : ℕ} (hN : 0 < N) (Λ : Finset (Ω → ℝ≥0)) {θ : ℝ} (hθ : 0 < θ)
    (hE : ∑ y : Fin N → Ω, (∏ j, μ (y j)) * (score Λ (count y) : ℝ) ≤ θ) :
    ∃ 𝒢 : Finset (Ω → ℕ),
      (∀ y : Fin N → Ω, 1024 * θ ≤ score Λ (count y) → ∃ G ∈ 𝒢, G ≤ count y) ∧
      ∑ G ∈ 𝒢, coverCost μ N G ≤ 1 / 2 := by
  by_cases hΛ : Λ.Nonempty
  swap
  · refine ⟨∅, fun y hy ↦ ?_, by simp⟩
    have h0 : score Λ (count y) = 0 := by
      simp [score, Finset.not_nonempty_iff_eq_empty.1 hΛ]
    rw [h0, NNReal.coe_zero] at hy
    linarith
  -- Step 1: the average score over tuples of length `64 * N` is at most `64 * θ`.
  have hEM : ∑ y : Fin (64 * N) → Ω, (∏ j, μ (y j)) * (score Λ (count y) : ℝ) ≤ 64 * θ := by
    have h := sum_prod_mul_count_le_mul hμ0 hμ1 (fun W ↦ (score Λ W : ℝ))
      (fun A B ↦ by exact_mod_cast score_add_le Λ A B) 64 N (by norm_num)
    beta_reduce at h
    push_cast at h
    linarith
  rw [sum_prod_mul_eq_sum_multinomialMass μ (64 * N) fun W ↦ (score Λ W : ℝ)] at hEM
  -- Step 2: by Markov's inequality the multisets of score below `128 * θ` carry mass `≥ 1/2`.
  set bad := (piAntidiag univ (64 * N)).filter fun W ↦ (score Λ W : ℝ) < 128 * θ with hbad_def
  have htot : ∑ W ∈ piAntidiag univ (64 * N), multinomialMass μ (64 * N) W = 1 := by
    rw [sum_multinomialMass, hμ1, one_pow]
  have hmass : 1 / 2 ≤ ∑ W ∈ bad, multinomialMass μ (64 * N) W := by
    have hgood : 128 * θ * ∑ W ∈ (piAntidiag univ (64 * N)).filter
        (fun W ↦ ¬ (score Λ W : ℝ) < 128 * θ), multinomialMass μ (64 * N) W ≤ 64 * θ := by
      refine le_trans ?_ hEM
      rw [mul_sum]
      refine le_trans (sum_le_sum fun W hW ↦ ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun W _ _ ↦ mul_nonneg (multinomialMass_nonneg hμ0 _ _)
          (NNReal.coe_nonneg _))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (not_lt.1 (mem_filter.1 hW).2)
        (multinomialMass_nonneg hμ0 _ _)
    have hsplit := sum_filter_add_sum_filter_not (piAntidiag univ (64 * N))
      (fun W ↦ (score Λ W : ℝ) < 128 * θ) (multinomialMass μ (64 * N))
    rw [htot] at hsplit
    nlinarith
  -- Step 3: the large multisets of size `N`, each with a weight attaining its score.
  have hl : ∀ S : Ω → ℕ, ∃ l ∈ Λ, score Λ S = ∑ x, (S x : ℝ≥0) * l x :=
    fun S ↦ Finset.exists_mem_eq_sup Λ hΛ _
  choose l hlΛ hlS using hl
  have hlS' : ∀ S : Ω → ℕ, (score Λ S : ℝ) = ∑ x, (S x : ℝ) * (l S x : ℝ) := fun S ↦ by
    rw [hlS S]
    push_cast
    rfl
  have hle : ∀ S W : Ω → ℕ, ∑ x, (W x : ℝ) * (l S x : ℝ) ≤ score Λ W := fun S W ↦ by
    have h : ∑ x, (W x : ℝ≥0) * l S x ≤ score Λ W :=
      le_sup (f := fun l ↦ ∑ x, (W x : ℝ≥0) * l x) (hlΛ S)
    exact_mod_cast h
  set F := (piAntidiag univ N).filter fun S ↦ 512 * θ ≤ (score Λ S : ℝ) with hF_def
  have hsize : ∀ W ∈ bad, ∑ x, W x = 64 * N := fun W hW ↦
    (mem_piAntidiag.1 (mem_filter.1 hW).1).1
  have hbad : ∀ W ∈ bad, ∀ U ∈ F,
      2 * ∑ x, (min (W x) (U x) : ℝ) * (l U x : ℝ) < ∑ x, (U x : ℝ) * (l U x : ℝ) := by
    intro W hW U hU
    have hWs := (mem_filter.1 hW).2
    have hUs := (mem_filter.1 hU).2
    have hmin : ∑ x, (min (W x) (U x) : ℝ) * (l U x : ℝ) ≤ ∑ x, (W x : ℝ) * (l U x : ℝ) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (by simp) (NNReal.coe_nonneg _)
    have := hle U W
    rw [← hlS' U]
    linarith
  -- Step 4: the cover from the bad multisets.
  obtain ⟨G, hG, hcost⟩ := exists_cheap_cover_of_bad_mass hμ0 hμ1 hN (le_refl 64) F
    (fun U x ↦ (l U x : ℝ)) (fun U x ↦ NNReal.coe_nonneg _) bad hsize hmass hbad
  refine ⟨G, fun y hy ↦ hG _ ?_, hcost⟩
  refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨sum_count y, fun _ _ ↦ mem_univ _⟩, ?_⟩
  linarith

end MathlibExt.PositiveEmpiricalProcess
