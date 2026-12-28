/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shamir's problem (Erdős Problem 747)

Erdős Problem 747 (Shamir): how large should `ℓ(n)` be such that, almost surely, a random
`3`-uniform hypergraph on `3n` vertices with `ℓ(n)` edges must contain `n` vertex-disjoint edges?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.Combinatorics.Shamir.Supercritical
import MathlibExt.Combinatorics.Shamir.Subcritical
import MathlibExt.Combinatorics.Shamir.Median

@[expose] public section

namespace MathlibExt.Combinatorics.ShamirPerfectMatchingThresholdErdosProblem747Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #747, https://www.erdosproblems.com/747 (status
SOLVED). UnsolvedMath record UM-30007009 (`EP-747`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The random hypergraph is uniform over the `ℓ`-element sets of triples of `Fin (3n)`, so the
probability is a ratio of counts. "Almost surely" is probability tending to `1`. The answer, a
threshold `∼ n log n`, is stated as two targets: Kahn's theorem (probability `→ 1` at `⌈(1 + ε) n
log n⌉` edges), and the threshold `ℓ_c(n)`, the least `ℓ` with probability at least `1/2` (Kahn's
definition), satisfies `ℓ_c(n) / (n log n) → 1` (natural logarithm; `n log n` and `(3n/3) log(3n)`
are asymptotic).
-/

open Filter Topology

open Classical in
/-- **Probability of a perfect matching in a random $3$-uniform hypergraph.** For natural numbers
$n$ and $\ell$, let $T$ be the set of $3$-element subsets of $\{0, 1, \dots, 3n - 1\}$. This is the
proportion of the $\ell$-element subsets $E \subseteq T$ that contain $n$ pairwise disjoint
triples, that is, the probability that the uniformly random $3$-uniform hypergraph on $3n$
vertices with $\ell$ edges has a perfect matching. When $\ell > \binom{3n}{3}$ there is no such
hypergraph and the value is $0$. -/
noncomputable def matchingProbability (n ℓ : ℕ) : ℝ :=
  (((Finset.univ.filter fun e : Finset (Fin (3 * n)) => e.card = 3).powersetCard ℓ).filter
      fun E => ∃ M : Finset (Finset (Fin (3 * n))), M ⊆ E ∧ M.card = n ∧
        (M : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id).card /
    ((Finset.univ.filter fun e : Finset (Fin (3 * n)) => e.card = 3).powersetCard ℓ).card

/-- **Statement of the upper half of Shamir's problem.** The proposition that for every real
$\varepsilon > 0$, the probability that the uniformly random $3$-uniform hypergraph on $3n$
vertices with $\lceil (1 + \varepsilon) n \log n \rceil$ edges has a perfect matching ($n$
pairwise disjoint edges) tends to $1$ as $n \to \infty$, where $\log$ is the natural logarithm.

Erdős Problem 747 (Shamir's problem) asks for the number $\ell(n)$ of edges at which a perfect
matching becomes almost sure; this is the upper half of the answer $\ell(n) \sim n \log n$. -/
def matchingAboveThreshold : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => matchingProbability n ⌈(1 + ε) * n * Real.log n⌉₊) atTop (𝓝 1)

/-- **Threshold for a perfect matching in a random $3$-uniform hypergraph.** For a natural number
$n$, the threshold $\ell_c(n)$ is the least natural number $\ell$ such that the uniformly random
$3$-uniform hypergraph on $3n$ vertices with $\ell$ edges has a perfect matching ($n$ pairwise
disjoint edges) with probability at least $1/2$.

The set of such $\ell$ is nonempty: with all triples present the probability is $1$. -/
noncomputable def matchingThreshold (n : ℕ) : ℕ :=
  sInf {ℓ | 1 / 2 ≤ matchingProbability n ℓ}

/-- **Statement of Shamir's problem: the matching threshold is asymptotic to $n \log n$.** Let
$\ell_c(n)$ be the least number $\ell$ such that the uniformly random $3$-uniform hypergraph on
$3n$ vertices with $\ell$ edges has a perfect matching with probability at least $1/2$. The
proposition that $\ell_c(n) / (n \log n) \to 1$ as $n \to \infty$, where $\log$ is the natural
logarithm.

This is the answer to Erdős Problem 747 (Shamir's problem). -/
def matchingThresholdAsymptotic : Prop :=
  Tendsto (fun n : ℕ => (matchingThreshold n : ℝ) / (n * Real.log n)) atTop (𝓝 1)

open Finset MathlibExt.Combinatorics.Shamir

private lemma triple_set (n : ℕ) : (univ.filter fun e : Finset (Fin (3 * n)) => e.card = 3) =
    (univ : Finset (Fin (3 * n))).powersetCard 3 := by
  ext e
  simp

private lemma matching_covers {n k : ℕ} {E : Finset (Finset (Fin (3 * n)))}
    (hE : E ∈ ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard k)
    {M : Finset (Finset (Fin (3 * n)))} (hME : M ⊆ E) (hm : M.card = n)
    (hd : (M : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id) :
    (univ : Finset (Fin (3 * n))) \ E.biUnion id = ∅ := by
  have hcard : (M.biUnion id).card = 3 * n := by
    rw [card_biUnion hd]
    calc
      _ = ∑ _e ∈ M, 3 := sum_congr rfl fun e he => (mem_powersetCard.mp
        ((mem_powersetCard.mp hE).1 (hME he))).2
      _ = 3 * n := by simp [hm, Nat.mul_comm]
  have hall : M.biUnion id = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simp [hcard])
  apply sdiff_eq_empty_iff_subset.mpr
  rw [← hall]
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨e, hME he, hxe⟩

private lemma matching_subcritical {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Tendsto (fun n : ℕ => matchingProbability n ⌊(1 - ε) * n * Real.log n⌋₊) atTop (𝓝 0) := by
  classical
  let P := fun (n : ℕ) (E : Finset (Finset (Fin (3 * n)))) => ∃ M : Finset (Finset (Fin (3 * n))),
    M ⊆ E ∧ M.card = n ∧ (M : Set (Finset (Fin (3 * n)))).PairwiseDisjoint id
  have hcover : ∀ n k E, E ∈ ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard k →
      P n E → (univ : Finset (Fin (3 * n))) \ E.biUnion id = ∅ := by
    rintro n k E hE ⟨M, hME, hm, hd⟩
    exact matching_covers hE hME hm hd
  have hlim := subcritical_cover P hcover (sub_pos.mpr hε') (by linarith)
  apply hlim.congr'
  filter_upwards with n
  unfold matchingProbability
  rw [triple_set n]
  dsimp only
  congr 2
  apply congrArg Finset.card
  ext E
  simp only [mem_filter, P]

private lemma median_of_above (h : matchingAboveThreshold) : matchingThresholdAsymptotic := by
  classical
  let cap := fun n => (univ.filter fun e : Finset (Fin (3 * n)) => e.card = 3).card
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := hnat.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hnat)
  apply median_ratio_of_limits matchingProbability (fun n => n * Real.log n) ht cap
  · intro n k hk
    unfold matchingProbability
    rw [card_powersetCard, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, div_zero]
  · intro n i j hij hj
    unfold matchingProbability
    apply layerDensity_mono _ _ _ hij hj
    rintro A B hAB ⟨M, hMA, hm, hd⟩
    exact ⟨M, hMA.trans hAB, hm, hd⟩
  · intro d hd hd'
    simpa only [mul_assoc] using matching_subcritical hd hd'
  · intro d hd
    simpa only [mul_assoc] using h d hd

-- The event used by the deletion process equals the frozen one on every layer, feasible or not.
private lemma frozenLayer_eq (n m : ℕ) : matchingProbability n m = perfectLayerProbability n m := by
  classical
  let V := (univ : Finset (Fin (3 * n)))
  have hK : (univ.filter fun e : Finset (Fin (3 * n)) => e.card = 3) = V.powersetCard 3 := by
    ext e; simp [V]
  unfold matchingProbability perfectLayerProbability
  rw [hK]
  congr 2
  apply congrArg Finset.card
  ext H
  simp only [mem_filter]
  apply and_congr_right
  intro hH
  have htr (e : Finset (Fin (3 * n))) (he : e ∈ H) : e.card = 3 :=
    (mem_powersetCard.mp ((mem_powersetCard.mp hH).1 he)).2
  constructor
  · rintro ⟨M, hMH, hm, hd⟩
    have hsum : (M.biUnion id).card = 3 * n := by
      rw [card_biUnion hd]
      have h3 (e : Finset (Fin (3 * n))) (he : e ∈ M) : (id e).card = 3 := htr e (hMH he)
      rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, Nat.cast_id, hm, Nat.mul_comm]
    refine ⟨M, mem_matchings.mpr ⟨hMH, hd, eq_of_subset_of_card_le (subset_univ _) ?_⟩⟩
    simp [hsum]
  · rintro ⟨M, hM⟩
    exact ⟨M, (mem_matchings.mp hM).1, size_of_triple_matching (by simp) htr hM,
      (mem_matchings.mp hM).2.1⟩

/--
**Kahn's theorem on Shamir's problem, upper half.** For every real $\varepsilon > 0$, the
probability that the uniformly random $3$-uniform hypergraph on $3n$ vertices with
$\lceil (1 + \varepsilon) n \log n \rceil$ edges has a perfect matching ($n$ pairwise disjoint
edges) tends to $1$ as $n \to \infty$, where $\log$ is the natural logarithm.

Source: T. F. Bloom, Erdős Problems, Problem #747,
https://www.erdosproblems.com/747 (status SOLVED); resolution: J. Kahn, Asymptotics for Shamir's
problem, Adv. Math. 422 (2023), Paper 109019, Theorem 1 of arXiv:1909.06834 (abstract; Theorem 1.2
in the text): for fixed r ≥ 3, ε > 0 and M > (1 + ε)(n/r) log n, the random M-edge r-graph on [n]
has a perfect matching with probability → 1; Section 1: the threshold M_c, the least M for which the
probability of a perfect matching is at least 1/2, satisfies M_c ∼ (n/r) log n ('In this paper we
show that the asymptotics of the threshold are as expected'); erdosproblems.com/747: the threshold
is ∼ n log n, https://arxiv.org/abs/1909.06834.
-/
theorem matchingAboveThreshold_holds : matchingAboveThreshold := by
  intro ε hε
  simpa only [frozenLayer_eq] using supercritical_matching hε

/--
**Kahn's theorem: the threshold in Shamir's problem is asymptotic to $n \log n$.** Let $\ell_c(n)$
be the least number $\ell$ such that the uniformly random $3$-uniform hypergraph on $3n$ vertices
with $\ell$ edges has a perfect matching with probability at least $1/2$. Then
$\ell_c(n) / (n \log n) \to 1$ as $n \to \infty$, where $\log$ is the natural logarithm.

Source:
T. F. Bloom, Erdős Problems, Problem #747, https://www.erdosproblems.com/747 (status SOLVED);
resolution: J. Kahn, Asymptotics for Shamir's problem, Adv. Math. 422 (2023), Paper 109019, Theorem
1 of arXiv:1909.06834 (abstract; Theorem 1.2 in the text): for fixed r ≥ 3, ε > 0 and M > (1 +
ε)(n/r) log n, the random M-edge r-graph on [n] has a perfect matching with probability → 1; Section
1: the threshold M_c, the least M for which the probability of a perfect matching is at least 1/2,
satisfies M_c ∼ (n/r) log n ('In this paper we show that the asymptotics of the threshold are as
expected'); erdosproblems.com/747: the threshold is ∼ n log n, https://arxiv.org/abs/1909.06834.
-/
theorem matchingThresholdAsymptotic_holds : matchingThresholdAsymptotic :=
  median_of_above matchingAboveThreshold_holds

end MathlibExt.Combinatorics.ShamirPerfectMatchingThresholdErdosProblem747Wanted
