/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Distributions.ExtendedHypergeometric
import MathlibExt.Data.Finset.PowersetCardOverlap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Log-odds affinity under the extended hypergeometric model

Two species on $N$ sites (Mainali and Slud): species $A$ occupies a uniformly random set of $m_A$
sites, and species $B$ then occupies each site independently, with probability $p_1$ where $A$ is
present and $p_2$ where it is not (`urnProb`). Given that $B$ occupies $m_B$ sites, the number $X$
of sites that both species occupy follows the extended hypergeometric distribution
`ProbabilityTheory.extHypergeom` of `MathlibExt.Probability.Distributions.ExtendedHypergeometric`
with the log odds ratio $\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$, the affinity of the two
species. That module proves the properties of the distribution on which the median interval and
the test-inverted confidence intervals of the source rest, and
`ProbabilityTheory.logLinear_odds_ratio` of `MathlibExt.Probability.OddsRatio` relates the log odds
ratio to the interaction terms of log-linear models.

## Main results

- `urnProb_nonneg` and `urnProb_univ`: for $0 \le p_1, p_2 \le 1$ the urn gives every event a
  nonnegative value, and for $m_A \le N$ its masses sum to $1$.
- `urn_conditional_law`: the urn's masses sum to $1$, and the conditional law of $X$ given
  $|B| = m_B$ is the extended hypergeometric distribution with parameter $\alpha$, the same for
  every $p_1, p_2$ with the same $\alpha$ and with the roles of $A$ and $B$ swapped.

## Notes

For $m_A \le N$ and $0 \le p_1, p_2 \le 1$ the masses of `urnProb` are nonnegative and sum to $1$,
so they make the pairs $(A, B)$ of sets of sites a finite probability space; the conditional
probabilities are ratios of its probabilities.

## References

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of
  affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
  ONE 20(1) (2025), e0316650, https://doi.org/10.1371/journal.pone.0316650, section "Models,
  parameters and intervals": "The parameter" ((1) and (2)).
-/

@[expose] public section

namespace Domains.Biology.Ecology.CooccurrenceAffinity

open Finset Real
open ProbabilityTheory (extHypergeom extHypergeom_comm)

/-! ### The urn model -/

section Urn

variable {N : ℕ}

/-- **The urn model of co-occurrence.** For natural numbers $N$, $m_A$ and reals $p_1$, $p_2$, the
urn model on the $N$ sites $\{0, 1, \dots, N - 1\}$ gives an outcome $(A, B)$, a pair of sets of
sites, the mass $\binom{N}{m_A}^{-1}\prod_{i}\pi_i(A, B)$ when $|A| = m_A$, and $0$ otherwise, where
the product runs over the $N$ sites, $\pi_i(A, B)$ is $p_1$ or $1 - p_1$ for a site $i \in A$ as
$i \in B$ or not, and $p_2$ or $1 - p_2$ for a site $i \notin A$ as $i \in B$ or not. For an event
$E$, a relation between the two sets, the value at $E$ is the sum of the masses of the outcomes
$(A, B)$ with $E(A, B)$. For $m_A \le N$ and $0 \le p_1, p_2 \le 1$ the masses are nonnegative and
sum to $1$, they are the probabilities of the outcomes in the model in which species $A$ occupies a
uniformly random set of $m_A$ sites and species $B$ then occupies each site independently, with
probability $p_1$ where $A$ is present and $p_2$ where it is not, and the value at $E$ is the
probability of $E$ in that model.

Source: introduced here, for the model of K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R
package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive
errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", which is
defined there for two species, the second occupying a site with probability $p_1$ or $p_2$ as the
first is present there or not. -/
noncomputable def urnProb (N mA : ℕ) (p₁ p₂ : ℝ)
    (E : Finset (Fin N) → Finset (Fin N) → Prop) [DecidableRel E] : ℝ :=
  ∑ A ∈ (univ : Finset (Fin N)).powersetCard mA, ∑ B : Finset (Fin N),
    if E A B then (N.choose mA : ℝ)⁻¹ *
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
    else 0

-- The mass of an outcome, by the sizes of the four cells of the table.
private theorem site_prod (A B : Finset (Fin N)) (p₁ p₂ : ℝ) :
    ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
      p₁ ^ (B ∩ A).card * (1 - p₁) ^ (A.card - (B ∩ A).card) * p₂ ^ (B.card - (B ∩ A).card) *
        (1 - p₂) ^ (N - A.card - (B.card - (B ∩ A).card)) := by
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_ite, prod_const, prod_const, prod_const,
    prod_const]
  have h1 : ((univ.filter fun i => i ∈ A).filter fun i => i ∈ B) = B ∩ A := by
    ext i; simp [and_comm]
  have h2 : ((univ.filter fun i => i ∈ A).filter fun i => i ∉ B).card = A.card - (B ∩ A).card := by
    have := card_filter_add_card_filter_not (s := univ.filter fun i => i ∈ A)
      (p := fun i => i ∈ B)
    rw [h1] at this
    have hA : (univ.filter fun i => i ∈ A) = A := by ext i; simp
    rw [hA] at this ⊢
    omega
  have h3 : ((univ.filter fun i => i ∉ A).filter fun i => i ∈ B).card =
      B.card - (B ∩ A).card := by
    have := card_filter_add_card_filter_not (s := B) (p := fun i => i ∈ A)
    have e1 : (B.filter fun i => i ∈ A) = B ∩ A := by ext i; simp
    have e2 : ((univ.filter fun i => i ∉ A).filter fun i => i ∈ B) = B.filter fun i => i ∉ A := by
      ext i; simp [and_comm]
    rw [e1] at this
    rw [e2]
    omega
  have h4 : ((univ.filter fun i => i ∉ A).filter fun i => i ∉ B).card =
      N - A.card - (B.card - (B ∩ A).card) := by
    have := card_filter_add_card_filter_not (s := univ.filter fun i => i ∉ A)
      (p := fun i => i ∈ B)
    have hc : (univ.filter fun i => i ∉ A).card = N - A.card := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
      congr 1
      have : (univ.filter fun i => i ∈ A) = A := by ext i; simp
      rw [this]
    rw [hc, h3] at this
    omega
  rw [h1, h2, h3, h4]
  ring

-- For a fixed `A` of size `m_A`, the mass of the outcomes with `|A ∩ B| = k` and `|B| = m_B`.
private theorem sum_B_joint {mA mB k : ℕ} (A : Finset (Fin N)) (hA : A.card = mA) (hk : k ≤ mB)
    (p₁ p₂ : ℝ) :
    ∑ B : Finset (Fin N), (if (A ∩ B).card = k ∧ B.card = mB then
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
      else 0) =
      (mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k))) := by
  rw [← Finset.sum_filter]
  have hset : (univ.filter fun B : Finset (Fin N) => (A ∩ B).card = k ∧ B.card = mB) =
      ((univ : Finset (Fin N)).powersetCard mB).filter fun B => (B ∩ A).card = k := by
    ext B
    simp [mem_powersetCard, inter_comm, and_comm]
  rw [hset]
  have hconst : ∀ B ∈ ((univ : Finset (Fin N)).powersetCard mB).filter
      (fun B => (B ∩ A).card = k),
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
        p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k)) := by
    intro B hB
    rw [mem_filter, mem_powersetCard] at hB
    rw [site_prod, hB.2, hB.1.2, hA]
  rw [Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul,
    card_filter_powersetCard_inter_eq_choose (subset_univ A) hk, card_univ, Fintype.card_fin,
    hA]
  push_cast
  ring

-- The joint probability of `X = k` and `|B| = m_B`.
private theorem urnProb_joint {mA mB k : ℕ} (hA : mA ≤ N) (hk : k ≤ mB) (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) =
      (mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k))) := by
  unfold urnProb
  have hc : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
  have hterm : ∀ A ∈ (univ : Finset (Fin N)).powersetCard mA,
      (∑ B : Finset (Fin N), if (A ∩ B).card = k ∧ B.card = mB then (N.choose mA : ℝ)⁻¹ *
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
        else 0) =
      (N.choose mA : ℝ)⁻¹ * ((mA.choose k * (N - mA).choose (mB - k) : ℝ) *
        (p₁ ^ k * (1 - p₁) ^ (mA - k) * p₂ ^ (mB - k) * (1 - p₂) ^ (N - mA - (mB - k)))) := by
    intro A hAm
    rw [mem_powersetCard] at hAm
    rw [← sum_B_joint A hAm.2 hk p₁ p₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

-- The probability of `|B| = m_B`, summed over the values of `X`.
private theorem urnProb_marginal {mA mB : ℕ} (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      ∑ j ∈ range (mB + 1), urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) := by
  unfold urnProb
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : B.card = mB
  · have hmem : (A ∩ B).card ∈ range (mB + 1) :=
      mem_range.2 (Nat.lt_succ_of_le (hB ▸ card_le_card inter_subset_right))
    simp only [hB, and_true, ite_true]
    rw [Finset.sum_ite_eq, ite_eq_left hmem]
  · simp [hB]

-- The weight vanishes off the support.
private theorem weight_eq_zero {mA mB : ℕ} (hA : mA ≤ N) {k : ℕ} (hk : k ≤ mB)
    (hk' : k ∉ Icc (mA + mB - N) (min mA mB)) :
    (mA.choose k * (N - mA).choose (mB - k) : ℝ) = 0 := by
  rw [mem_Icc, not_and_or] at hk'
  rcases hk' with h | h
  · have : N - mA < mB - k := by omega
    simp [Nat.choose_eq_zero_of_lt this]
  · have : mA < k := by omega
    simp [Nat.choose_eq_zero_of_lt this]

-- On the support, the site factor is a constant times `r ^ j`, with `r` the odds ratio.
private theorem site_factor_eq {mA mB j : ℕ} {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₁' : p₁ < 1)
    (h₂ : 0 < p₂) (h₂' : p₂ < 1) (hj : j ∈ Icc (mA + mB - N) (min mA mB)) :
    p₁ ^ j * (1 - p₁) ^ (mA - j) * p₂ ^ (mB - j) * (1 - p₂) ^ (N - mA - (mB - j)) =
      (1 - p₁) ^ mA * p₂ ^ mB * (1 - p₂) ^ (N - mA) / (1 - p₂) ^ mB *
        (p₁ * (1 - p₂) / ((1 - p₁) * p₂)) ^ j := by
  rw [mem_Icc] at hj
  have hjA : j ≤ mA := le_trans hj.2 (min_le_left _ _)
  have hjB : j ≤ mB := le_trans hj.2 (min_le_right _ _)
  have hq₁ : (1 - p₁) ≠ 0 := by linarith
  have hq₂ : (1 - p₂) ≠ 0 := by linarith
  rw [pow_sub₀ _ hq₁ hjA, pow_sub₀ _ h₂.ne' hjB, pow_sub₀ _ hq₂ (by omega : mB - j ≤ N - mA),
    pow_sub₀ _ hq₂ hjB, div_pow, mul_pow, mul_pow]
  field_simp

/-- **The masses of the urn model sum to one.** For natural numbers $N$ and $m_A$ with $m_A \le N$
and reals $p_1$, $p_2$, the urn model on the $N$ sites $\{0, 1, \dots, N - 1\}$ gives an outcome
$(A, B)$, a pair of sets of sites, the mass $\binom{N}{m_A}^{-1}\prod_{i}\pi_i(A, B)$ when
$|A| = m_A$, and $0$ otherwise, where the product runs over the $N$ sites, $\pi_i(A, B)$ is $p_1$ or
$1 - p_1$ for a site $i \in A$ as $i \in B$ or not, and $p_2$ or $1 - p_2$ for a site $i \notin A$
as $i \in B$ or not. The masses of all the outcomes sum to $1$.

Source: derived here. -/
theorem urnProb_univ (N mA : ℕ) (hA : mA ≤ N) (p₁ p₂ : ℝ) :
    urnProb N mA p₁ p₂ (fun _ _ => True) = 1 := by
  unfold urnProb
  have hc : (0 : ℝ) < N.choose mA := by exact_mod_cast Nat.choose_pos hA
  have hA1 : ∀ A : Finset (Fin N), ∑ B : Finset (Fin N),
      ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
        1 := by
    intro A
    set a : Fin N → ℝ := fun i => if i ∈ A then p₁ else p₂
    set b : Fin N → ℝ := fun i => if i ∈ A then 1 - p₁ else 1 - p₂
    have hsplit : ∀ B : Finset (Fin N),
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂)) =
          (∏ i ∈ B, a i) * ∏ i ∈ univ \ B, b i := by
      intro B
      have : ∀ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else
          (if i ∈ B then p₂ else 1 - p₂)) = if i ∈ B then a i else b i := by
        intro i; simp only [a, b]; split_ifs <;> rfl
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite]
      congr 1
      · congr 1; ext i; simp
      · congr 1; ext i; simp
    have hab : ∀ i, a i + b i = 1 := fun i => by simp only [a, b]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun B _ => hsplit B, ← Finset.powerset_univ, ← Finset.prod_add,
      Finset.prod_congr rfl fun i _ => hab i, prod_const_one]
  have hterm : ∀ A ∈ (univ : Finset (Fin N)).powersetCard mA,
      (∑ B : Finset (Fin N), if True then (N.choose mA : ℝ)⁻¹ *
        ∏ i, (if i ∈ A then (if i ∈ B then p₁ else 1 - p₁) else (if i ∈ B then p₂ else 1 - p₂))
        else 0) = (N.choose mA : ℝ)⁻¹ := by
    intro A _
    simp only [ite_true]
    rw [← Finset.mul_sum, hA1 A, mul_one]
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, mul_inv_cancel₀ hc.ne']

/-- **The urn model gives every event a nonnegative value.** For natural numbers $N$, $m_A$ and
reals $p_1$, $p_2$ with $0 \le p_1, p_2 \le 1$, the urn model on the $N$ sites
$\{0, 1, \dots, N - 1\}$ gives an outcome $(A, B)$, a pair of sets of sites, the mass
$\binom{N}{m_A}^{-1}\prod_{i}\pi_i(A, B)$ when $|A| = m_A$, and $0$ otherwise, where the product
runs over the $N$ sites, $\pi_i(A, B)$ is $p_1$ or $1 - p_1$ for a site $i \in A$ as $i \in B$ or
not, and $p_2$ or $1 - p_2$ for a site $i \notin A$ as $i \in B$ or not. For every event $E$, a
relation between the two sets, the sum of the masses of the outcomes $(A, B)$ with $E(A, B)$ is
nonnegative.

Source: derived here. -/
theorem urnProb_nonneg (N mA : ℕ) {p₁ p₂ : ℝ} (h₁ : 0 ≤ p₁) (h₁' : p₁ ≤ 1) (h₂ : 0 ≤ p₂)
    (h₂' : p₂ ≤ 1) (E : Finset (Fin N) → Finset (Fin N) → Prop) [DecidableRel E] :
    0 ≤ urnProb N mA p₁ p₂ E := by
  unfold urnProb
  refine Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => ?_
  split_ifs
  · refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
    split_ifs <;> linarith
  · exact le_rfl

private theorem urn_conditional_law' {mA mB : ℕ} (hA : mA ≤ N) {p₁ p₂ : ℝ}
    (h₁ : 0 < p₁)
    (h₁' : p₁ < 1) (h₂ : 0 < p₂) (h₂' : p₂ < 1) (k : ℕ) :
    urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
        urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      extHypergeom N mA mB (log (p₁ * (1 - p₂) / (p₂ * (1 - p₁)))) k := by
  set α := log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) with hα
  set r := p₁ * (1 - p₂) / ((1 - p₁) * p₂) with hr
  have hrpos : 0 < r := by
    have : 0 < 1 - p₁ := by linarith
    have : 0 < 1 - p₂ := by linarith
    positivity
  have hexp : exp α = r := by
    rw [hα, exp_log (by rw [show p₂ * (1 - p₁) = (1 - p₁) * p₂ by ring]; exact hrpos)]
    rw [hr]; ring
  set K := (1 - p₁) ^ mA * p₂ ^ mB * (1 - p₂) ^ (N - mA) / (1 - p₂) ^ mB with hK
  have hKpos : 0 < K := by
    have : 0 < 1 - p₁ := by linarith
    have : 0 < 1 - p₂ := by linarith
    positivity
  set L := mA + mB - N
  set U := min mA mB
  -- the joint probabilities on the support
  have hjoint : ∀ j ∈ Icc L U, urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) =
      K * ((mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α)) := by
    intro j hj
    have hjB : j ≤ mB := le_trans (mem_Icc.1 hj).2 (min_le_right _ _)
    rw [urnProb_joint hA hjB, site_factor_eq h₁ h₁' h₂ h₂' hj, exp_nat_mul, hexp]
    ring
  have hzero : ∀ j ∈ range (mB + 1), j ∉ Icc L U →
      urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = j ∧ B.card = mB) = 0 := by
    intro j hj hj'
    rw [urnProb_joint hA (Nat.lt_succ_iff.1 (mem_range.1 hj)), weight_eq_zero hA
      (Nat.lt_succ_iff.1 (mem_range.1 hj)) hj', zero_mul]
  have hmarg : urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      K * ∑ j ∈ Icc L U, (mA.choose j * (N - mA).choose (mB - j) : ℝ) * exp (j * α) := by
    rw [urnProb_marginal, ← Finset.sum_subset (fun j hj => mem_range.2
      (Nat.lt_succ_of_le (le_trans (mem_Icc.1 hj).2 (min_le_right _ _)))) hzero,
      Finset.sum_congr rfl hjoint, Finset.mul_sum]
  rw [hmarg]
  unfold extHypergeom
  split_ifs with hk
  · rw [hjoint k hk, mul_div_mul_left _ _ hKpos.ne']
  · by_cases hkB : k ≤ mB
    · rw [hzero k (mem_range.2 (Nat.lt_succ_of_le hkB)) hk, zero_div]
    · have : urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) = 0 := by
        unfold urnProb
        refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        have := card_le_card (inter_subset_right : A ∩ B ⊆ B)
        omega
      rw [this, zero_div]

/-- **Co-occurrence counts follow the extended hypergeometric law.** Let $m_A, m_B \le N$ and
$0 < p_1, p_2 < 1$. In the urn model on $N$ sites, where species $A$ occupies a uniformly random set
of $m_A$ sites and species $B$ then occupies each site independently, with probability $p_1$ where
$A$ is present and $p_2$ where it is not, let $X = |A \cap B|$ be the number of sites that both
species occupy, and let $\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$. For a real $a$ and a natural
number $k$ let $Q_a(k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
for $L \le k \le U$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and $0$ for other
$k$. Then:

- the masses of the urn model sum to $1$;
- for every $k$, $P(X = k \mid |B| = m_B)$, the probability of $X = k$ and $|B| = m_B$ divided by
  that of $|B| = m_B$, is $Q_\alpha(k)$;
- for $0 < q_1, q_2 < 1$ with $\log\frac{q_1(1-q_2)}{q_2(1-q_1)} = \alpha$, the urn model with $q_1$
  and $q_2$ in place of $p_1$ and $p_2$ has the same conditional probabilities
  $P(X = k \mid |B| = m_B)$;
- for $0 < q_1, q_2 < 1$, in the urn model with the roles of the species swapped, where $B$ occupies
  a uniformly random set of $m_B$ sites and $A$ then occupies each site independently, with
  probability $q_1$ where $B$ is present and $q_2$ where it is not, $P(X = k \mid |A| = m_A)$ is
  $Q_{\alpha'}(k)$ for every $k$, with $\alpha' = \log\frac{q_1(1-q_2)}{q_2(1-q_1)}$.

Source: K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric
of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS
ONE 20(1) (2025), e0316650, section "The parameter", (1) and (2), which states, for this urn model,
that the conditional distribution of $X$ given $m_B$ is the extended hypergeometric distribution
(2), that it depends on $p_1$ and $p_2$ only through the log odds ratio (1), and that it is the same
with the roles of the two species reversed; the proofs are derived here. -/
theorem urn_conditional_law {mA mB : ℕ} (hA : mA ≤ N) (hB : mB ≤ N) {p₁ p₂ : ℝ} (h₁ : 0 < p₁)
    (h₁' : p₁ < 1) (h₂ : 0 < p₂) (h₂' : p₂ < 1) :
    urnProb N mA p₁ p₂ (fun _ _ => True) = 1 ∧
    (∀ k, urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
        urnProb N mA p₁ p₂ (fun _ B => B.card = mB) =
      extHypergeom N mA mB (log (p₁ * (1 - p₂) / (p₂ * (1 - p₁)))) k) ∧
    (∀ {q₁ q₂ : ℝ}, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      log (q₁ * (1 - q₂) / (q₂ * (1 - q₁))) = log (p₁ * (1 - p₂) / (p₂ * (1 - p₁))) →
      ∀ k, urnProb N mA q₁ q₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
          urnProb N mA q₁ q₂ (fun _ B => B.card = mB) =
        urnProb N mA p₁ p₂ (fun A B => (A ∩ B).card = k ∧ B.card = mB) /
          urnProb N mA p₁ p₂ (fun _ B => B.card = mB)) ∧
    (∀ {q₁ q₂ : ℝ}, 0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      ∀ k, urnProb N mB q₁ q₂ (fun B A => (B ∩ A).card = k ∧ A.card = mA) /
          urnProb N mB q₁ q₂ (fun _ A => A.card = mA) =
        extHypergeom N mA mB (log (q₁ * (1 - q₂) / (q₂ * (1 - q₁)))) k) := by
  refine ⟨urnProb_univ N mA hA p₁ p₂, urn_conditional_law' hA h₁ h₁' h₂ h₂',
    fun hq₁ hq₁' hq₂ hq₂' hα k => ?_, fun hq₁ hq₁' hq₂ hq₂' k => ?_⟩
  · rw [urn_conditional_law' hA hq₁ hq₁' hq₂ hq₂', urn_conditional_law' hA h₁ h₁' h₂ h₂', hα]
  · rw [urn_conditional_law' hB hq₁ hq₁' hq₂ hq₂', extHypergeom_comm N mB mA]

end Urn

end Domains.Biology.Ecology.CooccurrenceAffinity
