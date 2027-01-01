/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallisRankSumMoments
public import MathlibExt.Probability.Statistics.MannWhitneyAUC
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

/-!
# The AUC of a score that knows nothing: mean and variance under a random ranking

A score orders $m \ge 1$ positive and $n \ge 1$ negative items. If the score knows nothing, its
order of the $m + n$ items is a ranking drawn uniformly among the $(m + n)!$ orders, without ties.
How far from $1/2$ can its area under the ROC curve (AUC) go? It has mean $1/2$ and variance
$(m + n + 1)/(12mn)$; for $50$ positives and $50$ negatives its standard deviation is between
$0.058$ and $0.059$ (tests). The variance of a statistic is the mean of its square minus the square
of its mean, under the uniform law on the orders.

* `expect_empiricalAUC`: for $m \ge 1$ positives and $n \ge 1$ negatives ordered by a ranking drawn
  uniformly among the $(m + n)!$ orders, without ties, the empirical AUC has mean $1/2$ and variance
  $(m + n + 1)/(12mn)$.

**Reading.** For $50$ positives and $50$ negatives the AUC has variance $101/30000$ (tests).

## References

* H. B. Mann and D. R. Whitney, *On a test of whether one of two random variables is stochastically
  larger than the other*, Annals of Mathematical Statistics 18 (1947).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.RandomRankingAUC

open Finset ProbabilityTheory WantedExt.Probability.Statistics.KruskalWallisWanted
open scoped BigOperators

variable {C N : ℕ}

-- The mean of an affine function of a statistic.
private lemma expect_affine {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼 i, (a + b * f i) = a + b * 𝔼 i, f i := by
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]

-- The second moment of an affine function of a statistic.
private lemma expect_affine_sq {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼 i, (a + b * f i) ^ 2 =
      b ^ 2 * (𝔼 i, f i ^ 2 - (𝔼 i, f i) ^ 2) + (a + b * 𝔼 i, f i) ^ 2 := by
  have h : ∀ i, (a + b * f i) ^ 2 = a ^ 2 + ((2 * a * b) * f i + b ^ 2 * f i ^ 2) :=
    fun i => by ring
  simp_rw [h, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  ring

-- The variance of an affine function of a statistic.
private lemma var_affine {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼 i, (a + b * f i) ^ 2 - (𝔼 i, (a + b * f i)) ^ 2 =
      b ^ 2 * (𝔼 i, f i ^ 2 - (𝔼 i, f i) ^ 2) := by
  rw [expect_affine_sq, expect_affine]
  ring

-- The indicator of sample `i` sums to its size.
private lemma sum_ite_eq_sampleSize (g : Fin N → Fin C) (i : Fin C) :
    ∑ k, (if g k = i then (1 : ℝ) else 0) = sampleSize g i := by
  rw [Finset.sum_boole]
  rfl

-- `KruskalWallis.permAverage`, the average over rankings, is the mean under the uniform law.
private lemma permAverage_eq_expect {N : ℕ} (f : Equiv.Perm (Fin N) → ℝ) :
    MathlibExt.Probability.Statistics.KruskalWallis.permAverage f = 𝔼 σ, f σ := by
  rw [MathlibExt.Probability.Statistics.KruskalWallis.permAverage, Fintype.expect_eq_sum_div_card,
    Fintype.card_perm, Fintype.card_fin]

-- The variance is the mean square deviation from the mean.
private lemma var_eq_expect_sq_sub {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ)
    (hc : 𝔼 i, f i = c) : 𝔼 i, f i ^ 2 - (𝔼 i, f i) ^ 2 = 𝔼 i, (f i - c) ^ 2 := by
  have h : ∀ i, (f i - c) ^ 2 = f i ^ 2 + ((-2 * c) * f i + c ^ 2) := fun i => by ring
  simp_rw [h, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, hc]
  ring

-- The assignment of the first `m` positions to sample `0` and of the last `n` to sample `1`.
private def twoSamples (m n : ℕ) : Fin (m + n) → Fin 2 := Fin.addCases (fun _ => 0) (fun _ => 1)

-- The positive sample has size `m` and the negative sample size `n`.
private lemma sampleSize_twoSamples (m n : ℕ) :
    sampleSize (twoSamples m n) 0 = m ∧ sampleSize (twoSamples m n) 1 = n := by
  refine ⟨?_, ?_⟩
  · have h := sum_ite_eq_sampleSize (twoSamples m n) 0
    rw [Fin.sum_univ_add] at h
    simp [twoSamples] at h
    exact_mod_cast h.symm
  · have h := sum_ite_eq_sampleSize (twoSamples m n) 1
    rw [Fin.sum_univ_add] at h
    simp [twoSamples] at h
    exact_mod_cast h.symm

-- The rank sum of the positives.
private lemma rankSum_twoSamples (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    (rankSum (twoSamples m n) σ 0 : ℝ) = ∑ a : Fin m, (((σ (Fin.castAdd n a) : ℕ) : ℝ) + 1) := by
  unfold rankSum
  push_cast
  rw [sum_filter, Fin.sum_univ_add]
  simp [twoSamples]

-- Among `N` ranks, `v` lie below `v`.
private lemma sum_lt_rank {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : Fin N) :
    ∑ k, (if σ k < v then (1 : ℝ) else 0) = (v : ℕ) := by
  rw [Equiv.sum_comp σ (fun j => if j < v then (1 : ℝ) else 0), Finset.sum_boole]
  have : (univ.filter fun j : Fin N => j < v) = Iio v := by
    ext j
    simp
  rw [this, Fin.card_Iio]

-- Distinct scores: the Mann–Whitney count is the rank sum of the positives minus `m(m+1)/2`.
private lemma mannWhitneyU_eq (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    mannWhitneyU (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ)) =
      (rankSum (twoSamples m n) σ 0 : ℝ) - (m : ℝ) * (m + 1) / 2 := by
  have hne : ∀ a b, σ (Fin.natAdd m b) ≠ σ (Fin.castAdd n a) := by
    intro a b h
    have := congrArg Fin.val (σ.injective h)
    simp at this
    omega
  -- no ties
  have hU : mannWhitneyU (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
      (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ)) =
        ∑ a, ∑ b, (if σ (Fin.natAdd m b) < σ (Fin.castAdd n a) then (1 : ℝ) else 0) := by
    unfold mannWhitneyU
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have h1 : ((σ (Fin.natAdd m b) : ℕ) : ℝ) < ((σ (Fin.castAdd n a) : ℕ) : ℝ) ↔
        σ (Fin.natAdd m b) < σ (Fin.castAdd n a) := by
      rw [Nat.cast_lt, Fin.lt_def]
    have h2 : ¬ ((σ (Fin.natAdd m b) : ℕ) : ℝ) = ((σ (Fin.castAdd n a) : ℕ) : ℝ) := by
      rw [Nat.cast_inj]
      exact fun h => hne a b (Fin.ext h)
    simp only [h1, h2, ite_false]
  -- the items below a positive
  have hbelow : ∀ a, ∑ b, (if σ (Fin.natAdd m b) < σ (Fin.castAdd n a) then (1 : ℝ) else 0) =
      ((σ (Fin.castAdd n a) : ℕ) : ℝ) -
        ∑ a', (if σ (Fin.castAdd n a') < σ (Fin.castAdd n a) then (1 : ℝ) else 0) := by
    intro a
    have h := sum_lt_rank σ (σ (Fin.castAdd n a))
    rw [Fin.sum_univ_add] at h
    linarith
  -- the pairs of positives in increasing order
  have hpairs : ∑ a, ∑ a', (if σ (Fin.castAdd n a') < σ (Fin.castAdd n a) then (1 : ℝ) else 0) =
      (m : ℝ) * (m - 1) / 2 := by
    have hsym := sum_comm (s := (univ : Finset (Fin m))) (t := univ)
      (f := fun a a' => if σ (Fin.castAdd n a') < σ (Fin.castAdd n a) then (1 : ℝ) else 0)
    have htot : ∑ a : Fin m, ∑ a' : Fin m,
        ((if σ (Fin.castAdd n a') < σ (Fin.castAdd n a) then (1 : ℝ) else 0) +
          (if σ (Fin.castAdd n a) < σ (Fin.castAdd n a') then (1 : ℝ) else 0)) =
        (m : ℝ) * (m - 1) := by
      have e : ∀ a a' : Fin m,
          ((if σ (Fin.castAdd n a') < σ (Fin.castAdd n a) then (1 : ℝ) else 0) +
            (if σ (Fin.castAdd n a) < σ (Fin.castAdd n a') then (1 : ℝ) else 0)) =
          (1 : ℝ) - (if a' = a then 1 else 0) := by
        intro a a'
        by_cases h : a' = a
        · subst h
          simp
        · have hne' : σ (Fin.castAdd n a') ≠ σ (Fin.castAdd n a) := by
            intro h'
            exact h (Fin.castAdd_injective _ _ (σ.injective h'))
          rcases lt_or_gt_of_ne hne' with hl | hl
          · simp [hl, hl.not_gt, h]
          · simp [hl, hl.not_gt, h]
      simp_rw [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      simp
      ring
    simp only [sum_add_distrib] at htot
    linarith [hsym]
  rw [hU, sum_congr rfl fun a _ => hbelow a, sum_sub_distrib, hpairs, rankSum_twoSamples,
    sum_add_distrib]
  simp
  ring

/-- **For $m \ge 1$ positives and $n \ge 1$ negatives ordered by a ranking drawn uniformly among the
$(m + n)!$ orders, without ties, the empirical AUC has mean $1/2$ and variance
$(m + n + 1)/(12mn)$.** Let $\sigma$ be drawn uniformly among the $(m + n)!$ orders of $m + n$
positions, and give the item at position $k$ the score $\sigma(k)$, the positives at the first $m$
positions and the negatives at the last $n$; the scores are distinct. Then the area under the
empirical ROC curve of the positive scores against the negative scores has mean $1/2$, and the mean
of its square minus the square of its mean is $(m + n + 1)/(12mn)$.

Source: in substance, H. B. Mann and D. R. Whitney, *On a test of whether one of two random
variables is stochastically larger than the other*, Annals of Mathematical Statistics 18 (1947).
Derived here: the statement for the empirical AUC. -/
theorem expect_empiricalAUC {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    𝔼 σ : Equiv.Perm (Fin (m + n)), empiricalAUC (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ)) = 1 / 2 ∧
    𝔼 σ : Equiv.Perm (Fin (m + n)), empiricalAUC (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ)) ^ 2 -
      (𝔼 σ : Equiv.Perm (Fin (m + n)), empiricalAUC (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ))) ^ 2 =
      ((m : ℝ) + n + 1) / (12 * m * n) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : ∀ σ : Equiv.Perm (Fin (m + n)),
      empiricalAUC (fun a => ((σ (Fin.castAdd n a) : ℕ) : ℝ))
        (fun b => ((σ (Fin.natAdd m b) : ℕ) : ℝ)) =
      (-((m : ℝ) * (m + 1) / 2) / (m * n)) + (1 / (m * n)) *
        (rankSum (twoSamples m n) σ 0 : ℝ) := by
    intro σ
    rw [empiricalAUC_eq_mannWhitneyU (by omega) (by omega), mannWhitneyU_eq]
    ring
  simp_rw [e]
  have hsz : ∀ i, 0 < sampleSize (twoSamples m n) i := by
    intro i
    match i with
    | 0 => rw [(sampleSize_twoSamples m n).1]; omega
    | 1 => rw [(sampleSize_twoSamples m n).2]; omega
  obtain ⟨h1, h2, -⟩ := MathlibExt.Probability.Statistics.KruskalWallis.rankSum_moments
    (twoSamples m n) (by omega) hsz
  have hm1 := h1 0
  have hm2 := h2 0
  rw [permAverage_eq_expect, (sampleSize_twoSamples m n).1] at hm1
  rw [permAverage_eq_expect, (sampleSize_twoSamples m n).1] at hm2
  refine ⟨?_, ?_⟩
  · rw [expect_affine, hm1]
    push_cast
    field_simp
    ring
  · rw [var_affine, var_eq_expect_sq_sub _ _ hm1, hm2]
    push_cast
    field_simp
    ring

end MathlibExt.Probability.Statistics.RandomRankingAUC
