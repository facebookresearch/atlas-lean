/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.UCBE
public import CSLibExt.MachineLearning.Bandit.InverseSquaredGapComplexity
public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw
public import CSLibExt.MachineLearning.UCB.RegretBound

/-!
# Error probability of UCB-E, for $K \ge 2$ arms with rewards in $[0, 1]$ and a unique best arm

**Question.** With a budget of $n$ pulls among $K$ arms, UCB-E pulls in each round an arm of
largest index $\hat X_i + \sqrt{a / T_i}$ and recommends at the end an arm of largest mean reward.
How likely is it to recommend a wrong arm?

**Setting.** $K \ge 2$ arms with rewards in $[0, 1]$, i.i.d. for each arm and independent across
arms, whose means have a unique largest one, attained by the arm $i^*$. The gaps are
$\Delta_i = \mu_{i^*} - \mu_i$ for $i \ne i^*$ and $\Delta_{i^*} = \min_{i \ne i^*} \Delta_i$, and
$H_1 = \sum_i \Delta_i^{-2}$ (`invSqGapComplexity`). A policy and a recommendation rule follow UCB-E
for the parameter $a$ (`IsUCBE`), with any rule among tied arms, random or not.

* `measureReal_recommendation_ne_le`: if $0 < a \le \frac{25}{36} (n - K) / H_1$, the recommended
  arm differs from $i^*$ with probability at most $2 n K e^{-2a/25}$.
* `measureReal_recommendation_ne_le_of_eq`: with $a = \frac{25}{36} (n - K) / H_1$ and $n > K$,
  this probability is at most $2 n K e^{-(n - K)/(18 H_1)}$.

**Reading.** On the event that every mean of the first $s \le n$ rewards of each arm is within
$\frac15 \sqrt{a/s}$ of its arm's mean, the run recommends $i^*$: an arm $i \ne i^*$ is pulled
fewer than $\frac{36}{25} a / \Delta_i^2 + 1$ times, so $i^*$ is pulled more than
$1 + \frac{36}{25} a / \Delta_{i^*}^2$ times, and at its last pull every other arm already had more
than $\frac{4}{25} a / \Delta_i^2$ pulls. Hoeffding's inequality bounds the probability of the
complement of the event. In the reward-stack model, whose history has the law of the rounds for
every policy, the rounds are almost surely those of the rule that replays their arms on the stacks.

## References

* J.-Y. Audibert, S. Bubeck and R. Munos, *Best arm identification in multi-armed bandits*,
  COLT 2010.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit

open Cslib.MachineLearning.Bandit.BestArmIdentification

variable {k : ℕ}

/-! ### The run on the stacks -/

-- The pull counts after one more round.
private theorem pullCount_detRun_succ (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (t : ℕ) (c : Fin k) :
    pullCount c (detRun f x (t + 1)) =
      pullCount c (detRun f x t) + if f t (detRun f x t) = c then 1 else 0 := by
  rw [detRun_succ, pullCount_snoc]

-- The pull counts do not decrease.
private theorem pullCount_detRun_mono (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (c : Fin k) {u t : ℕ} (hut : u ≤ t) :
    pullCount c (detRun f x u) ≤ pullCount c (detRun f x t) := by
  induction t, hut using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => rw [pullCount_detRun_succ]; omega

-- Every value below the final pull count of an arm is its pull count before one of its pulls.
private theorem exists_pull (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (c : Fin k) :
    ∀ (t m : ℕ), m < pullCount c (detRun f x t) →
      ∃ u < t, f u (detRun f x u) = c ∧ pullCount c (detRun f x u) = m
  | 0, m, hm => by simp [pullCount] at hm
  | t + 1, m, hm => by
    rw [pullCount_detRun_succ] at hm
    by_cases hc : f t (detRun f x t) = c
    · rw [ite_eq_left hc] at hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
      · obtain ⟨u, hu, h1, h2⟩ := exists_pull f x c t m hlt
        exact ⟨u, by omega, h1, h2⟩
      · exact ⟨t, by omega, hc, heq.symm⟩
    · rw [ite_eq_right hc, add_zero] at hm
      obtain ⟨u, hu, h1, h2⟩ := exists_pull f x c t m hm
      exact ⟨u, by omega, h1, h2⟩

-- When arm `c`, already pulled, is pulled in round `t`, every arm has been pulled and has an
-- index at most that of `c`.
private theorem index_le_of_pull {a : ℝ} {f : ∀ t, History k t → Fin k}
    {x : ℕ → Fin k → ℝ} {t : ℕ}
    (hmax : IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (detRun f x t)) Set.univ
      (f t (detRun f x t))) {c : Fin k} (hc : f t (detRun f x t) = c)
    (hcpos : pullCount c (detRun f x t) ≠ 0) (j : Fin k) :
    pullCount j (detRun f x t) ≠ 0 ∧
      UCB.empMean (fun m ↦ x m j) (pullCount j (detRun f x t)) +
          √(a / pullCount j (detRun f x t)) ≤
        UCB.empMean (fun m ↦ x m c) (pullCount c (detRun f x t)) +
          √(a / pullCount c (detRun f x t)) := by
  have h := isMaxOn_univ_iff.1 hmax j
  simp only [hc, UCB.ucbIndex_detRun, bonus_exp_neg_half, ite_eq_right hcpos] at h
  by_cases hj : pullCount j (detRun f x t) = 0
  · rw [ite_eq_left hj] at h
    exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
  · rw [ite_eq_right hj, EReal.coe_le_coe_iff] at h
    exact ⟨hj, h⟩

/-! ### The run on the event of good estimates -/

-- The event that every mean of the first `s` entries of a stack, `1 ≤ s ≤ n`, is within
-- `√(a/s)/5` of the mean of its arm.
private def Good (ν : StochasticBandit k) (a : ℝ) (n : ℕ) (x : ℕ → Fin k → ℝ) : Prop :=
  ∀ c s, 1 ≤ s → s ≤ n → |UCB.empMean (fun m ↦ x m c) s - ν.mean c| < √(a / s) / 5

-- From `z < √(a/s)` with `z > 0` and `s ≥ 1`, `s < a / z²`.
private theorem lt_of_lt_sqrt {a z : ℝ} {s : ℕ} (hz : 0 < z) (hs : 1 ≤ s)
    (h : z < √(a / s)) : (s : ℝ) < a / z ^ 2 := by
  have h2 : z ^ 2 < a / s := (Real.lt_sqrt hz.le).1 h
  rw [lt_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by exact_mod_cast hs)] at h2
  linarith

-- From `s > a / z²` with `z > 0`, `√(a/s) < z`.
private theorem sqrt_lt_of_lt {a z : ℝ} {s : ℕ} (ha : 0 < a) (hz : 0 < z)
    (h : a / z ^ 2 < s) : √(a / s) < z := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_lt (by positivity) h
  rw [Real.sqrt_lt' hz, div_lt_iff₀ hs']
  rw [div_lt_iff₀ (by positivity)] at h
  linarith

variable {ν : StochasticBandit k} {a : ℝ} {n : ℕ} {f : ∀ t, History k t → Fin k} {b : Fin k}

-- On the good event, an arm `c ≠ b` of smaller mean is pulled fewer than
-- `(36/25) a / (μ_b - μ_c)² + 1` times in the first `t ≤ n` rounds.
private theorem pullCount_lt (ha : 0 < a) {x : ℕ → Fin k → ℝ}
    (hmax : ∀ t < n, IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (detRun f x t)) Set.univ
      (f t (detRun f x t)))
    (hx : Good ν a n x) {c : Fin k} (hc : ν.mean c < ν.mean b) :
    ∀ t ≤ n, (pullCount c (detRun f x t) : ℝ) < 36 / 25 * a / (ν.mean b - ν.mean c) ^ 2 + 1
  | 0, _ => by
    have : 0 < ν.mean b - ν.mean c := sub_pos.2 hc
    simp only [pullCount, univ_eq_empty, filter_empty, card_empty, CharP.cast_eq_zero]; positivity
  | t + 1, ht => by
    have ih := pullCount_lt ha hmax hx hc t (by omega)
    rw [pullCount_detRun_succ]
    by_cases hp : f t (detRun f x t) = c
    · rw [ite_eq_left hp]
      push_cast
      set s := pullCount c (detRun f x t) with hs
      have hΔ : 0 < ν.mean b - ν.mean c := sub_pos.2 hc
      by_cases hs0 : s = 0
      · have : 0 < 36 / 25 * a / (ν.mean b - ν.mean c) ^ 2 := by positivity
        rw [hs0]; push_cast; linarith
      obtain ⟨hb0, hle⟩ := index_le_of_pull (hmax t (by omega)) hp hs0 b
      have hsn : s ≤ n := (pullCount_le c _).trans (by omega)
      have hbn : pullCount b (detRun f x t) ≤ n := (pullCount_le b _).trans (by omega)
      have h1 := hx c s (Nat.one_le_iff_ne_zero.2 hs0) hsn
      have h2 := hx b _ (Nat.one_le_iff_ne_zero.2 hb0) hbn
      rw [abs_lt] at h1 h2
      have hsq : 0 ≤ √(a / pullCount b (detRun f x t)) := Real.sqrt_nonneg _
      have hlt : 5 / 6 * (ν.mean b - ν.mean c) < √(a / s) := by linarith
      have := lt_of_lt_sqrt (by positivity) (Nat.one_le_iff_ne_zero.2 hs0) hlt
      have e : a / (5 / 6 * (ν.mean b - ν.mean c)) ^ 2 =
          36 / 25 * a / (ν.mean b - ν.mean c) ^ 2 := by
        field_simp
        ring
      linarith
    · rw [ite_eq_right hp, add_zero]
      exact ih

-- On the good event, the best arm is pulled more than `1 + (36/25) a / Δ_b²` times in `n`
-- rounds, `Δ_b` the smallest gap.
private theorem pullCount_best_gt [NeZero k] (hk : 2 ≤ k) (ha : 0 < a) {x : ℕ → Fin k → ℝ}
    (hmax : ∀ t < n, IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (detRun f x t)) Set.univ
      (f t (detRun f x t)))
    (hb : ∀ c ≠ b, ν.mean c < ν.mean b)
    (haH : a ≤ 25 / 36 * (n - k) / invSqGapComplexity ν b) (hx : Good ν a n x) :
    1 + 36 / 25 * a / minGap ν b ^ 2 < pullCount b (detRun f x n) := by
  have hle : ∀ c, ν.mean c ≤ ν.mean b := fun c ↦ (eq_or_ne c b).elim (· ▸ le_rfl) (hb c · |>.le)
  have hgap : ∀ c ∈ univ.erase b, gap ν b c = ν.mean b - ν.mean c := fun c hc ↦
    gap_eq_mean_sub_mean ν b hle (mem_erase.1 hc).1
  have hgpos : ∀ c, 0 < gap ν b c := gap_pos ν b hk hb
  have hH : invSqGapComplexity ν b =
      1 / minGap ν b ^ 2 + ∑ c ∈ univ.erase b, 1 / gap ν b c ^ 2 := by
    rw [invSqGapComplexity, ← add_sum_erase _ _ (mem_univ b), gap_self]
  have hHpos := invSqGapComplexity_pos ν b hk hb
  have haH' : 36 / 25 * a * invSqGapComplexity ν b ≤ n - k := by
    rw [le_div_iff₀ hHpos] at haH
    linarith
  have hsum : (pullCount b (detRun f x n) : ℝ) +
      ∑ c ∈ univ.erase b, (pullCount c (detRun f x n) : ℝ) = n := by
    rw [add_sum_erase _ (fun c ↦ (pullCount c (detRun f x n) : ℝ)) (mem_univ b)]
    exact_mod_cast sum_pullCount (detRun f x n)
  have hne : (univ.erase b).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    omega
  have hlt : ∑ c ∈ univ.erase b, (pullCount c (detRun f x n) : ℝ) <
      ∑ c ∈ univ.erase b, (36 / 25 * a / gap ν b c ^ 2 + 1) :=
    sum_lt_sum_of_nonempty hne fun c hc ↦ by
      rw [hgap c hc]
      exact pullCount_lt ha hmax hx (hb c (mem_erase.1 hc).1) n le_rfl
  have hcard : ((univ.erase b).card : ℝ) = k - 1 := by
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]
    push_cast [show 1 ≤ k by omega]
    ring
  have e : ∑ c ∈ univ.erase b, 36 / 25 * a / gap ν b c ^ 2 =
      36 / 25 * a * ∑ c ∈ univ.erase b, 1 / gap ν b c ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [sum_add_distrib, e, sum_const, nsmul_eq_mul, mul_one, hcard] at hlt
  have e2 : 36 / 25 * a / minGap ν b ^ 2 = 36 / 25 * a * (1 / minGap ν b ^ 2) := by ring
  rw [hH] at haH'
  nlinarith

-- On the good event, every arm `c ≠ b` has been pulled and its mean reward is below that of `b`.
private theorem empMean_lt [NeZero k] (hk : 2 ≤ k) (ha : 0 < a) {x : ℕ → Fin k → ℝ}
    (hmax : ∀ t < n, IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (detRun f x t)) Set.univ
      (f t (detRun f x t)))
    (hb : ∀ c ≠ b, ν.mean c < ν.mean b)
    (haH : a ≤ 25 / 36 * (n - k) / invSqGapComplexity ν b) (hx : Good ν a n x) {c : Fin k}
    (hc : c ≠ b) :
    pullCount c (detRun f x n) ≠ 0 ∧ pullCount b (detRun f x n) ≠ 0 ∧
      UCB.empMean (fun m ↦ x m c) (pullCount c (detRun f x n)) <
        UCB.empMean (fun m ↦ x m b) (pullCount b (detRun f x n)) := by
  have hle : ∀ d, ν.mean d ≤ ν.mean b := fun d ↦ (eq_or_ne d b).elim (· ▸ le_rfl) (hb d · |>.le)
  have hgb : 0 < minGap ν b := by have := gap_pos ν b hk hb b; rwa [gap_self] at this
  have hgc : gap ν b c = ν.mean b - ν.mean c := gap_eq_mean_sub_mean ν b hle hc
  have hmin : minGap ν b ≤ ν.mean b - ν.mean c := hgc ▸ minGap_le_gap ν b c
  have hB := pullCount_best_gt hk ha hmax hb haH hx
  set Tb := pullCount b (detRun f x n) with hTb
  have hc0 : 0 < 36 / 25 * a / minGap ν b ^ 2 := by positivity
  have hTb2 : 2 ≤ Tb := by
    by_contra h; linarith [show (Tb : ℝ) ≤ 1 by exact_mod_cast (show Tb ≤ 1 by omega)]
  -- the last pull of `b`
  obtain ⟨u, hu, hub, hTbu⟩ := exists_pull f x b n (Tb - 1) (by omega)
  have hsb0 : pullCount b (detRun f x u) ≠ 0 := by omega
  obtain ⟨hcu0, hcmp⟩ := index_le_of_pull (hmax u hu) hub hsb0 c
  rw [hTbu] at hcmp
  have hcun : pullCount c (detRun f x u) ≤ n := (pullCount_le c _).trans hu.le
  have h1 := hx c _ (Nat.one_le_iff_ne_zero.2 hcu0) hcun
  have hTbn : Tb ≤ n := pullCount_le b _
  have h2 := hx b (Tb - 1) (by omega) (by omega)
  rw [abs_lt] at h1 h2
  have e : a / (5 / 6 * minGap ν b) ^ 2 = 36 / 25 * a / minGap ν b ^ 2 := by field_simp; ring
  have hsqb : √(a / ((Tb - 1 : ℕ) : ℝ)) < 5 / 6 * minGap ν b := by
    refine sqrt_lt_of_lt ha (by positivity) ?_
    rw [e, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hsqcu : √(a / pullCount c (detRun f x u)) < 5 / 2 * (ν.mean b - ν.mean c) := by
    have := Real.sqrt_nonneg (a / ((Tb - 1 : ℕ) : ℝ))
    nlinarith
  -- the final count of `c` is at least its count at that round
  have hmono := pullCount_detRun_mono f x c hu.le
  have hcn0 : pullCount c (detRun f x n) ≠ 0 := by omega
  have hsqcn : √(a / pullCount c (detRun f x n)) < 5 / 2 * (ν.mean b - ν.mean c) := by
    refine lt_of_le_of_lt (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ha.le
      (by exact_mod_cast Nat.pos_of_ne_zero hcu0) (by exact_mod_cast hmono))) hsqcu
  have h3 := hx c _ (Nat.one_le_iff_ne_zero.2 hcn0) (pullCount_le c _)
  have h4 := hx b Tb (by omega) (pullCount_le b _)
  rw [abs_lt] at h3 h4
  have hsqTb : √(a / (Tb : ℝ)) < 5 / 6 * minGap ν b :=
    sqrt_lt_of_lt ha (by positivity) (by rw [e]; linarith)
  refine ⟨hcn0, by omega, ?_⟩
  linarith

/-! ### The probability of the good event -/

-- The probability that the good event fails is at most `2 n k e^{-2a/25}`.
private theorem measureReal_not_good_le (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) (ha : 0 < a)
    (n : ℕ) :
    (UCB.stackLaw ν).real {x | ¬ Good ν a n x} ≤ 2 * n * k * Real.exp (-(2 * a / 25)) := by
  have hg (j : Fin k) : HasSubgaussianMGF (fun y ↦ y - ν.mean j) (1 / 4) (ν.law j) := by
    convert hasSubgaussianMGF_of_mem_Icc (μ := ν.law j) (X := id)
      measurable_id.aemeasurable (hν j) using 1 <;> norm_num [StochasticBandit.mean]
  -- the exponent at the level `s √(a/s)/5`
  have hexp : ∀ s : ℕ, 1 ≤ s →
      -((s : ℝ) * (√(a / s) / 5)) ^ 2 / (2 * s * ((1 / 4 : NNReal) : ℝ)) = -(2 * a / 25) := by
    intro s hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg ha.le hs'.le)]
    push_cast
    field_simp
    ring
  have hone : ∀ c (s : ℕ), 1 ≤ s →
      (UCB.stackLaw ν).real {x | √(a / s) / 5 ≤ |UCB.empMean (fun m ↦ x m c) s - ν.mean c|} ≤
        2 * Real.exp (-(2 * a / 25)) := by
    intro c s hs
    have hε : 0 ≤ (s : ℝ) * (√(a / s) / 5) := by positivity
    have hup := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (UCB.iIndepFun_entry_sub ν c (ν.mean c)) (n := s)
      (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub hg m c) hε
    have hlo := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (UCB.iIndepFun_sub_entry ν c (ν.mean c)) (n := s)
      (fun m _ ↦ UCB.hasSubgaussianMGF_sub_entry hg m c) hε
    rw [hexp s hs] at hup hlo
    rw [← UCB.setOf_le_empMean_eq c _ _ hs] at hup
    rw [← UCB.setOf_empMean_le_eq c _ _ hs] at hlo
    have hsub : {x : ℕ → Fin k → ℝ | √(a / s) / 5 ≤ |UCB.empMean (fun m ↦ x m c) s - ν.mean c|} ⊆
        {x | ν.mean c + √(a / s) / 5 ≤ UCB.empMean (fun m ↦ x m c) s} ∪
          {x | UCB.empMean (fun m ↦ x m c) s ≤ ν.mean c - √(a / s) / 5} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs] at hx ⊢
      rcases hx with hx | hx <;> [left; right] <;> linarith
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have hsub : {x | ¬ Good ν a n x} ⊆ ⋃ c ∈ (univ : Finset (Fin k)), ⋃ s ∈ Icc 1 n,
      {x | √(a / s) / 5 ≤ |UCB.empMean (fun m ↦ x m c) s - ν.mean c|} := fun x hx ↦ by
    simp only [Good, not_forall, not_lt] at hx
    obtain ⟨c, s, hs1, hsn, hle⟩ := hx
    simp only [Set.mem_iUnion]
    exact ⟨c, mem_univ c, s, mem_Icc.2 ⟨hs1, hsn⟩, hle⟩
  calc (UCB.stackLaw ν).real {x | ¬ Good ν a n x}
      ≤ ∑ c : Fin k, ∑ s ∈ Icc 1 n, (UCB.stackLaw ν).real
          {x | √(a / s) / 5 ≤ |UCB.empMean (fun m ↦ x m c) s - ν.mean c|} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans
            (sum_le_sum fun c _ ↦ measureReal_biUnion_finset_le _ _))
    _ ≤ ∑ _c : Fin k, ∑ _s ∈ Icc 1 n, 2 * Real.exp (-(2 * a / 25)) :=
        sum_le_sum fun c _ ↦ sum_le_sum fun s hs ↦ hone c s (mem_Icc.1 hs).1
    _ = 2 * n * k * Real.exp (-(2 * a / 25)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, Nat.card_Icc, nsmul_eq_mul,
          Nat.add_sub_cancel]
        ring

/-! ### The rounds as a run on the stacks -/

-- The rule that replays the arms of a history `h` of `n` rounds, whatever the earlier rounds.
private def replay [NeZero k] {n : ℕ} (h : History k n) (t : ℕ) (_ : History k t) : Fin k :=
  if ht : t < n then (h ⟨t, ht⟩).1 else 0

-- If every reward of `h` is the next unused entry of its arm's stack in `x`, replaying the arms
-- of `h` on `x` gives back the first rounds of `h`.
private theorem detRun_replay [NeZero k] {n : ℕ} {h : History k n} {x : ℕ → Fin k → ℝ}
    (hx : ∀ u : Fin n, (h u).2 = x (pullCount (h u).1 (Fin.take u u.isLt.le h)) (h u).1) :
    ∀ t (ht : t ≤ n), detRun (replay h) x t = Fin.take t ht h
  | 0, _ => Subsingleton.elim _ _
  | t + 1, ht => by
    have ht' : t < n := by omega
    rw [detRun_succ, detRun_replay hx t ht'.le, Fin.take_succ_eq_snoc _ ht']
    simp only [replay, ht', ↓reduceDIte]
    congr 1
    exact Prod.ext rfl (hx ⟨t, ht'⟩).symm

/-! ### The error probability -/

/-- **For $K \ge 2$ arms with rewards in $[0, 1]$, a unique best arm and
$0 < a \le \frac{25}{36} (n - K) / H_1$ (so that $n > K$), UCB-E recommends a wrong arm with
probability at most $2 n K e^{-2a/25}$.** Let $\nu$ be a stochastic bandit with $K \ge 2$ arms
whose rewards lie in $[0, 1]$ and whose means have a unique largest one, attained by the arm $b$,
and let $H_1$ be its inverse-squared-gap complexity with $b$ as reference. Let a policy and a
recommendation rule $J$ follow UCB-E for a parameter $a$ with
$0 < a \le \frac{25}{36} (n - K) / H_1$, with any rule among tied arms, random or not. Under the
canonical law of $n$ rounds,

$$
\mathbb{P}(J_n \ne b) \le 2 n K e^{-2a/25}.
$$

Source: in substance, J.-Y. Audibert, S. Bubeck and R. Munos, *Best arm identification in
multi-armed bandits*, COLT 2010. -/
theorem measureReal_recommendation_ne_le [NeZero k] (hk : 2 ≤ k)
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) (hb : ∀ c ≠ b, ν.mean c < ν.mean b) (ha : 0 < a)
    (haH : a ≤ 25 / 36 * (n - k) / invSqGapComplexity ν b) {π : Policy k}
    {J : (n : ℕ) → History k n → Fin k} (hπ : IsUCBE a π J) :
    (canonicalLaw ν π n).real {h | J n h ≠ b} ≤ 2 * n * k * Real.exp (-(2 * a / 25)) := by
  have hm : ∀ c, Measurable fun h : History k n ↦ UCB.rewardSum c h / (pullCount c h : ℝ) :=
    fun c ↦ (UCB.measurable_rewardSum c).div (measurable_of_countable _ |>.comp
      (measurable_pullCount c))
  set Bad : Set (History k n) := {h | ∃ c, c ≠ b ∧
    UCB.rewardSum b h / (pullCount b h : ℝ) ≤ UCB.rewardSum c h / (pullCount c h : ℝ)} with hBad
  have hBadm : MeasurableSet Bad := by
    rw [hBad, Set.ofPred_exists]
    exact .iUnion fun c ↦
      Set.ofPred_and ▸ (MeasurableSet.const _).inter (measurableSet_le (hm b) (hm c))
  have hsub : {h | J n h ≠ b} ⊆ Bad := fun h hJ ↦
    ⟨J n h, hJ, isMaxOn_univ_iff.1 (hπ.isMaxOn_recommendation n h) b⟩
  -- In the reward-stack model, almost surely, every pull is an arm of largest index and every
  -- reward is the next unused entry of its arm's stack.
  have hA : ∀ᵐ p ∂rewardStackLaw ν π n, ∀ u : Fin n,
      IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (Fin.take u u.isLt.le p.2)) Set.univ
        (p.2 u).1 := by
    refine ae_all_iff.2 fun u ↦ ?_
    have h := hπ.ae_isMaxOn_canonicalLaw ν u
    rw [← map_snd_rewardStackLaw (ν := ν) (π := π) n] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hR : ∀ᵐ p ∂rewardStackLaw ν π n, ∀ u : Fin n,
      (p.2 u).2 = p.1 (pullCount (p.2 u).1 (Fin.take u u.isLt.le p.2)) (p.2 u).1 :=
    ae_all_iff.2 fun u ↦ ae_reward_eq_stack ν π u
  -- On these events, a history in `Bad` comes from stacks outside the good event.
  have hae : (Prod.snd ⁻¹' Bad : Set ((ℕ → Fin k → ℝ) × History k n)) ≤ᵐ[rewardStackLaw ν π n]
      (Prod.fst ⁻¹' {x | ¬ Good ν a n x} : Set ((ℕ → Fin k → ℝ) × History k n)) := by
    filter_upwards [hA, hR] with p hpA hpR
    obtain ⟨x, h⟩ := p
    intro hbad hgood
    have hrun := detRun_replay hpR
    have hmax : ∀ t < n, IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2)))
        (detRun (replay h) x t)) Set.univ (replay h t (detRun (replay h) x t)) := fun t ht ↦ by
      simpa only [hrun t ht.le, replay, ht, ↓reduceDIte] using hpA ⟨t, ht⟩
    have hfull : detRun (replay h) x n = h := (hrun n le_rfl).trans (Fin.take_eq_self h)
    have e : ∀ d, UCB.rewardSum d h / (pullCount d h : ℝ) =
        UCB.empMean (fun m ↦ x m d) (pullCount d (detRun (replay h) x n)) := fun d ↦ by
      conv_lhs => rw [← hfull]
      rw [UCB.rewardSum_detRun]; rfl
    obtain ⟨c, hc, hle⟩ := hbad
    obtain ⟨-, -, hlt⟩ := empMean_lt hk ha hmax hb haH hgood hc
    rw [e, e] at hle
    exact absurd hle (not_le.2 hlt)
  calc (canonicalLaw ν π n).real {h | J n h ≠ b} ≤ (canonicalLaw ν π n).real Bad :=
        measureReal_mono hsub
    _ = (rewardStackLaw ν π n).real (Prod.snd ⁻¹' Bad) := by
        simp only [measureReal_def]
        rw [← map_snd_rewardStackLaw (ν := ν) (π := π) n, Measure.map_apply measurable_snd hBadm]
    _ ≤ (UCB.stackLaw ν).real {x | ¬ Good ν a n x} := by
        simp only [measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono_ae hae).trans ?_)
        rw [UCB.stackLaw, ← map_fst_rewardStackLaw (ν := ν) (π := π) n]
        exact Measure.le_map_apply measurable_fst.aemeasurable _
    _ ≤ _ := measureReal_not_good_le hν ha n

/-- **For $K \ge 2$ arms with rewards in $[0, 1]$, a unique best arm and $n > K$, UCB-E with
$a = \frac{25}{36} (n - K) / H_1$ recommends a wrong arm with probability at most
$2 n K e^{-(n - K)/(18 H_1)}$.** With the notation of the bound for
$0 < a \le \frac{25}{36} (n - K) / H_1$, any rule among tied arms, random or not, and the largest
admissible parameter,

$$
\mathbb{P}(J_n \ne b) \le 2 n K \exp\Big(-\frac{n - K}{18 H_1}\Big).
$$

Source: in substance, J.-Y. Audibert, S. Bubeck and R. Munos, *Best arm identification in
multi-armed bandits*, COLT 2010. -/
theorem measureReal_recommendation_ne_le_of_eq [NeZero k] (hk : 2 ≤ k)
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) (hb : ∀ c ≠ b, ν.mean c < ν.mean b) (hn : k < n)
    {π : Policy k} {J : (n : ℕ) → History k n → Fin k}
    (hπ : IsUCBE (25 / 36 * (n - k) / invSqGapComplexity ν b) π J) :
    (canonicalLaw ν π n).real {h | J n h ≠ b} ≤
      2 * n * k * Real.exp (-((n - k) / (18 * invSqGapComplexity ν b))) := by
  have hH := invSqGapComplexity_pos ν b hk hb
  have hnk : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast hn)
  refine (measureReal_recommendation_ne_le hk hν hb (by positivity) le_rfl hπ).trans
    (le_of_eq ?_)
  congr 3
  field_simp
  ring

end Cslib.MachineLearning.Bandit
