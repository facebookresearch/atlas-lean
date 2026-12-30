/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The greedy policy can have linear regret

Two arms: arm `0` pays rewards with a law `P` of mean `μ`, arm `1` always pays `q < μ`. A
deterministic policy that plays arm `0` in round `1`, arm `1` in round `2`, and afterwards plays
arm `1` whenever its empirical mean (`histMean` at the pull count) is strictly larger than that of
arm `0`, as the greedy policy does whatever its rule for ties, has regret at least
`P(X < q) (μ - q) (n - 1)` after `n` rounds. When the first reward of arm `0` is below `q`, its
empirical mean stays below that of arm `1`, so arm `0` is never played again. For the Bernoulli
law with parameter `p` and `0 < q < p`, the bound is `(1 - p) (p - q) (n - 1)`.

## Main statements

* `le_regret_of_greedy`: both lower bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set

namespace Cslib.MachineLearning.Bandit

/- On stacks whose first entry for arm `0` is below `q` and whose entries for arm `1` all equal
`q`, a policy as in `le_regret_of_greedy` plays arm `0` once and arm `1` in every later round. -/
private theorem pullCount_detRun_of_greedy {q : ℝ} {f : ∀ t, History 2 t → Fin 2}
    (hf0 : ∀ h, f 0 h = 0) (hf1 : ∀ h, f 1 h = 1)
    (hgreedy : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      histMean h (pullCount 0 h) 0 < histMean h (pullCount 1 h) 1 → f t h = 1)
    {x : ℕ → Fin 2 → ℝ} (hx0 : x 0 0 < q) (hx1 : ∀ m, x m 1 = q) :
    ∀ n, pullCount 0 (detRun f x (n + 1)) = 1 ∧ pullCount 1 (detRun f x (n + 1)) = n
  | 0 => by
    rw [detRun_succ, pullCount_snoc, pullCount_snoc, hf0]
    simp [pullCount]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := pullCount_detRun_of_greedy hf0 hf1 hgreedy hx0 hx1 n
    have hchoice : f (n + 1) (detRun f x (n + 1)) = 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hf1 _
      refine hgreedy (n + 1) (by omega) _ ?_
      rw [histMean_detRun f x (le_refl (pullCount 0 (detRun f x (n + 1)))),
        histMean_detRun f x (le_refl (pullCount 1 (detRun f x (n + 1)))), h0, h1]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [sum_range_one, Nat.cast_one, div_one, hx1, sum_const, card_range, nsmul_eq_mul]
      rwa [mul_div_cancel_left₀ q hn']
    rw [detRun_succ f x (n + 1), pullCount_snoc, pullCount_snoc, hchoice, h0, h1]
    simp

/-- **The greedy policy can have linear regret.** Consider a bandit with two arms, played for $n$
rounds. The first arm pays rewards drawn from a probability law $P$ on the real line and the
second always pays the constant $q$. In each round the reward of the arm played is drawn from
that arm's law, independently of the earlier rounds given the arm. Let a policy choose the arm of
each round as a measurable function of the arms and rewards of the earlier rounds, play the first
arm in round $1$ and the second arm in round $2$, and, in every later round, play the second arm
whenever the mean of the rewards received so far from the second arm is strictly larger than the
mean of those received from the first arm, the mean of an arm not yet played being $0$. The greedy
policy that plays the first arm, then the second, and then an arm with the largest mean of the
rewards received so far, with ties broken by any measurable rule, is such a policy. Let $R_n$ be
its regret: $n$ times the largest mean reward of the two arms, minus the expected total reward of
the $n$ rounds. Then:

1. if $P$ has a finite mean $\mu$ and $q < \mu$, then
   $R_n \ge P\bigl((-\infty, q)\bigr)\,(\mu - q)\,(n - 1)$;
2. if $P$ is the Bernoulli law that pays $1$ with probability $p$ and $0$ with probability
   $1 - p$, and $0 < q < p$, then $R_n \ge (1 - p)(p - q)(n - 1)$.

Source: derived here. Background: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Cambridge University Press, 2020 (not read; unverified). -/
theorem le_regret_of_greedy (ν : StochasticBandit 2) (π : Policy 2) {q : ℝ}
    (hν : ν.law 1 = Measure.dirac q) {f : ∀ t, History 2 t → Fin 2}
    (hf : ∀ t, Measurable (f t)) (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t))
    (hf0 : ∀ h, f 0 h = 0) (hf1 : ∀ h, f 1 h = 1)
    (hgreedy : ∀ t, 2 ≤ t → ∀ h : History 2 t,
      histMean h (pullCount 0 h) 0 < histMean h (pullCount 1 h) 1 → f t h = 1) (n : ℕ) :
    (Integrable (fun y : ℝ ↦ y) (ν.law 0) → q < ν.mean 0 →
      (ν.law 0).real (Iio q) * (ν.mean 0 - q) * ((n : ℝ) - 1) ≤ regret ν π n) ∧
    (∀ p : unitInterval, ν.law 0 = bernoulliMeasure 1 0 p → 0 < q → q < p →
      (1 - (p : ℝ)) * ((p : ℝ) - q) * ((n : ℝ) - 1) ≤ regret ν π n) := by
  have item1 : Integrable (fun y : ℝ ↦ y) (ν.law 0) → q < ν.mean 0 →
      (ν.law 0).real (Iio q) * (ν.mean 0 - q) * ((n : ℝ) - 1) ≤ regret ν π n := by
    intro hint hq
    have hmean1 : ν.mean 1 = q := by simp [StochasticBandit.mean, hν]
    have hfin : ν.HasFiniteMeans := by
      intro i
      fin_cases i
      · exact hint
      · change Integrable (fun y : ℝ ↦ y) (ν.law 1)
        rw [hν]
        exact integrable_dirac (by simp)
    have hmax : ν.maxMean = ν.mean 0 := by
      obtain ⟨i, hi⟩ := ν.exists_mean_eq_maxMean
      fin_cases i
      · exact hi.symm
      · have h0 := ν.mean_le_maxMean 0
        change ν.mean 1 = ν.maxMean at hi
        linarith
    set S := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
    have hx00 : Measurable fun x : ℕ → Fin 2 → ℝ ↦ x 0 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    set A : Set (ℕ → Fin 2 → ℝ) := {x | x 0 0 < q}
    have hA : MeasurableSet A := measurableSet_lt hx00 measurable_const
    have hae : ∀ᵐ x ∂S, ∀ m, x m 1 = q := by
      rw [ae_all_iff]
      intro m
      have hm : Measurable fun x : ℕ → Fin 2 → ℝ ↦ x m 1 :=
        (measurable_pi_apply 1).comp (measurable_pi_apply m)
      have hq' : ∀ᵐ y ∂(S.map fun x ↦ x m 1), y = q := by
        rw [map_stack_apply ν m 1, hν]
        exact (ae_dirac_iff (measurableSet_singleton q)).2 rfl
      exact ae_of_ae_map hm.aemeasurable hq'
    have hg : Measurable fun h : History 2 n ↦ (pullCount 1 h : ℝ) :=
      (measurable_of_countable Nat.cast).comp (measurable_pullCount 1)
    have hint1 : Integrable (fun x ↦ (pullCount 1 (detRun f x n) : ℝ)) S :=
      (integrable_const (n : ℝ)).mono' (hg.comp (measurable_detRun hf n)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa using pullCount_le 1 (detRun f x n))
    have hlow : ((n : ℝ) - 1) * S.real A ≤ ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂S := by
      rw [← integral_indicator_one hA, ← integral_const_mul]
      refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator hA).const_mul _) hint1 ?_
      filter_upwards [hae] with x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        rcases n with _ | n
        · have h0 := Nat.cast_nonneg (α := ℝ) (pullCount 1 (detRun f x 0))
          simp only [CharP.cast_eq_zero, zero_sub, Pi.one_apply, mul_one]
          linarith
        · rw [(pullCount_detRun_of_greedy hf0 hf1 hgreedy hxA hx n).2]
          simp
      · rw [indicator_of_notMem hxA, mul_zero]
        exact Nat.cast_nonneg _
    have hSA : S.real A = (ν.law 0).real (Iio q) := by
      rw [← map_stack_apply ν 0 0, map_measureReal_apply hx00 measurableSet_Iio]
      rfl
    rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin n, Fin.sum_univ_two, hmax, hmean1,
      sub_self, zero_mul, zero_add, integral_canonicalLaw_eq_integral_detRun ν π hf hπ n hg,
      ← hSA]
    calc S.real A * (ν.mean 0 - q) * ((n : ℝ) - 1)
        = (ν.mean 0 - q) * (((n : ℝ) - 1) * S.real A) := by ring
      _ ≤ (ν.mean 0 - q) * ∫ x, (pullCount 1 (detRun f x n) : ℝ) ∂S :=
        mul_le_mul_of_nonneg_left hlow (by linarith)
  refine ⟨item1, fun p hp hq0 hqp ↦ ?_⟩
  have hmean0 : ν.mean 0 = p := by
    simp [StochasticBandit.mean, hp, integral_bernoulliMeasure]
  have hint : Integrable (fun y : ℝ ↦ y) (ν.law 0) := by
    rw [hp]
    exact integrable_bernoulliMeasure 1 0 p _
  have hq1 : q < 1 := hqp.trans_le p.2.2
  have hreal : (ν.law 0).real (Iio q) = 1 - p := by
    rw [hp]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem p measurableSet_Iio
      (fun h ↦ absurd (mem_Iio.1 h) (not_lt.2 hq1.le)) (mem_Iio.2 hq0)
  have h := item1 hint (by rw [hmean0]; exact hqp)
  rwa [hreal, hmean0] at h

end Cslib.MachineLearning.Bandit
