/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.UniformRecommendation

/-!
# Simple regret of uniform allocation with the empirical best arm

A forecaster pulls $K$ arms in turn and, after $n \ge K$ rounds, recommends an arm whose first
$m = \lfloor n/K \rfloor$ rewards have the largest mean, with any rule among tied arms. How large is
its simple regret, the gap $\Delta_J = \mu^* - \mu_J$ of the recommended arm $J$? For rewards in
$[0, 1]$ each suboptimal arm $c$ beats an optimal arm $a$ on its first $m$ rewards with
probability at most $e^{-m \Delta_c^2}$: the differences of their rewards are independent,
sub-Gaussian with variance proxy $1/2$. So (`integral_gap_firstMeansRecommendation_le`)

$$
\mathbb{E}\, \Delta_J \le \sum_{c : \Delta_c > 0} \Delta_c\, e^{-\Delta_c^2 \lfloor n/K \rfloor}.
$$

The rounds of the cyclic policy are a deterministic run on the reward stacks, so the means of the
first $m$ rewards are the means of the first $m$ entries of the stacks.

## References

* S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
  bandits*, Theoretical Computer Science 412 (2011).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-! ### The means of the first rewards on the stacks -/

-- On the cyclic run, the mean of the first `n / k` rewards of an arm is the mean of the first
-- `n / k` entries of its stack: `histMean_detRun`, with the counts of `pullCount_uniformRun`.
private theorem histMean_detRun_cycleAction [NeZero k] (x : ℕ → Fin k → ℝ) (n : ℕ) (c : Fin k) :
    histMean (detRun cycleAction x n) (n / k) c = UCB.empMean (fun s ↦ x s c) (n / k) := by
  rw [histMean_detRun cycleAction x (by rw [pullCount_uniformRun]; exact Nat.le_add_right _ _),
    UCB.empMean]

/-! ### Comparing two arms -/

-- Under the law of the stacks, the rows `x s`, for `s ∈ ℕ`, are independent.
private theorem iIndepFun_row (ν : StochasticBandit k) :
    iIndepFun (fun (s : ℕ) (x : ℕ → Fin k → ℝ) ↦ x s) (UCB.stackLaw ν) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun s ↦ measurable_pi_apply s]
  simp_rw [UCB.stackLaw, Measure.infinitePi_map_eval]
  exact Measure.map_id

-- For rewards in `[0, 1]` and two arms `c ≠ a`, the centred difference
-- `(x s c - μ_c) + (μ_a - x s a)` of their entries is sub-Gaussian with variance proxy `1/2`.
private theorem hasSubgaussianMGF_diff {ν : StochasticBandit k}
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) {a c : Fin k} (hca : c ≠ a) (s : ℕ) :
    HasSubgaussianMGF (fun x : ℕ → Fin k → ℝ ↦ (x s c - ν.mean c) + (ν.mean a - x s a))
      (1 / 4 + 1 / 4) (UCB.stackLaw ν) := by
  have hg (j : Fin k) : HasSubgaussianMGF (fun y ↦ y - ν.mean j) (1 / 4) (ν.law j) := by
    convert hasSubgaussianMGF_of_mem_Icc (μ := ν.law j) (X := id)
      measurable_id.aemeasurable (hν j) using 1 <;> norm_num [StochasticBandit.mean]
  have hind : IndepFun (fun x : ℕ → Fin k → ℝ ↦ x s c) (fun x ↦ x s a) (UCB.stackLaw ν) :=
    (iIndepFun_stack ν).indepFun (show ((s, c) : ℕ × Fin k) ≠ (s, a) by simp [hca])
  exact (UCB.hasSubgaussianMGF_entry_sub hg s c).add_of_indepFun
    (UCB.hasSubgaussianMGF_sub_entry hg s a)
    (hind.comp (measurable_id.sub_const _) (measurable_const.sub measurable_id))

-- For rewards in `[0, 1]`, an arm `c` of mean at most that of `a` has a mean of its first `m`
-- stack entries at least that of `a` with probability at most `exp (-(μ_a - μ_c)² m)`.
private theorem measureReal_empMean_le_le {ν : StochasticBandit k}
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) {a c : Fin k} (hca : c ≠ a)
    (hle : ν.mean c ≤ ν.mean a) (m : ℕ) :
    (UCB.stackLaw ν).real
        {x | UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s c) m} ≤
      Real.exp (-(ν.mean a - ν.mean c) ^ 2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  set Δ := ν.mean a - ν.mean c with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : {x : ℕ → Fin k → ℝ |
      UCB.empMean (fun s ↦ x s a) m ≤ UCB.empMean (fun s ↦ x s c) m} ⊆
      {x | m * Δ ≤ ∑ s ∈ range m, ((x s c - ν.mean c) + (ν.mean a - x s a))} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, UCB.empMean] at hx ⊢
    rw [div_le_div_iff_of_pos_right hm'] at hx
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hΔ]
    linarith
  have hsubG := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (X := fun s (x : ℕ → Fin k → ℝ) ↦ (x s c - ν.mean c) + (ν.mean a - x s a))
    ((iIndepFun_row ν).comp (fun _ y ↦ (y c - ν.mean c) + (ν.mean a - y a))
      fun _ ↦ ((measurable_pi_apply c).sub_const _).add
        (measurable_const.sub (measurable_pi_apply a)))
    (n := m) (fun s _ ↦ hasSubgaussianMGF_diff hν hca s) (mul_nonneg hm'.le hΔ0)
  refine (measureReal_mono hsub).trans (hsubG.trans (le_of_eq ?_))
  congr 1
  push_cast
  field_simp
  ring

/-! ### The expected simple regret -/

/-- **For $K$ arms with rewards in $[0, 1]$, cyclic exploration for $n$ rounds and the
recommendation of an arm whose first $\lfloor n/K \rfloor$ rewards have the largest mean, with any
rule among ties, the expected simple regret is at most
$\sum_{c : \Delta_c > 0} \Delta_c\, e^{-\Delta_c^2 \lfloor n/K \rfloor}$.** Let $\nu$ be a
stochastic bandit with $K \ge 1$ arms whose rewards lie in $[0, 1]$, with means $\mu_c$,
$\mu^* = \max_c \mu_c$ and gaps $\Delta_c = \mu^* - \mu_c$. A forecaster pulls the arms in turn (the
cyclic policy) and, after $n$ rounds, recommends an arm $J_n$ at which the mean of the first
$m = \lfloor n/K \rfloor$ rewards is largest, under any rule for ties. Under the law of the $n$
rounds,

$$
\mathbb{E}\, \Delta_{J_n} \le \sum_{c : \Delta_c > 0} \Delta_c\, e^{-\Delta_c^2 m}.
$$

For $n < K$, $m = 0$ and the bound is the sum of the gaps. The rule $J$ need not be measurable: the
integral of a non-integrable function is $0$.

Source: derived here; in substance, S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in
finitely-armed and continuous-armed bandits*, Theoretical Computer Science 412 (2011). -/
theorem integral_gap_firstMeansRecommendation_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ c, ∀ᵐ r ∂ν.law c, r ∈ Set.Icc 0 1) {J : (n : ℕ) → History k n → Fin k}
    (hJ : ∀ n h, IsMaxOn (fun c ↦ histMean h (n / k) c) Set.univ (J n h)) (n : ℕ) :
    ∫ h, ν.maxMean - ν.mean (J n h) ∂canonicalLaw ν uniformPolicy n ≤
      ∑ c ∈ univ.filter (fun c ↦ 0 < ν.maxMean - ν.mean c),
        (ν.maxMean - ν.mean c) * Real.exp (-(ν.maxMean - ν.mean c) ^ 2 * (n / k : ℕ)) := by
  classical
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  set S := univ.filter fun c ↦ 0 < ν.maxMean - ν.mean c with hS
  set E : Fin k → Set (History k n) := fun c ↦ {h | histMean h (n / k) a ≤ histMean h (n / k) c}
    with hE
  have hEm : ∀ c, MeasurableSet (E c) := fun c ↦
    measurableSet_le (measurable_histMean _ a) (measurable_histMean _ c)
  -- Pointwise, the gap of the recommended arm is at most the sum of the gaps of the arms that
  -- beat `a` on their first rewards.
  have hpt : ∀ h, ν.maxMean - ν.mean (J n h) ≤
      ∑ c ∈ S, (ν.maxMean - ν.mean c) * (E c).indicator 1 h := by
    intro h
    by_cases hpos : 0 < ν.maxMean - ν.mean (J n h)
    · have hmem : J n h ∈ S := mem_filter.2 ⟨mem_univ _, hpos⟩
      have hJE : h ∈ E (J n h) := by
        simp only [hE, Set.mem_ofPred_eq]
        exact isMaxOn_univ_iff.1 (hJ n h) a
      rw [← add_sum_erase _ _ hmem, Set.indicator_of_mem hJE, Pi.one_apply, mul_one]
      refine le_add_of_nonneg_right (sum_nonneg fun c hc ↦ mul_nonneg ?_ ?_)
      · exact (mem_filter.1 (mem_of_mem_erase hc)).2.le
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · refine (le_of_not_gt hpos).trans (sum_nonneg fun c hc ↦ mul_nonneg ?_ ?_)
      · exact (mem_filter.1 hc).2.le
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint : ∀ c ∈ S, Integrable (fun h ↦ (ν.maxMean - ν.mean c) * (E c).indicator 1 h)
      (canonicalLaw ν uniformPolicy n) := fun c _ ↦
    ((integrable_const (1 : ℝ)).indicator (hEm c)).const_mul _
  calc ∫ h, ν.maxMean - ν.mean (J n h) ∂canonicalLaw ν uniformPolicy n
      ≤ ∫ h, ∑ c ∈ S, (ν.maxMean - ν.mean c) * (E c).indicator 1 h
          ∂canonicalLaw ν uniformPolicy n :=
        integral_mono_of_nonneg (ae_of_all _ fun h ↦ sub_nonneg.2 (ν.mean_le_maxMean _))
          (integrable_finsetSum _ hint) (ae_of_all _ hpt)
    _ = ∑ c ∈ S, (ν.maxMean - ν.mean c) * (canonicalLaw ν uniformPolicy n).real (E c) := by
        rw [integral_finsetSum _ hint]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [integral_const_mul, integral_indicator_one (hEm c)]
    _ ≤ _ := by
        refine sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left ?_ (mem_filter.1 hc).2.le
        have hca : c ≠ a := by
          rintro rfl
          simp [hS, ha] at hc
        rw [canonical_uniform_eq_map, map_measureReal_apply
          (measurable_detRun (fun _ ↦ measurable_const) n) (hEm c)]
        have hpre : (fun x ↦ detRun cycleAction x n) ⁻¹' E c =
            {x | UCB.empMean (fun s ↦ x s a) (n / k) ≤ UCB.empMean (fun s ↦ x s c) (n / k)} := by
          ext x
          simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, histMean_detRun_cycleAction]
        rw [hpre, ← ha]
        exact measureReal_empMean_le_le hν hca (ha ▸ ν.mean_le_maxMean c) _

end Cslib.MachineLearning.Bandit
