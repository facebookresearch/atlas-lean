/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates
import Mathlib.Tactic

/-!
# A finite window of direct tracking
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} [NeZero k]

omit [NeZero k] in
private lemma prefix_state_step {n : ℕ} (ω : Trajectory k) :
    Trajectory.prefix (n + 1) ω = Fin.snoc (Trajectory.prefix n ω) (ω n) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [Trajectory.prefix]
  | cast i => simp [Trajectory.prefix]

private lemma ae_counts_recur (ν : StochasticBandit k) (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h => (w n h a).toReal) :
    ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw), ∀ n a,
      pullCount a (Trajectory.prefix (n + 1) ω) = pullCount a (Trajectory.prefix n ω) +
        if dTrackingArm n (fun i => pullCount i (Trajectory.prefix n ω))
          (w n (Trajectory.prefix n ω)) = a then 1 else 0 := by
  classical
  rw [ae_all_iff]
  intro n
  let f (h : History k n) := dTrackingArm n (fun i => pullCount i h) (w n h)
  have hf : Measurable f := measurable_dTrackingArm w hw n
  let π := dTrackingPolicy w hw
  let g (ω : Trajectory k) := (Trajectory.prefix n ω, (ω n).1)
  have hg : Measurable g := (Trajectory.measurable_prefix n).prodMk (measurable_pi_apply n).fst
  have hmap : (trajectoryLaw ν π).map g = canonicalLaw ν π n ⊗ₘ π.kernel n := by
    let j := Fin.last n
    change _ = canonicalLaw ν π j ⊗ₘ π.kernel j
    rw [← map_take_action_canonicalLaw ν π j, ← map_prefix_trajectoryLaw ν π (n + 1),
      Measure.map_map (History.measurable_take_action j) (Trajectory.measurable_prefix _)]
    rfl
  have hpair : ∀ᵐ z ∂(canonicalLaw ν π n ⊗ₘ π.kernel n), z.2 = f z.1 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
    filter_upwards with h
    change ∀ᵐ b ∂Measure.dirac (f h), b = f h
    simp
  rw [← hmap] at hpair
  filter_upwards [ae_of_ae_map hg.aemeasurable hpair] with ω hω
  change (ω n).1 = f (Trajectory.prefix n ω) at hω
  intro a
  rw [prefix_state_step, pullCount_snoc, hω]

omit [NeZero k] in
private lemma proportions_close_of_upper (x : Fin k → ℝ) (v : PMF (Fin k))
    (hxsum : ∑ i, x i = 1) {e ε : ℝ} (he : 0 ≤ e) (h₁ : e < ε) (h₂ : k * e < ε)
    (hx : ∀ i, x i ≤ (v i).toReal + e) (a : Fin k) : |x a - (v a).toReal| < ε := by
  classical
  have hsum : ∑ i, (v i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => v.apply_ne_top i)]
    simpa [tsum_fintype] using congrArg ENNReal.toReal v.tsum_coe
  let other := univ.erase a
  have h := sum_le_sum (s := other) (fun i _ => hx i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have hx' := Finset.sum_erase_add (s := univ) (f := x) (mem_univ a)
  have hv' := Finset.sum_erase_add (s := univ) (f := fun i => (v i).toReal) (mem_univ a)
  change (∑ i ∈ other, x i) + _ = _ at hx'
  change (∑ i ∈ other, (v i).toReal) + _ = _ at hv'
  rw [hxsum] at hx'; rw [hsum] at hv'
  have hc : other.card ≤ k := by simp [other]
  have hce := mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (other.card : ℝ) ≤ k) he
  rw [abs_lt]; constructor <;> linarith [hx a]

private lemma finite_tracking_cap (N : ℕ → Fin k → ℕ) (u : ℕ → PMF (Fin k))
    (step : ∀ t i, N (t + 1) i = N t i + if dTrackingArm t (N t) (u t) = i then 1 else 0)
    (total : ∀ t, ∑ a, N t a = t) (v : PMF (Fin k)) {T : ℕ} {η : ℝ} (hη : 0 < η)
    (hroot : Real.sqrt T ≤ η * T)
    (hwindow : ∀ s : ℕ, η * T ≤ s → s ≤ T → ∀ a, (u s a).toReal ≤ (v a).toReal + η) (a : Fin k) :
    (N T a : ℝ) ≤ T * ((v a).toReal + η) + 1 := by
  classical
  have est (t : ℕ) (ht : t ≤ T) : (N t a : ℝ) ≤ T * ((v a).toReal + η) + 1 := by
    induction t with
    | zero =>
      have hz := (single_le_sum (f := N 0) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq
        (total 0)
      simp only [Nat.le_zero] at hz
      simp only [hz, Nat.cast_zero]
      positivity
    | succ s ih =>
      have hs : s ≤ T := by omega
      have hT : (s : ℝ) ≤ T := by exact_mod_cast hs
      have hv : 0 ≤ (v a).toReal := ENNReal.toReal_nonneg
      let j := dTrackingArm s (N s) (u s)
      by_cases hj : j = a
      · rw [step]; change (↑(N s a + if j = a then 1 else 0 : ℕ) : ℝ) ≤ _
        rw [ite_eq_left hj, Nat.cast_add, Nat.cast_one]
        apply add_le_add_left
        by_cases hlate : η * T ≤ s
        · have hc := dTrackingArm_count_le s (N s) (u s) (total s)
          change (N s j : ℝ) ≤ max (Real.sqrt s) (s * (u s j).toReal) at hc
          rw [hj] at hc
          apply hc.trans (max_le ?_ ?_)
          · have hr := Real.sqrt_le_sqrt hT
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hv]
          · exact mul_le_mul hT (hwindow s hlate hs a) ENNReal.toReal_nonneg (Nat.cast_nonneg _)
        · have cnt := (single_le_sum (f := N s) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq
              (total s)
          have hc : (N s a : ℝ) ≤ s := by exact_mod_cast cnt
          have hlt := lt_of_not_ge hlate
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hv]
      · rw [step]; change (↑(N s a + if j = a then 1 else 0 : ℕ) : ℝ) ≤ _
        simpa [hj] using ih hs
  exact est T le_rfl

/-- **Finite-window direct tracking.** Fix target proportions $v$ on $k>0$ arms, a tolerance
$\varepsilon>0$, arbitrary stochastic arm laws, and measurable history-dependent allocations.
There is $0<\eta\le1$ such that at every sufficiently large horizon $T$, almost surely the
following implication holds for the direct-tracking policy with square-root exploration.
If each target coordinate for every integer round $s\in[\eta T,T]$ is at most $v_a+\eta$,
then every realized pull proportion $N_a(T)/T$ is within $\varepsilon$ of $v_a$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix D, Lemma 20
(PDF p. 28, for empirical optimal allocations); the source does not state this linear-window
form. -/
theorem ae_dTracking_window (ν : StochasticBandit k) (w : ∀ n, History k n → PMF (Fin k))
    (hw : ∀ n a, Measurable fun h => (w n h a).toReal) (v : PMF (Fin k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ t : ℕ in atTop,
      ∀ᵐ ω ∂trajectoryLaw ν (dTrackingPolicy w hw),
        (∀ s : ℕ, η * t ≤ s → s ≤ t → ∀ a,
          (w s (Trajectory.prefix s ω) a).toReal ≤ (v a).toReal + η) →
        ∀ a, |(pullCount a (Trajectory.prefix t ω) : ℝ) / t - (v a).toReal| < ε := by
  let η := min (1 : ℝ) (ε / (4 * (k + 1 : ℝ)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hηε : η * (4 * (k + 1 : ℝ)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  have hs := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 / η)
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / η)] with t hst ht het
  have hroot : Real.sqrt t ≤ η * t := by
    change 1 / η ≤ Real.sqrt t at hst
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hst) (Real.sqrt_nonneg t)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg t)]
  have hlarge := (div_le_iff₀ hη).mp het
  filter_upwards [ae_counts_recur ν w hw] with ω hω
  intro hwin a
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hsum : ∑ i, (pullCount i (Trajectory.prefix t ω) : ℝ) / t = 1 := by
    rw [← sum_div, ← Nat.cast_sum, sum_pullCount, div_self ht'.ne']
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  refine proportions_close_of_upper _ v hsum (e := 2 * η) (by positivity) (by nlinarith)
    (by nlinarith) (fun i => ?_) a
  rw [div_le_iff₀ ht']
  have h := finite_tracking_cap (fun n i => pullCount i (Trajectory.prefix n ω))
    (fun n => w n (Trajectory.prefix n ω)) hω (fun _ => sum_pullCount _) v hη hroot hwin i
  nlinarith

end Cslib.MachineLearning.Bandit
