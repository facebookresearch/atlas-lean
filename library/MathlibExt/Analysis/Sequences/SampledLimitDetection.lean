/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Detecting convergence from sampled values under bounds on the step sizes

A nondecreasing real clock $t$ assigns budget $t_{n + 1}-t_n$ to step $n$. The distance from
$t_n$ to the set of sampled clock values is the largest possible excursion invisible at the
checkpoints, attained by one real sequence at every index. Inside a gap, only its two ends
matter. When individual clock steps vanish, the length of the entire gap is the appropriate
convergence test; without that extra hypothesis a large gap can consist of just one jump.
-/

public section

open Set Metric Filter Topology

namespace Real

/-- **Distance from a clock value to the sampled clock values.**
For a real clock $t$ and checkpoint indices $f(k)$, take the infimum of the distances from
$t_n$ to all the sampled values $t_{f(k)}$.

Source: defined here. -/
@[expose] noncomputable def checkpointRadius (t : ℕ → ℝ) (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  infDist (t n) (range (t ∘ f))

private lemma at_sample (t : ℕ → ℝ) (f : ℕ → ℕ) (k : ℕ) : checkpointRadius t f (f k) = 0 :=
  infDist_zero_of_mem ⟨k,rfl⟩

private lemma radius_step {t : ℕ → ℝ} (ht : Monotone t) (f : ℕ → ℕ) (n : ℕ) :
    |checkpointRadius t f (n + 1) - checkpointRadius t f n| ≤ t (n + 1) - t n := by
  have h := (lipschitz_infDist_pt (range (t ∘ f))).dist_le_mul (t (n + 1)) (t n)
  unfold checkpointRadius
  simpa only [dist_eq, NNReal.coe_one, one_mul,
    abs_of_nonneg (sub_nonneg.mpr (ht n.le_succ))] using h

private lemma between_cost {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (t : ℕ → ℝ)
    (hx : ∀ k, dist (x k) (x (k + 1)) ≤ t (k + 1) - t k) {i j : ℕ} (h : i ≤ j) :
    dist (x i) (x j) ≤ t j - t i := by
  calc _ ≤ ∑ k ∈ Finset.Ico i j, dist (x k) (x (k + 1)) := dist_le_Ico_sum_dist x h
    _ ≤ ∑ k ∈ Finset.Ico i j, (t (k + 1) - t k) := Finset.sum_le_sum fun k _ ↦ hx k
    _ = _ := by rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]; ring

/-- **Greatest excursion invisible at all checkpoints, simultaneously at every index.**
Fix a nondecreasing real clock $t$ and any schedule $f$ of checkpoint indices. Among real
sequences vanishing at the checkpoints and satisfying $|x_{n + 1}-x_n|\le t_{n + 1}-t_n$,
the greatest absolute-value profile in pointwise order is the clock distance to the
sampled times. A single sequence attains the profile even when the clock has plateaus.

Source: proved here. -/
theorem isGreatest_checkpoint_excursion (t : ℕ → ℝ) (ht : Monotone t) (f : ℕ → ℕ) :
    IsGreatest {v : ℕ → ℝ | ∃ x : ℕ → ℝ, (∀ k, x (f k) = 0) ∧
      (∀ n, |x (n + 1) - x n| ≤ t (n + 1) - t n) ∧ v = fun n ↦ |x n|} (checkpointRadius t f) := by
  refine ⟨⟨checkpointRadius t f,at_sample t f,radius_step ht f,funext fun n ↦
    (abs_of_nonneg (infDist_nonneg : 0 ≤ checkpointRadius t f n)).symm⟩,?_⟩
  rintro _ ⟨x,hz,hx,rfl⟩ n; apply (le_infDist (range_nonempty _)).mpr; rintro _ ⟨k,rfl⟩
  have hs (i : ℕ) : dist (x i) (x (i + 1)) ≤ t (i + 1) - t i := by
    rw [dist_comm,dist_eq]; exact hx i
  change |x n| ≤ dist (t n) (t (f k)); rcases le_total n (f k) with h | h
  · have H := between_cost x t hs h
    rw [hz,dist_eq,sub_zero] at H
    rw [dist_eq,abs_of_nonpos (sub_nonpos.mpr (ht h)), neg_sub]; exact H
  · have H := between_cost x t hs h
    rw [hz,dist_eq,zero_sub,abs_neg] at H
    rw [dist_eq,abs_of_nonneg (sub_nonneg.mpr (ht h))]; exact H

/-- **Two neighboring checkpoints give the exact invisible excursion.**
For nondecreasing checkpoint indices $f$ and a nondecreasing clock $t$, at every index
$n$ between $f(k)$ and $f(k + 1)$ the radius equals the smaller of the two clock distances
back to the left checkpoint and forward to the right checkpoint.

Source: proved here. -/
theorem checkpointRadius_between (t : ℕ → ℝ) (ht : Monotone t) (f : ℕ → ℕ) (hf : Monotone f)
    {n k : ℕ} (hl : f k ≤ n) (hr : n ≤ f (k + 1)) :
    checkpointRadius t f n = min (t n - t (f k)) (t (f (k + 1)) - t n) := by
  have h (j : ℕ) : checkpointRadius t f n ≤ |t n - t (f j)| := infDist_le_dist_of_mem ⟨j,rfl⟩
  apply le_antisymm
  · exact le_min (by simpa only [abs_of_nonneg (sub_nonneg.mpr (ht hl))] using h k)
      (by simpa only [abs_of_nonpos (sub_nonpos.mpr (ht hr)), neg_sub] using h (k + 1))
  · apply (le_infDist (range_nonempty _)).mpr; rintro _ ⟨j,rfl⟩
    change _ ≤ |t n - t (f j)|
    rcases le_or_gt j k with H | H
    · have hj := ht (hf H); linarith only [min_le_left (t n - t (f k)) (t (f (k + 1)) - t n), hj,
        le_abs_self (t n - t (f j))]
    · have hj := ht (hf (Nat.succ_le_of_lt H)); linarith only
        [min_le_right (t n - t (f k)) (t (f (k + 1)) - t n),hj,neg_le_abs (t n - t (f j))]

private lemma bracket {f : ℕ → ℕ} (hf : StrictMono f) {k n : ℕ} (hn : f k ≤ n) :
    ∃ j ≥ k, f j ≤ n ∧ n ≤ f (j + 1) := by
  let j := Nat.findGreatest (fun i ↦ f i ≤ n) n
  have hk : k ≤ n := (hf.id_le k).trans hn
  refine ⟨j,Nat.le_findGreatest hk hn,Nat.findGreatest_spec (P := fun i ↦ f i ≤ n) hk hn,?_⟩
  by_contra! H
  have hh : j + 1 ≤ n := (hf.id_le (j + 1)).trans H.le
  exact Nat.findGreatest_is_greatest (P := fun i ↦ f i ≤ n) (lt_add_one j) hh H.le

/-- **A vanishing checkpoint radius detects limits for all clock-controlled trajectories.**
Fix a strictly increasing sampling schedule and a nondecreasing clock $t$. If the clock
distance to the checkpoints tends to zero, every trajectory in any pseudometric space
with step sizes at most the corresponding clock increments converges to the limit of its
samples whenever those samples converge. No completeness of the space is needed.

Source: proved here. -/
theorem tendsto_of_sampled_clock {X : Type*} [PseudoMetricSpace X] (t : ℕ → ℝ) (ht : Monotone t)
    (f : ℕ → ℕ) (hf : StrictMono f) (hr : Tendsto (checkpointRadius t f) atTop (𝓝 0))
    (x : ℕ → X) (hx : ∀ n, dist (x n) (x (n + 1)) ≤ t (n + 1) - t n) {z : X}
    (hz : Tendsto (x ∘ f) atTop (𝓝 z)) : Tendsto x atTop (𝓝 z) := by
  apply Metric.tendsto_atTop.mpr; intro ε hε
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hz (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually_lt_const (half_pos hε))
  refine ⟨max N (f K), fun n hn ↦ ?_⟩
  obtain ⟨j,hj,hl,hu⟩ := bracket hf ((le_max_right ..).trans hn)
  have H := hN n ((le_max_left ..).trans hn)
  rw [checkpointRadius_between t ht f hf.monotone hl hu] at H
  rcases lt_or_ge (t n - t (f j)) (ε/2) with h | h
  · have hh := between_cost x t hx hl; rw [dist_comm] at hh
    have hb := hK j hj; change dist (x (f j)) z < _ at hb
    linarith only [h, hh, hb, dist_triangle (x n) (x (f j)) z]
  · have h' := (min_lt_iff.mp H).resolve_left h.not_gt
    have hh := between_cost x t hx hu
    have hb := hK (j + 1) (by omega); change dist (x (f (j + 1))) z < _ at hb
    linarith only [h',hh,hb,dist_triangle (x n) (x (f (j + 1))) z]

/-- **Which checkpoints detect all real limits under a prescribed step budget.**
Let $t$ be a nondecreasing real sequence and let $f$ be strictly increasing checkpoint indices. The
following are equivalent: every real sequence $x$ with $|x_{n+1}-x_n| \le t_{n+1}-t_n$ for all $n$
whose samples $x_{f(k)}$ converge to some $z \in \mathbb{R}$ converges to $z$; and the distance from
$t_n$ to the set $\{t_{f(k)} : k \in \mathbb{N}\}$ of sampled values tends to $0$ as $n \to \infty$.

Source: proved here. -/
theorem sampled_limit_detection_iff (t : ℕ → ℝ) (ht : Monotone t) (f : ℕ → ℕ) (hf : StrictMono f) :
    (∀ (x : ℕ → ℝ) (z : ℝ), (∀ n, |x (n + 1) - x n| ≤ t (n + 1) - t n) →
      Tendsto (x ∘ f) atTop (𝓝 z) → Tendsto x atTop (𝓝 z)) ↔
      Tendsto (checkpointRadius t f) atTop (𝓝 0) := by
  constructor
  · intro h; apply h _ 0 (radius_step ht f)
    simpa only [Function.comp_def, at_sample] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · intro h x z hx hz; exact tendsto_of_sampled_clock t ht f hf h x (fun n ↦ by
      rw [dist_comm, dist_eq]; exact hx n) hz

/-- **Vanishing individual step budgets turn the radius test into a checkpoint gap test.**
Suppose a nondecreasing real clock has increments tending to zero and the checkpoint
indices increase strictly. The clock distance to the samples tends to zero if and only
if the clock differences between successive checkpoints tend to zero. The number of
indices in each gap may grow without bound.

Source: proved here. -/
theorem checkpointRadius_tendsto_zero_iff_gap (t : ℕ → ℝ) (ht : Monotone t) (f : ℕ → ℕ)
    (hf : StrictMono f) (hs : Tendsto (fun n ↦ t (n + 1) - t n) atTop (𝓝 0)) :
    Tendsto (checkpointRadius t f) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ t (f (k + 1)) - t (f k)) atTop (𝓝 0) := by
  constructor
  · intro hr; apply Metric.tendsto_atTop.mpr; intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually_lt_const (by positivity : 0 < ε / 4))
    obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.eventually_lt_const (by positivity : 0 < ε / 4))
    refine ⟨max N K, fun k hk ↦ ?_⟩
    let a := f k; let b := f (k + 1)
    have hab : a ≤ b := hf.monotone k.le_succ
    have ht' := ht hab
    change dist (t b - t a) 0 < ε
    rw [dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr ht')]
    rcases ht'.eq_or_lt with he | he
    · simpa [he] using hε
    let m := (t a + t b) / 2
    have ex : ∃ i, a ≤ i ∧ m ≤ t i := ⟨b,hab,by dsimp [m]; linarith⟩
    let j := Nat.find ex
    have hj : a ≤ j ∧ m ≤ t j := Nat.find_spec ex
    have hb : j ≤ b := Nat.find_min' ex ⟨hab,by dsimp [m]; linarith⟩
    have ha : a < j := lt_of_le_of_ne hj.1 (fun h ↦ by
      have H := hj.2; rw [← h] at H; dsimp [m] at H; linarith)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hmid : t i < m := lt_of_not_ge (fun h ↦
      (Nat.find_min ex (show i < j by omega)) ⟨by omega,h⟩)
    have h₁ := hN j ((le_max_left ..).trans (hk.trans ((hf.id_le k).trans hj.1)))
    have h₂ := hK i ((le_max_right ..).trans (hk.trans ((hf.id_le k).trans (show a ≤ i by omega))))
    rw [checkpointRadius_between t ht f hf.monotone hj.1 hb] at h₁
    change min (t j - t a) (t b - t j) < ε / 4 at h₁
    have H := hj.2; dsimp [m] at H hmid
    rw [min_eq_right (by linarith)] at h₁; rw [hi] at h₁ H; linarith
  · intro h; apply Metric.tendsto_atTop.mpr; intro ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_lt_const hε)
    refine ⟨f K, fun n hn ↦ ?_⟩
    obtain ⟨j,hj,hl,hu⟩ := bracket hf hn
    have hnonneg : 0 ≤ checkpointRadius t f n := infDist_nonneg
    rw [dist_eq,sub_zero,abs_of_nonneg hnonneg,
      checkpointRadius_between t ht f hf.monotone hl hu]
    exact (min_le_left ..).trans_lt ((sub_le_sub_right (ht hu) _).trans_lt (hK j hj))

end Real
