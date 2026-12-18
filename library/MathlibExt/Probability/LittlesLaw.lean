/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.QueueOccupancyArea
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-! # The sample-path form of Little's law -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace WantedExt.Probability

private lemma arrival_le_iff_lt_ncard {a : ℕ → ℝ} (hma : Monotone a)
    (haTop : Tendsto a atTop atTop) (t : ℝ) (i : ℕ) :
    a i ≤ t ↔ i < {j : ℕ | a j ≤ t}.ncard := by
  have hLower : IsLowerSet {j : ℕ | a j ≤ t} := fun _ _ hjk hk => (hma hjk).trans hk
  rcases hLower.eq_univ_or_Iio with hAll | ⟨n, hn⟩
  · obtain ⟨j, hj⟩ := eventually_atTop.mp (haTop.eventually (eventually_gt_atTop t))
    have hj' : j ∈ {j : ℕ | a j ≤ t} := by rw [hAll]; exact Set.mem_univ j
    exact ((hj j le_rfl).not_ge hj').elim
  · rw [← Finset.coe_range] at hn
    rw [hn, Set.ncard_coe_finset, Finset.card_range]
    change i ∈ {j : ℕ | a j ≤ t} ↔ i < n
    rw [hn, Finset.mem_coe, Finset.mem_range]

-- The difference of successive cumulative sums, divided by `n + 1`, tends to zero.
private lemma tendsto_sojourn_div_succ {w : ℕ → ℝ} {avg : ℝ}
    (hAvg : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w i) / (n : ℝ)) atTop (𝓝 avg)) :
    Tendsto (fun n : ℕ => w n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, w i
  have hShift : Tendsto (fun n : ℕ => S (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 avg) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hAvg.comp (tendsto_add_atTop_nat 1)
  have hRatio := tendsto_natCast_div_add_atTop (1 : ℝ)
  have hDiff : Tendsto (fun n : ℕ => S (n + 1) / ((n : ℝ) + 1) -
      (S n / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_one, sub_self] using hShift.sub (hAvg.mul hRatio)
  refine hDiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  simp only [S, Finset.sum_range_succ, add_sub_cancel_left, ← sub_div]

-- A customer in the earlier arrival prefix has left by `t` for all sufficiently large `t`.
private lemma eventually_departures_by {a w : ℕ → ℝ} (hma : Monotone a)
    (haTop : Tendsto a atTop atTop) {rate : ℝ}
    (hRate : Tendsto (fun t : ℝ => ({i : ℕ | a i ≤ t}.ncard : ℝ) / t) atTop (𝓝 rate))
    (hSojourn : Tendsto (fun i : ℕ => w i / ((i : ℝ) + 1)) atTop (𝓝 0))
    {c : ℝ} (hc : c < 1) : ∀ᶠ t : ℝ in atTop, ∀ i, a i ≤ c * t → a i + w i ≤ t := by
  let C := max 1 (rate + 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRateBound : ∀ᶠ t : ℝ in atTop, ({i : ℕ | a i ≤ t}.ncard : ℝ) / t < C :=
    hRate.eventually_lt_const (lt_of_lt_of_le (by linarith : rate < rate + 1) (le_max_right _ _))
  have hδ : 0 < 1 - c := sub_pos.mpr hc
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hSojourn.eventually_lt_const (div_pos hδ hC))
  have hEarly : ∀ᶠ t : ℝ in atTop, ∀ i ∈ Finset.range k, a i + w i ≤ t :=
    (eventually_all_finset (Finset.range k)).2 fun i _ => eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRateBound, hEarly] with t ht hNt hEarly i hi
  by_cases hik : i < k
  · exact hEarly i (Finset.mem_range.mpr hik)
  have hit : a i ≤ t := hi.trans (by simpa using mul_le_mul_of_nonneg_right hc.le ht.le)
  have hIndex : (i : ℝ) + 1 ≤ ({j : ℕ | a j ≤ t}.ncard : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((arrival_le_iff_lt_ncard hma haTop t i).mp hit)
  have hCount : ({j : ℕ | a j ≤ t}.ncard : ℝ) ≤ C * t := ((div_lt_iff₀ ht).mp hNt).le
  have hWait : w i ≤ (1 - c) * t := calc
    w i ≤ ((1 - c) / C) * ((i : ℝ) + 1) :=
      ((div_lt_iff₀ (by positivity)).mp (hk i (Nat.le_of_not_gt hik))).le
    _ ≤ ((1 - c) / C) * (C * t) :=
      mul_le_mul_of_nonneg_left (hIndex.trans hCount) (div_nonneg hδ.le hC.le)
    _ = (1 - c) * t := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  linarith only [hi, hWait]

/-- For nonnegative, nondecreasing arrival times `a` tending to infinity, and nonnegative
sojourn times `w`, suppose the arrival count by time `t` divided by `t` tends to `rate` and
that the average of the first `n` sojourn times (indices `0` through `n - 1`) tends to `avg`.
Then the integral of the number in the system over `[0,t]`, divided by `t`, tends to `rate * avg`.

An arrival at time zero counts, and tied arrivals count separately. Customer `i` is present
on `[a i, a i + w i)`, so a zero sojourn contributes nothing to the occupancy. The statement
requires no ordering of departure times, no stochastic assumptions, and no positive lower
bound on the limiting arrival rate. It uses the counting conventions of
`MetaMathlibExt.integral_queueOccupancy_eq_and_bounds`.

Source: Karl Sigman, [*Notes on Little's Law*][sigman] (2009), §1.1, Theorem 1.1 and its proof.

[sigman]: https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-LL.pdf -/
public theorem littlesLaw_samplePath {a w : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hma : Monotone a) (haTop : Tendsto a atTop atTop)
    (hw : ∀ i, 0 ≤ w i) {rate avg : ℝ}
    (hRate : Tendsto (fun t : ℝ => ({i : ℕ | a i ≤ t}.ncard : ℝ) / t) atTop (𝓝 rate))
    (hAvg : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w i) / (n : ℝ)) atTop (𝓝 avg)) :
    Tendsto (fun t : ℝ =>
      (∫ s in (0 : ℝ)..t, ({i : ℕ | a i ≤ s ∧ s < a i + w i}.ncard : ℝ)) / t)
      atTop (𝓝 (rate * avg)) := by
  classical
  let N (t : ℝ) := {i : ℕ | a i ≤ t}.ncard
  let S (n : ℕ) := ∑ i ∈ Finset.range n, w i
  let area (t : ℝ) := ∫ s in (0 : ℝ)..t, ({i : ℕ | a i ≤ s ∧ s < a i + w i}.ncard : ℝ)
  have hPrefix (t : ℝ) (i : ℕ) : a i ≤ t ↔ i < N t :=
    arrival_le_iff_lt_ncard hma haTop t i
  -- This uses the existence of each arrival, not positivity of the limiting rate.
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (a n)] with t ht
    exact ((hPrefix t n).mp ht).le
  have hSum : Tendsto (fun t : ℝ => S (N t) / t) atTop (𝓝 (rate * avg)) := by
    refine (hRate.mul (hAvg.comp hN)).congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with t htN
    change (N t : ℝ) / t * (S (N t) / (N t : ℝ)) = S (N t) / t
    rw [mul_comm, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr htN.ne')]
  have hSojourn := tendsto_sojourn_div_succ hAvg
  have hLower (c : ℝ) (hc : c < 1) :
      ∀ᶠ t : ℝ in atTop, S (N (c * t)) / t ≤ area t / t := by
    have hDepart := eventually_departures_by hma haTop hRate hSojourn hc
    filter_upwards [eventually_gt_atTop (0 : ℝ), hDepart] with t ht hDepart
    apply div_le_div_of_nonneg_right _ ht.le
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i)
      (MetaMathlibExt.integral_queueOccupancy_eq_and_bounds ha hma haTop hw ht.le).2.1
    intro i hi
    have hai := (hPrefix (c * t) i).mpr (Finset.mem_range.mp hi)
    have hdi := hDepart i hai
    have hit : a i ≤ t := (le_add_of_nonneg_right (hw i)).trans hdi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hPrefix t i).mp hit), hdi⟩
  change Tendsto (fun t => area t / t) atTop (𝓝 (rate * avg))
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- Cutoffs `c * t` with `c` approaching one from below give lower limits approaching `L`.
    let L := rate * avg
    have hCutoff : Tendsto (fun c : ℝ => c * L) (𝓝[<] 1) (𝓝 L) := by
      simpa only [id_eq, one_mul] using ((tendsto_id (x := 𝓝 (1 : ℝ))).mul_const L).mono_left
        nhdsWithin_le_nhds
    obtain ⟨c, hcx, hc, hc'⟩ : ∃ c : ℝ, x < c * L ∧ 0 < c ∧ c < 1 :=
      ((hCutoff.eventually_const_lt hx).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hScale : Tendsto (fun t : ℝ => c * t) atTop atTop := tendsto_id.const_mul_atTop hc
    have hScaled : Tendsto (fun t : ℝ => S (N (c * t)) / t) atTop (𝓝 (c * L)) := by
      refine ((hSum.comp hScale).const_mul c).congr fun t => ?_
      change c * (S (N (c * t)) / (c * t)) = S (N (c * t)) / t
      rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
    filter_upwards [hScaled.eventually_const_lt hcx, hLower c hc'] with t h₁ h₂
    exact h₁.trans_le h₂
  · filter_upwards [hSum.eventually_lt_const hx, eventually_gt_atTop (0 : ℝ)] with t h₁ ht
    have hArea := (MetaMathlibExt.integral_queueOccupancy_eq_and_bounds ha hma haTop hw ht.le).2.2
    exact (div_le_div_of_nonneg_right hArea ht.le).trans_lt h₁

end WantedExt.Probability
