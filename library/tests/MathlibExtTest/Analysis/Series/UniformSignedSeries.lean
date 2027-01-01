/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.UniformSignedSeries
import MathlibExt.Analysis.SeriesOfFunctionsExamples
import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic

open Filter Set Finset MathlibExt.UniformSignedSeries
open scoped Topology

private noncomputable def bump (n : ℕ) (x : ℝ) : ℝ :=
  if 1 / ((n : ℝ)+2) < x ∧ x < 1 / ((n : ℝ)+1) then 1 / ((n : ℝ)+1) else 0

-- Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.8, p. 152: main gives uniform
-- convergence for the nonnegative bumps and divergence of the sum of their suprema. The
-- additional conclusion below is uniform convergence for each choice of signs and omissions.
example : (∀ u : ℕ → Bool, ∃ L, TendstoUniformly (fun N (x : Set.Icc (0 : ℝ) 1) ↦
    ∑ n ∈ range N, if u n then bump n x else -bump n x) L atTop) ∧
    (∀ u : ℕ → Bool, ∃ L, TendstoUniformly (fun N (x : Set.Icc (0 : ℝ) 1) ↦
      ∑ n ∈ range N, if u n then bump n x else 0) L atTop) ∧
    ¬ Summable (fun n ↦ sSup ((fun x ↦ |bump n x|) '' Set.Icc 0 1)) := by
  obtain ⟨hc, hd⟩ := Real.tendstoUniformlyOn_sum_bumps_and_not_summable_sup
  have hn (n : ℕ) (x : ℝ) : 0 ≤ bump n x := by unfold bump; split <;> positivity
  have ha : ∃ L, TendstoUniformly (fun N (x : Set.Icc (0 : ℝ) 1) ↦
      ∑ n ∈ range N, |bump n x|) L atTop := by
    simp_rw [abs_of_nonneg (hn _ _)]
    exact ⟨_, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hc⟩
  exact ⟨(absolute_iff_all_signs _).mp ha, (absolute_iff_all_subseries _).mp ha, hd⟩

-- A diagonal spike has finite support in n at each point but no uniformly Cauchy tails.
-- Prescribe the first twenty signs and obtain a single extension witnessing the obstruction.
private def spike (n x : ℕ) : ℝ := if x = n then 1 else 0

private lemma spike_bad : ¬ ∃ L, TendstoUniformly
    (fun N (x : ℕ) ↦ ∑ n ∈ range N, |spike n x|) L atTop := by
  rintro ⟨L, h⟩
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn 1 zero_lt_one
  have H := hN (N+1) (by omega) N le_rfl N (mem_univ _)
  simp [sum_range_succ, spike] at H

example (v : ℕ → Bool) : ∃ (u : ℕ → Bool) (ε : ℝ), 0 < ε ∧ (∀ n < 20, u n = v n) ∧
    ∀ N : ℕ, ∃ p ≥ N, ∃ q > p, ∃ x, ε ≤
      ∑ n ∈ Finset.Ico p q, if u n then spike n x else -spike n x := by
  obtain ⟨ε, he, extn⟩ := exists_bad_sign_extension spike spike_bad
  obtain ⟨u, hu, bad⟩ := extn 20 v
  exact ⟨u, ε, he, hu, bad⟩

-- Even though every point sees just one nonzero term, some mask fails uniform convergence.
example : ∃ u : ℕ → Bool, ¬ ∃ L, TendstoUniformly
    (fun N x ↦ ∑ n ∈ range N, if u n then spike n x else 0) L atTop := by
  classical
  exact not_forall.mp (fun h ↦ spike_bad ((absolute_iff_all_subseries spike).mpr h))

-- For the alternating harmonic series the successful signs are dense but meagre.
-- Changing the signs of a finite prefix adds a constant to all sufficiently large partial sums.
private noncomputable def ah (n : ℕ) : ℝ := (-1 : ℝ)^n / ((n : ℝ)+1)

example :
    let S := {u : ℕ → Bool | ∃ l : ℝ, Tendsto
      (fun N ↦ ∑ n ∈ range N, if u n then ah n else -ah n) atTop (𝓝 l)}
    Dense S ∧ IsMeagre S := by
  dsimp only
  constructor
  · intro v
    let u (K n : ℕ) := if n < K then v n else true
    refine mem_closure_of_tendsto (f := u) (b := atTop) ?_ ?_
    · apply tendsto_pi_nhds.mpr; intro i; apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with K hK; simp [u, hK]
    · apply Filter.Eventually.of_forall; intro K
      let c := ∑ n ∈ range K, ((if u K n then ah n else -ah n) - ah n)
      refine ⟨Real.log 2+c, (Real.tendsto_sum_alternating_harmonic.add_const c).congr' ?_⟩
      filter_upwards [eventually_ge_atTop K] with N hN
      rw [← sum_range_add_sum_Ico (fun n ↦ if u K n then ah n else -ah n) hN]
      have eqt : (∑ n ∈ Finset.Ico K N, if u K n then ah n else -ah n) =
          ∑ n ∈ Finset.Ico K N, ah n := sum_congr rfl fun n hn ↦ by
        simp [u, not_lt.mpr (Finset.mem_Ico.mp hn).1]
      rw [eqt, sum_Ico_eq_sub _ hN]; dsimp [c]; rw [sum_sub_distrib]; dsimp [ah]; ring
  · by_contra h
    have h' : ¬ IsMeagre {u : ℕ → Bool | ∃ L, TendstoUniformly
        (fun N (_ : Unit) ↦ ∑ n ∈ range N, if u n then ah n else -ah n) L atTop} := by
      intro small; apply h; apply IsMeagre.mono _ small
      rintro u ⟨l, hl⟩; exact ⟨fun _ ↦ l, hl.tendstoUniformly_const⟩
    obtain ⟨L, hL⟩ := (absolute_iff_nonmeagre_signs (fun n (_ : Unit) ↦ ah n)).mpr h'
    have hp := hL.tendsto_at ()
    have eqabs (n : ℕ) : |ah n| = 1 / ((n : ℝ)+1) := by
      simp [ah, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
    simp_rw [eqabs] at hp
    exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop _ hp

-- Failure of uniform absolute convergence forces a *single* signing of the diagonal spikes to fail.
example : ∃ u : ℕ → Bool, ¬ ∃ L, TendstoUniformly (fun N x ↦
    ∑ n ∈ range N, if u n then spike n x else -spike n x) L atTop := by
  classical
  exact not_forall.mp (fun h ↦ spike_bad ((absolute_iff_all_signs spike).mpr h))

-- The good signings are nonmeagre even though these bumps have no summable sup-norm bound.
example : (¬ IsMeagre {u : ℕ → Bool | ∃ L, TendstoUniformly (fun N (x : Set.Icc (0:ℝ) 1) ↦
    ∑ n ∈ range N, if u n then bump n x else -bump n x) L atTop}) ∧
    ¬ Summable (fun n ↦ sSup ((fun x ↦ |bump n x|) '' Set.Icc 0 1)) := by
  obtain ⟨hc,hd⟩ := Real.tendstoUniformlyOn_sum_bumps_and_not_summable_sup
  refine ⟨(absolute_iff_nonmeagre_signs (fun n (x : Set.Icc (0:ℝ) 1) ↦ bump n x)).mp ?_,hd⟩
  have hn (n : ℕ) (x : ℝ) : 0 ≤ bump n x := by unfold bump; split <;> positivity
  simp_rw [abs_of_nonneg (hn _ _)]
  exact ⟨_, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hc⟩
