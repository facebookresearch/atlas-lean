/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The least start of an impossible Egyptian fraction (Erdős Problem 294)

Erdős Problem 294: let `t(N)` be the least `t` such that `1 = 1/n₁ + ⋯ + 1/n_k` has no solution with
`t = n₁ < ⋯ < n_k ≤ N`. Estimate `t(N)`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.EgyptianHarmonicCutoff
import MathlibExt.NumberTheory.EgyptianLeastStart.PrescribedFirst
import MathlibExt.NumberTheory.EgyptianLeastStart.PrimeStart

@[expose] public section

namespace MathlibExt.NumberTheory.EgyptianLeastStartBoundErdosProblem294Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #294, https://www.erdosproblems.com/294 (status
PROVED). UnsolvedMath record UM-30006810 (`EP-294`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The estimate is stated as the bounds recorded as the solution (up to `(log log N)^{O(1)}`):
`N / ((log N)(log log N)³ (log log log N)^K) ≪ t(N) ≪ N / log N` for some constant `K`, with `≪` as
`IsBigO` at infinity. `t(N)` ranges over positive `t` (`t(N) ≤ N + 1`; elementary, not proved here).
Compared with the formal-conjectures statement `ErdosProblems/294.lean` (equivalent; no code
imported).
-/

open Filter Asymptotics

/-- Some finite `S ⊆ ℕ` with least element `t` and all elements `≤ N` has `∑_{n ∈ S} 1/n = 1` in
`ℚ`. For `t ≥ 1`: `1 = 1/n₁ + ⋯ + 1/n_k` has a solution with `t = n₁ < ⋯ < n_k ≤ N`. For `t = 0`,
as `1/0 = 0` in `ℚ`, it holds exactly when `N ≥ 1` (take `S = {0, 1}`). -/
def HasSolutionFrom (t N : ℕ) : Prop :=
  ∃ S : Finset ℕ, t ∈ S ∧ (∀ n ∈ S, t ≤ n ∧ n ≤ N) ∧ ∑ n ∈ S, (1 : ℚ) / n = 1

/-- `t(N)`: the least positive integer `t` for which there is no such solution. Not proved here:
`t(N) ≤ N + 1`, since `t = N + 1` has no solution (elementary). -/
noncomputable def leastStartWithoutSolution (N : ℕ) : ℕ :=
  sInf {t | 0 < t ∧ ¬ HasSolutionFrom t N}

/-- Erdős Problem 294, as estimated by Liu and Sawhney:
`N / ((log N) (log log N)³ (log log log N)^K) ≪ t(N) ≪ N / log N` for some constant `K`. -/
def leastStartWithoutSolutionBounds : Prop :=
  (∃ K : ℝ, (fun N : ℕ => (N : ℝ) / (Real.log N * Real.log (Real.log N) ^ 3 *
      Real.log (Real.log (Real.log N)) ^ K)) =O[atTop]
      fun N : ℕ => (leastStartWithoutSolution N : ℝ)) ∧
    (fun N : ℕ => (leastStartWithoutSolution N : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) / Real.log N

/-- Apply `Nat.sInf_mem` using the impossible positive start `N+1`. -/
private theorem least_spec (N : ℕ) :
    0 < leastStartWithoutSolution N ∧
      ¬HasSolutionFrom (leastStartWithoutSolution N) N := by
  have h : {t | 0 < t ∧ ¬HasSolutionFrom t N}.Nonempty := by
    refine ⟨N + 1, Nat.succ_pos _, ?_⟩
    rintro ⟨s, hs, hb, _⟩
    exact Nat.not_succ_le_self _ (hb _ hs).2
  exact Nat.sInf_mem h

/-- Every fixed positive start eventually works, by applying `exists_egyptian_above`
to the remainder after the first term when the start exceeds one. -/
private theorem fixed_start {t : ℕ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, HasSolutionFrom t N := by
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with rfl | ht'
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact ⟨{1}, by simp, by simpa using hN, by simp⟩
  have htq : (1 : ℚ) < t := by exact_mod_cast ht'
  have hp : (0 : ℚ) < 1 - 1 / t :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using htq))
  obtain ⟨s, hs, he⟩ := exists_egyptian_above _ hp t
  filter_upwards [eventually_ge_atTop (s.sup id), eventually_ge_atTop t] with N hn hN
  refine ⟨insert t s, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro n h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨le_rfl, hN⟩
    · exact ⟨(hs n h).le, (Finset.le_sup (f := id) h).trans hn⟩
  · rw [Finset.sum_insert (fun h => (hs t h).false), he, add_sub_cancel]

/-- By `Filter.eventually_all_finset`, the finitely many positive starts below any
fixed threshold eventually work simultaneously. -/
private theorem least_tendsto : Tendsto leastStartWithoutSolution atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have h : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Finset.Ico 1 b, HasSolutionFrom t N :=
    (eventually_all_finset _).mpr fun _ ht => fixed_start (Finset.mem_Ico.mp ht).1
  filter_upwards [h] with N hN
  by_contra! hlt
  exact (least_spec N).2 (hN _ (Finset.mem_Ico.mpr ⟨(least_spec N).1, hlt⟩))

/-- Apply `EgyptianLeastStart.prescribed_first` at the least impossible start to
obtain the lower estimate with the exponent zero. -/
private theorem lower_bound :
    (fun N : ℕ => (N : ℝ) / (Real.log N * Real.log (Real.log N) ^ 3)) =O[atTop]
      fun N : ℕ => (leastStartWithoutSolution N : ℝ) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound 440000000 ?_
  filter_upwards [least_tendsto.eventually EgyptianLeastStart.prescribed_first,
    (hl.comp least_tendsto).eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with N h hlt hlN hllN
  let t := leastStartWithoutSolution N
  change 1 ≤ Real.log (t : ℝ) at hlt
  change 1 ≤ Real.log (N : ℝ) at hlN
  change 1 ≤ Real.log (Real.log (N : ℝ)) at hllN
  have hd : 1 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ^ 3 :=
    one_le_mul_of_one_le_of_one_le hlN (one_le_pow₀ hllN)
  have hd' := zero_lt_one.trans_le hd
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) hd'.le),
    Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hd']
  by_contra! hbad
  have htN : (t : ℝ) ≤ N := by
    calc
      _ ≤ 440000000 * (t : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hd
      _ ≤ _ := hbad.le
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (least_spec N).1
  have hlog := Real.log_le_log ht0 htN
  have hlog' := Real.log_le_log (zero_lt_one.trans_le hlt) hlog
  have hnn := Real.log_nonneg hlt
  obtain ⟨s, hs, hb, he⟩ := h
  apply (least_spec N).2
  refine ⟨s, hs, fun n hn => ⟨(hb n hn).1, (Nat.cast_le (α := ℝ)).mp ?_⟩, he⟩
  apply (hb n hn).2.trans
  rw [mul_assoc (440000000 * (t : ℝ))]
  exact le_trans (by gcongr) hbad.le

/-- Apply `Nat.sInf_le` to the start given by `EgyptianLeastStart.forbidden_prime`. -/
private theorem upper_bound :
    (fun N : ℕ => (leastStartWithoutSolution N : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) / Real.log N := by
  refine IsBigO.of_bound 22 ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  obtain ⟨p, hp, hle, h⟩ := EgyptianLeastStart.forbidden_prime hN
  have he : leastStartWithoutSolution N ≤ p := by
    apply Nat.sInf_le
    refine ⟨hp.pos, ?_⟩
    rintro ⟨s, hs, hb, he⟩
    exact h s hs hb he
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (Real.log_natCast_nonneg _))]
  exact (Nat.cast_le.mpr he).trans hle

/--
Resolved true: Erdős and Graham showed `t(N) ≪ N / log N`, and Liu and Sawhney proved `t(N) ≫ N /
((log N)(log log N)³ (log log log N)^{O(1)})`. erdosproblems.com/294 lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #294, https://www.erdosproblems.com/294 (status
PROVED); resolution: Y. P. Liu and M. Sawhney, On further questions regarding unit fractions,
arXiv:2404.07113 (2024), Theorem 1.6; erdosproblems.com/294: solved by Liu and Sawhney up to (log
log N)^{O(1)}: N/((log N)(log log N)^3 (log log log N)^{O(1)}) ≪ t(N) ≪ N/log N, the upper bound due
to Erdős and Graham [ErGr80], https://arxiv.org/abs/2404.07113.
-/
public theorem leastStartWithoutSolutionBounds_holds : leastStartWithoutSolutionBounds := by
  refine ⟨⟨0, ?_⟩, upper_bound⟩
  simpa only [Real.rpow_zero, mul_one] using lower_bound

end MathlibExt.NumberTheory.EgyptianLeastStartBoundErdosProblem294Wanted
