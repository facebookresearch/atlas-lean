/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.MeasurableJobSchedules
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.MeasureTheory.Measure.Real

/-!
# Processor time for a finite schedule

A task occupies one half-open interval on its assigned processor. Taking the union on
each processor separately allows tasks on different processors to run simultaneously.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace Cslib.Algorithms.Lean.Parallel

/-- Idle time of one processor through time $C$ is the length of the portion of $[0,C)$
outside its busy set. This is zero for $C\le 0$. For arbitrary sets the length is the
real-valued Lebesgue outer measure.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1,
p. 420, equality in (5) (not read; unverified). -/
@[expose] noncomputable def processorIdleTime (C : ℝ) (busy : Set ℝ) : ℝ :=
  volume.real (Ico 0 C \ busy)

private theorem idle_intervals {T : Type*} (J : Finset T) (s p : T → ℝ)
    (hp : ∀ u, 0 ≤ p u) {C : ℝ} (hC : 0 ≤ C) :
    let busy := ⋃ u ∈ J, Ico (s u) (s u + p u)
    ∃ F : Finset (Set ℝ), (F : Set (Set ℝ)).PairwiseDisjoint id ∧
      (∀ S ∈ F, ∃ a b, a ≤ b ∧ S = Ico a b ∧ volume.real S = b - a) ∧
      Ico 0 C \ busy = ⋃₀ (F : Set (Set ℝ)) ∧
      processorIdleTime C busy = ∑ S ∈ F, volume.real S := by
  classical
  intro busy
  let intervals := {S : Set ℝ | ∃ a b, a ≤ b ∧ S = Ico a b}
  have semiring : IsSetSemiring intervals := by
    -- Reversing the order turns the half-open intervals into open-closed ones.
    have eq : intervals = {S : Set ℝᵒᵈ | ∃ a b, a ≤ b ∧ S = Ioc a b} := by
      ext S
      constructor
      · rintro ⟨a, b, h, rfl⟩
        exact ⟨b, a, h, Set.ext fun _ => and_comm⟩
      · rintro ⟨a, b, h, rfl⟩
        exact ⟨b, a, h, Set.ext fun _ => and_comm⟩
    rw [eq]
    exact IsSetSemiring.Ioc (α := ℝᵒᵈ)
  let window (u : T) := Ico (s u) (s u + p u)
  have inside : (↑(J.image window) : Set (Set ℝ)) ⊆ intervals := by
    intro S hS
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨s u, s u + p u, le_add_of_nonneg_right (hp u), rfl⟩
  obtain ⟨F, hF, hdis, cover⟩ := semiring.exists_disjoint_finset_sdiff_eq
    (show Ico 0 C ∈ intervals from ⟨0, C, hC, rfl⟩) inside
  rw [Finset.coe_image, sUnion_image] at cover
  refine ⟨F, hdis, ?_, cover, ?_⟩
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := hF hS
    exact ⟨a, b, hab, rfl, Real.volume_real_Ico_of_le hab⟩
  · change Ico 0 C \ busy = _ at cover
    rw [processorIdleTime, cover, sUnion_eq_biUnion]
    refine measureReal_biUnion_finset hdis ?_ ?_
    · intro S hS
      obtain ⟨a, b, _, rfl⟩ := hF hS
      exact measurableSet_Ico
    · intro S hS
      obtain ⟨a, b, _, rfl⟩ := hF hS
      exact measure_Ico_lt_top.ne

open Cslib.Scheduling.RealTime

/-- For a measurable single-processor schedule of finitely many jobs, idle time through
any nonnegative time $t$ equals $t$ minus the sum of their accumulated services.
A time is busy exactly when the processor assigns it to some job. The job family may
be empty and the schedule may be preemptive. -/
theorem processorIdleTime_eq_sub_sum_service {n : ℕ} {jobs : Fin n → Job}
    (σ : JobSchedule jobs) (t : ℝ≥0) :
    processorIdleTime t {r | σ.assign r ≠ none} = t - ∑ j, σ.service j t := by
  let runs (j : Option (Fin n)) := Ico 0 (t : ℝ) ∩ σ.assign ⁻¹' {j}
  have cover : (⋃ j ∈ Finset.univ, runs j) = Ico 0 (t : ℝ) := by
    ext r
    simp [runs]
  have dis : (↑(Finset.univ : Finset (Option (Fin n))) : Set _).PairwiseDisjoint runs := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have meas (j) : NullMeasurableSet (runs j) volume :=
    measurableSet_Ico.nullMeasurableSet.inter (σ.measurable_assign (s := {j}) trivial)
  have bound (j) : volume (runs j) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne
  have h := measureReal_biUnion_finset₀ dis.aedisjoint (fun j _ => meas j) (fun j _ => bound j)
  rw [cover, Real.volume_real_Ico, sub_zero, max_eq_left (show 0 ≤ (t : ℝ) from t.2),
    Fintype.sum_option] at h
  have idle : Ico 0 (t : ℝ) \ {r | σ.assign r ≠ none} = runs none := by
    ext r
    simp [runs]
  rw [processorIdleTime, idle, eq_sub_iff_add_eq]
  exact h.symm

/-- **Processor time equals working time plus idle time.** Each task $u$ in a finite
nonempty set runs on one of $m\ge 1$ processors over $[s(u),s(u)+p(u))$, with
nonnegative start and duration. Intervals of distinct tasks on the same processor
are disjoint. Write $C$ for the latest finish, including tasks of duration zero.

Then $mC$ is the sum of the durations plus the sum of the processors' idle times through
$C$. For each processor the unoccupied part of $[0,C)$ is a finite disjoint union of
half-open intervals, and its idle time is the sum of their lengths. The positive
processor count is explicit, though a task and its assignment already imply it.

Source: R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied
Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1,
p. 420, equality in (5) (not read; unverified). -/
theorem processor_time_accounting {T : Type*} [Fintype T] [Nonempty T] {m : ℕ} [_hm : NeZero m]
    (s p : T → ℝ) (cpu : T → Fin m) (hs : ∀ u, 0 ≤ s u) (hp : ∀ u, 0 ≤ p u)
    (disjoint : ∀ u v, u ≠ v → cpu u = cpu v →
      Disjoint (Ico (s u) (s u + p u)) (Ico (s v) (s v + p v))) :
    let C := Finset.univ.sup' Finset.univ_nonempty (fun u => s u + p u)
    let busy (i : Fin m) := ⋃ u ∈ Finset.univ.filter (fun u => cpu u = i), Ico (s u) (s u + p u)
    (m : ℝ) * C = (∑ u, p u) + ∑ i, processorIdleTime C (busy i) ∧
    ∀ i, ∃ F : Finset (Set ℝ), (F : Set (Set ℝ)).PairwiseDisjoint id ∧
      (∀ S ∈ F, ∃ a b, a ≤ b ∧ S = Ico a b ∧ volume.real S = b - a) ∧
      Ico 0 C \ busy i = ⋃₀ (F : Set (Set ℝ)) ∧
      processorIdleTime C (busy i) = ∑ S ∈ F, volume.real S := by
  intro C busy
  have finish (u : T) : s u + p u ≤ C :=
    Finset.le_sup' (fun v => s v + p v) (Finset.mem_univ u)
  have nonneg : 0 ≤ C := by
    obtain ⟨u⟩ := ‹Nonempty T›
    exact (add_nonneg (hs u) (hp u)).trans (finish u)
  let tasks (i : Fin m) := Finset.univ.filter (fun u => cpu u = i)
  refine ⟨?_, fun i => idle_intervals (tasks i) s p hp nonneg⟩
  have idle (i) : processorIdleTime C (busy i) = C - ∑ u ∈ tasks i, p u := by
    have sub : busy i ⊆ Ico 0 C := by
      apply iUnion₂_subset
      exact fun u _ => Ico_subset_Ico (hs u) (finish u)
    have meas : MeasurableSet (busy i) :=
      MeasurableSet.biUnion (tasks i).countable_toSet fun _ _ => measurableSet_Ico
    have dis : (tasks i : Set T).PairwiseDisjoint (fun u => Ico (s u) (s u + p u)) := by
      intro u hu v hv hne
      exact disjoint u v hne ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    rw [processorIdleTime, measureReal_sdiff sub meas measure_Ico_lt_top.ne,
      Real.volume_real_Ico_of_le nonneg, sub_zero]
    congr 1
    refine (measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ico)
      (fun _ _ => measure_Ico_lt_top.ne)).trans ?_
    exact Finset.sum_congr rfl fun u _ =>
      (Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hp u))).trans (add_sub_cancel_left _ _)
  simp_rw [idle]
  unfold tasks
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise]
  simp

end Cslib.Algorithms.Lean.Parallel
