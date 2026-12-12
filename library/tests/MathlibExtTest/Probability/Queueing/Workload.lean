/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.Workload
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.SplitIfs

open Filter MetaMathlibExt.Queueing

namespace MetaMathlibExtTest.Queueing

-- Two arrivals at time 1, one at time 9, and zero-demand arrivals from time 14 onward.
private def sampleArrival : ℕ → ℝ
  | 0 | 1 => 1
  | 2 => 9
  | n + 3 => (n : ℝ) + 14

private def sampleDemand : ℕ → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | _ + 3 => 0

private def samplePostwork : ℕ → ℝ
  | 0 | 2 => 4
  | 1 => 6
  | _ + 3 => 0

private noncomputable def sampleWorkload (t : ℝ) : ℝ :=
  if t < 1 then max 0 (2 - t)
  else if t < 9 then max 0 (6 - (t - 1))
  else max 0 (4 - (t - 9))

private lemma sampleArrival_mono : Monotone sampleArrival := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | _ | _ | n
  · norm_num [sampleArrival]
  · norm_num [sampleArrival]
  · norm_num [sampleArrival]
  · simp only [sampleArrival, Nat.cast_succ]
    linarith

-- Check that the independently specified functions satisfy every local workload law.
example : IsWorkConservingTrace sampleArrival sampleDemand 2 samplePostwork sampleWorkload where
  arrival_mono := sampleArrival_mono
  arrival_zero_nonneg := by norm_num [sampleArrival]
  arrival_tendsto := by
    apply tendsto_atTop_atTop.mpr
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine ⟨n + 3, fun k hk => ?_⟩
    have h : (n : ℝ) + 14 ≤ sampleArrival k := sampleArrival_mono hk
    linarith
  initial_nonneg := by norm_num
  demand_nonneg := by
    intro n
    rcases n with _ | _ | _ | n <;> norm_num [sampleDemand]
  postwork_zero := by norm_num [sampleArrival, sampleDemand, samplePostwork, max_def]
  postwork_succ := by
    intro n
    rcases n with _ | _ | _ | n
    · norm_num [sampleArrival, sampleDemand, samplePostwork, max_def]
    · norm_num [sampleArrival, sampleDemand, samplePostwork, max_def]
    · norm_num [sampleArrival, sampleDemand, samplePostwork, max_def]
    · simp only [sampleArrival, sampleDemand, samplePostwork, Nat.cast_succ, add_zero]
      exact (max_eq_left (by linarith)).symm
  workload_before_first := by
    intro t _ ht
    exact ite_eq_left ht
  workload_on_gap := by
    intro n t hlo hhi
    rcases n with _ | _ | _ | n
    · exact ((not_lt_of_ge hlo) hhi).elim
    · change (1 : ℝ) ≤ t at hlo
      change t < (9 : ℝ) at hhi
      simp only [sampleArrival, samplePostwork, sampleWorkload,
        ite_eq_right (not_lt_of_ge hlo), ite_eq_left hhi]
    · change (9 : ℝ) ≤ t at hlo
      have h₁ : ¬ t < (1 : ℝ) := by linarith
      simp only [sampleArrival, samplePostwork, sampleWorkload,
        ite_eq_right h₁, ite_eq_right (not_lt_of_ge hlo)]
    · simp only [sampleArrival, samplePostwork] at hlo ⊢
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h₁ : ¬ t < (1 : ℝ) := by linarith
      have h₉ : ¬ t < (9 : ℝ) := by linarith
      have hleft : (4 : ℝ) - (t - 9) ≤ 0 := by linarith
      have hright : (0 : ℝ) - (t - ((n : ℝ) + 14)) ≤ 0 := by linarith
      simp only [sampleWorkload, ite_eq_right h₁, ite_eq_right h₉,
        max_eq_left hleft, max_eq_left hright]

example : sampleWorkload 0 = 2 := by
  norm_num [sampleWorkload, max_def]

-- The intermediate postwork at the first tie is not the real-time observation.
example : samplePostwork 0 = 4 ∧ samplePostwork 1 = 6 ∧ sampleWorkload 1 = 6 := by
  norm_num [samplePostwork, sampleWorkload, max_def]

-- The work depletes at 7, stays at zero on [7, 9), and jumps to 4 at 9.
example (t : ℝ) (hlo : 7 ≤ t) (hhi : t < 9) : sampleWorkload t = 0 := by
  have h₁ : ¬ t < (1 : ℝ) := by linarith
  have hzero : (6 : ℝ) - (t - 1) ≤ 0 := by linarith
  simp only [sampleWorkload, ite_eq_right h₁, ite_eq_left hhi, max_eq_left hzero]

example : sampleWorkload 9 = 4 ∧ sampleWorkload 10 = 3 := by
  norm_num [sampleWorkload, max_def]


/-! The two allocations below use opposite nonpreemptive orders after the tied arrivals. -/

private abbrev Customer := ℕ ⊕ ℕ

private lemma single_mono (j k : Customer) {a b : ℝ} (h : a ≤ b) :
    Finsupp.single j a k ≤ Finsupp.single j b k := by
  simp only [Finsupp.single_apply]
  split
  · exact h
  · exact le_rfl

private noncomputable def oneJobGap (j : Customer) : ServiceGap 1 (Finsupp.single j 1) where
  served s := Finsupp.single j s
  idle _ := 0
  duration_nonneg := by norm_num
  served_zero := Finsupp.single_zero _
  idle_zero := rfl
  served_mono k _ _ _ _ hst := single_mono j k hst
  idle_mono _ _ _ _ _ := le_rfl
  served_le _ hs k := single_mono j k hs.2
  capacity _ _ := by simp
  exhausted_of_idle _ _ h := (lt_irrefl 0 h).elim

private noncomputable def tieGap (d : ℝ) (hd : d = 0) (j : Customer) :
    ServiceGap d (Finsupp.single j 1) where
  served _ := 0
  idle _ := 0
  duration_nonneg := hd.ge
  served_zero := rfl
  idle_zero := rfl
  served_mono _ _ _ _ _ _ := le_rfl
  idle_mono _ _ _ _ _ := le_rfl
  served_le _ _ k := by
    simpa only [Finsupp.single_zero, Finsupp.zero_apply] using single_mono j k zero_le_one
  capacity s hs := by
    simpa using le_antisymm (hs.2.trans_eq hd) hs.1 |>.symm
  exhausted_of_idle _ _ h := (lt_irrefl 0 h).elim

private noncomputable def emptyGap (d : ℝ) (hd : 0 ≤ d) : ServiceGap d (0 : Customer →₀ ℝ) where
  served _ := 0
  idle s := s
  duration_nonneg := hd
  served_zero := rfl
  idle_zero := rfl
  served_mono _ _ _ _ _ _ := le_rfl
  idle_mono _ _ _ _ hst := hst
  served_le _ _ _ := le_rfl
  capacity _ _ := by simp
  exhausted_of_idle _ _ _ _ := rfl

private noncomputable def orderedGap (d : ℝ) (hd : 0 ≤ d) (j k : Customer) :
    ServiceGap d (Finsupp.single j 1 + Finsupp.single k 1) where
  served s := Finsupp.single j (min s 1) + Finsupp.single k (min (max 0 (s - 1)) 1)
  idle s := max 0 (s - 2)
  duration_nonneg := hd
  served_zero := by norm_num
  idle_zero := by norm_num
  served_mono i _ _ _ _ hst := by
    simp only [Finsupp.add_apply]
    exact add_le_add (single_mono j i (min_le_min hst le_rfl))
      (single_mono k i (min_le_min (max_le_max le_rfl (sub_le_sub_right hst 1)) le_rfl))
  idle_mono _ _ _ _ hst := max_le_max le_rfl (sub_le_sub_right hst 2)
  served_le _ _ i := by
    simp only [Finsupp.add_apply]
    exact add_le_add (single_mono j i (min_le_right _ _)) (single_mono k i (min_le_right _ _))
  capacity s hs := by
    simp only [map_add, Finsupp.degree_single, min_def, max_def]
    split_ifs <;> linarith [hs.1]
  exhausted_of_idle s _ hi i := by
    have h : (2 : ℝ) < s := by
      by_contra! hs
      rw [max_eq_left (sub_nonpos.mpr hs)] at hi
      exact (lt_irrefl 0 hi)
    have h₁ : (1 : ℝ) ≤ s := by linarith
    have h₂ : (1 : ℝ) ≤ max 0 (s - 1) := (show 1 ≤ s - 1 by linarith).trans (le_max_right _ _)
    change (Finsupp.single j (min s 1) + Finsupp.single k (min (max 0 (s - 1)) 1)) i = _
    rw [min_eq_right h₁, min_eq_right h₂]

private lemma orderedGap_exhaustion (d : ℝ) (hd : 0 ≤ d) (j k : Customer) {s : ℝ}
    (hs : 2 ≤ s) : (orderedGap d hd j k).residual s = 0 := by
  have h₁ : (1 : ℝ) ≤ s := by linarith
  have h₂ : (1 : ℝ) ≤ max 0 (s - 1) := (show 1 ≤ s - 1 by linarith).trans (le_max_right _ _)
  simp [ServiceGap.residual, orderedGap, min_eq_right h₁, min_eq_right h₂]

private def orderArrival : ℕ → ℝ
  | 0 | 1 => 1
  | n + 2 => (n : ℝ) + 6

private def orderDemand : ℕ → ℝ
  | 0 | 1 => 1
  | _ + 2 => 0

private def firstJob (reverse : Bool) : Customer := Sum.inr (if reverse then 1 else 0)

private def secondJob (reverse : Bool) : Customer := Sum.inr (if reverse then 0 else 1)

private noncomputable def orderPost (reverse : Bool) : ℕ → Customer →₀ ℝ
  | 0 => Finsupp.single (Sum.inr 0) 1
  | 1 => Finsupp.single (firstJob reverse) 1 + Finsupp.single (secondJob reverse) 1
  | _ + 2 => 0

private lemma orderArrival_mono : Monotone orderArrival := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | _ | n
  · norm_num [orderArrival]
  · norm_num [orderArrival]
  · simp only [orderArrival, Nat.cast_succ]
    linarith

private lemma orderGap_nonneg (n : ℕ) : 0 ≤ orderArrival (n + 1) - orderArrival n :=
  sub_nonneg.mpr (orderArrival_mono (Nat.le_succ n))

private noncomputable def orderGap (reverse : Bool) :
    (n : ℕ) → ServiceGap (orderArrival (n + 1) - orderArrival n) (orderPost reverse n)
  | 0 => tieGap _ (by norm_num [orderArrival]) (Sum.inr 0)
  | 1 => orderedGap _ (orderGap_nonneg 1) (firstJob reverse) (secondJob reverse)
  | n + 2 => emptyGap _ (orderGap_nonneg (n + 2))

private noncomputable def orderSchedule (reverse : Bool) : WorkConservingSchedule where
  arrival := orderArrival
  demand := orderDemand
  initial := Finsupp.single (Sum.inl 0) 1
  post := orderPost reverse
  initialGap := oneJobGap (Sum.inl 0)
  gap := orderGap reverse
  arrival_mono := orderArrival_mono
  arrival_tendsto := by
    apply tendsto_atTop_atTop.mpr
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine ⟨n + 2, fun k hk ↦ ?_⟩
    have h : (n : ℝ) + 6 ≤ orderArrival k := orderArrival_mono hk
    linarith
  demand_nonneg n := by rcases n with _ | _ | n <;> norm_num [orderDemand]
  initial_fresh _ := by simp
  post_zero := by simp [orderPost, orderArrival, orderDemand, ServiceGap.residual, oneJobGap]
  post_succ n := by
    rcases n with _ | _ | n
    · cases reverse <;>
        simp [orderPost, orderGap, tieGap, orderDemand, ServiceGap.residual, firstJob, secondJob,
          add_comm]
    · have h : (2 : ℝ) ≤ orderArrival 2 - orderArrival 1 := by norm_num [orderArrival]
      change (0 : Customer →₀ ℝ) = (orderedGap _ _ _ _).residual _ + Finsupp.single (Sum.inr 2) 0
      rw [orderedGap_exhaustion _ _ _ _ h, Finsupp.single_zero, add_zero]
    · simp [orderPost, orderGap, emptyGap, orderDemand, ServiceGap.residual]

-- The initial job receives service before either of the tied arrivals.
example : (orderSchedule false).workload (1 / 2) = 1 / 2 := by
  rw [WorkConservingSchedule.workload,
    (orderSchedule false).residual_before_first (by norm_num [orderSchedule, orderArrival])]
  change ((oneJobGap (Sum.inl 0)).residual (1 / 2)).degree = 1 / 2
  norm_num [oneJobGap, ServiceGap.residual, map_sub]

private lemma order_residual_mid (reverse : Bool) :
    (orderSchedule reverse).residual 2 = Finsupp.single (secondJob reverse) 1 := by
  rw [(orderSchedule reverse).residual_on_gap (n := 1)
    (by norm_num [orderSchedule, orderArrival]) (by norm_num [orderSchedule, orderArrival])]
  change (orderedGap _ (orderGap_nonneg 1) (firstJob reverse) (secondJob reverse)).residual
    (2 - 1) = _
  norm_num [orderedGap, ServiceGap.residual]

-- The two orders complete different customers by time 2.
example : (orderSchedule false).residual 2 ≠ (orderSchedule true).residual 2 := by
  intro h
  have h' := congrArg (fun f : Customer →₀ ℝ ↦ f (Sum.inr 0)) h
  rw [order_residual_mid, order_residual_mid] at h'
  norm_num [secondJob, Finsupp.single_apply] at h'

private lemma order_workload_mid (reverse : Bool) : (orderSchedule reverse).workload 2 = 1 := by
  rw [WorkConservingSchedule.workload, order_residual_mid, Finsupp.degree_single]

example : (orderSchedule false).workload 2 = 1 ∧ (orderSchedule true).workload 2 = 1 :=
  ⟨order_workload_mid false, order_workload_mid true⟩

-- Real time sees both tied arrivals, while the intermediate post-arrival state has one job.
example : ((orderSchedule false).post 0).degree = 1 ∧ (orderSchedule false).workload 1 = 2 := by
  constructor
  · exact Finsupp.degree_single (Sum.inr 0 : Customer) 1
  · rw [WorkConservingSchedule.workload, (orderSchedule false).residual_on_gap (n := 1)
      (by norm_num [orderSchedule, orderArrival]) (by norm_num [orderSchedule, orderArrival])]
    change ((orderedGap _ (orderGap_nonneg 1) (firstJob false) (secondJob false)).residual
      (1 - 1)).degree = 2
    norm_num [orderedGap, ServiceGap.residual, map_add]

-- The last job is exhausted at 3, and unused time grows until the next arrival at 6.
private lemma order_workload_exhausted (reverse : Bool) (t : ℝ) (ht : 3 ≤ t) (ht' : t < 6) :
    (orderSchedule reverse).workload t = 0 := by
  have hlo : (orderSchedule reverse).arrival 1 ≤ t := by
    change 1 ≤ t
    linarith
  have hhi : t < (orderSchedule reverse).arrival 2 := by
    simpa [orderSchedule, orderArrival] using ht'
  rw [WorkConservingSchedule.workload, (orderSchedule reverse).residual_on_gap hlo hhi]
  change ((orderedGap _ (orderGap_nonneg 1)
    (firstJob reverse) (secondJob reverse)).residual (t - 1)).degree = 0
  rw [orderedGap_exhaustion _ _ _ _ (s := t - 1) (by linarith), map_zero]

example : (orderSchedule false).workload 3 = 0 := by
  exact order_workload_exhausted false 3 le_rfl (by norm_num)

example : Set.EqOn (orderSchedule false).workload (orderSchedule true).workload (Set.Ici 0) :=
  WorkConservingSchedule.workload_eqOn_of_same_inputs rfl rfl rfl

example :
    {t : ℝ | 0 ≤ t ∧ 0 < (orderSchedule false).workload t} =
      {t : ℝ | 0 ≤ t ∧ 0 < (orderSchedule true).workload t} :=
  WorkConservingSchedule.busySet_eq_of_same_inputs rfl rfl rfl

private noncomputable def sharingGap (d : ℝ) (hd : 0 ≤ d) (j k : Customer)
    (w : ℝ) (hw : 0 ≤ w) : ServiceGap d (Finsupp.single j w + Finsupp.single k w) where
  served s := Finsupp.single j (min (s / 2) w) + Finsupp.single k (min (s / 2) w)
  idle s := max 0 (s - 2 * w)
  duration_nonneg := hd
  served_zero := by simp [min_eq_left hw]
  idle_zero := by simp [max_eq_left (show -(2 * w) ≤ 0 by linarith)]
  served_mono i _ _ _ _ hst := by
    simp only [Finsupp.add_apply]
    have h := min_le_min (div_le_div_of_nonneg_right hst (by norm_num : (0 : ℝ) ≤ 2))
      (le_refl w)
    exact add_le_add (single_mono j i h) (single_mono k i h)
  idle_mono _ _ _ _ hst := max_le_max le_rfl (sub_le_sub_right hst (2 * w))
  served_le _ _ i := by
    simp only [Finsupp.add_apply]
    exact add_le_add (single_mono j i (min_le_right _ _)) (single_mono k i (min_le_right _ _))
  capacity s _ := by
    simp only [map_add, Finsupp.degree_single, min_def, max_def]
    split_ifs <;> linarith
  exhausted_of_idle s _ hi i := by
    have h : w ≤ s / 2 := by
      by_contra! hn
      rw [max_eq_left (by linarith)] at hi
      exact (lt_irrefl 0 hi)
    simp only [min_eq_right h]

-- Split the initial unit into two half-unit jobs, then share between the two tied arrivals.
private noncomputable def sharingSchedule : WorkConservingSchedule :=
  { orderSchedule false with
    initial := Finsupp.single (Sum.inl 0) (1 / 2) + Finsupp.single (Sum.inl 1) (1 / 2)
    initialGap := sharingGap 1 (by norm_num) (Sum.inl 0) (Sum.inl 1) (1 / 2) (by norm_num)
    gap := fun
      | 0 => (orderSchedule false).gap 0
      | 1 => sharingGap _ (orderGap_nonneg 1) (Sum.inr 0) (Sum.inr 1) 1 zero_le_one
      | n + 2 => (orderSchedule false).gap (n + 2)
    initial_fresh := by simp
    post_zero := by simp [orderSchedule, orderPost, orderArrival, orderDemand,
      ServiceGap.residual, sharingGap]
    post_succ := fun n ↦ by
      rcases n with _ | _ | n
      · exact (orderSchedule false).post_succ 0
      · have h : (1 : ℝ) ≤ (orderArrival 2 - orderArrival 1) / 2 := by norm_num [orderArrival]
        change (0 : Customer →₀ ℝ) =
          (sharingGap _ _ _ _ 1 zero_le_one).residual (orderArrival 2 - orderArrival 1) +
            Finsupp.single (Sum.inr 2) 0
        simp [sharingGap, ServiceGap.residual, min_eq_right h]
      · exact (orderSchedule false).post_succ (n + 2) }

private lemma sharing_initial_degree :
    (orderSchedule false).initial.degree = sharingSchedule.initial.degree := by
  norm_num [orderSchedule, sharingSchedule, map_add]

example : (orderSchedule false).initial ≠ sharingSchedule.initial := by
  intro heq
  have hj := congrArg (fun f : Customer →₀ ℝ ↦ f (Sum.inl 1)) heq
  norm_num [orderSchedule, sharingSchedule, Finsupp.add_apply, Finsupp.single_apply] at hj

private lemma sharing_residual_mid : sharingSchedule.residual 2 =
    Finsupp.single (Sum.inr 0) (1 / 2) + Finsupp.single (Sum.inr 1) (1 / 2) := by
  rw [sharingSchedule.residual_on_gap (n := 1)
    (by norm_num [sharingSchedule, orderSchedule, orderArrival])
    (by norm_num [sharingSchedule, orderSchedule, orderArrival])]
  change (sharingGap _ (orderGap_nonneg 1) (Sum.inr 0) (Sum.inr 1) 1 zero_le_one).residual
    (2 - 1) = _
  ext j
  by_cases h₀ : (Sum.inr 0 : Customer) = j <;> by_cases h₁ : (Sum.inr 1 : Customer) = j <;>
    norm_num [ServiceGap.residual, sharingGap, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply, h₀, h₁]

-- At time 2 each sharing job still needs half a unit, unlike under sequential service.
example : (orderSchedule false).residual 2 ≠ sharingSchedule.residual 2 := by
  intro heq
  have hj := congrArg (fun f : Customer →₀ ℝ ↦ f (Sum.inr 0)) heq
  rw [order_residual_mid, sharing_residual_mid] at hj
  norm_num [secondJob, Finsupp.add_apply, Finsupp.single_apply] at hj

example : Set.EqOn (orderSchedule false).workload sharingSchedule.workload (Set.Ici 0) :=
  WorkConservingSchedule.workload_eqOn_of_same_inputs rfl rfl sharing_initial_degree

-- With one unit of starting work, the server cannot have idled by time 1/2.
example (G : ServiceGap 1 (Finsupp.single (Sum.inl 0 : Customer) 1)) : G.idle (1 / 2) = 0 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hc := G.capacity (1 / 2) hs
  have hi := G.idle_mono (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, by norm_num⟩) hs hs.1
  rw [G.idle_zero] at hi
  by_contra! hn
  have heq := Finsupp.ext (G.exhausted_of_idle (1 / 2) hs (lt_of_le_of_ne hi (Ne.symm hn)))
  rw [heq, Finsupp.degree_single] at hc
  linarith

-- No service can be credited to an absent customer at any time in the gap.
example (G : ServiceGap 1 (Finsupp.single (Sum.inl 0 : Customer) 1))
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) : G.served s (Sum.inr 0) = 0 := by
  apply le_antisymm
  · simpa [Finsupp.single_apply] using G.served_le s hs (Sum.inr 0)
  · simpa only [G.served_zero, Finsupp.zero_apply] using
      G.served_mono (Sum.inr 0) ⟨le_rfl, G.duration_nonneg⟩ hs hs.1

open MeasureTheory

-- A concrete same-time mean and a cross-time negative control for a nonstationary workload.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ _ : Ω, (orderSchedule false).workload 2 ∂μ) = 1 ∧
      (∫ _ : Ω, (orderSchedule true).workload 2 ∂μ) = 1 ∧
      (∫ _ : Ω, (orderSchedule true).workload 4 ∂μ) ≠ 1 := by
  have hInt : Integrable (fun _ : Ω ↦ (orderSchedule false).workload 2) μ := by
    rw [order_workload_mid]
    exact integrable_const 1
  have hMean : (∫ _ : Ω, (orderSchedule false).workload 2 ∂μ) = 1 := by
    simp [order_workload_mid, integral_const]
  obtain ⟨_, heq⟩ := WorkConservingSchedule.integral_workload_eq_of_ae_same_inputs
    (S₁ := fun _ ↦ orderSchedule false) (S₂ := fun _ ↦ orderSchedule true)
    (Filter.Eventually.of_forall fun _ ↦ ⟨rfl, rfl, rfl⟩) (by norm_num) hInt
  refine ⟨hMean, heq.symm.trans hMean, ?_⟩
  have hz := order_workload_exhausted true 4 (by norm_num) (by norm_num)
  simp [hz]

private noncomputable def emptySchedule : WorkConservingSchedule where
  arrival := orderArrival
  demand _ := 0
  initial := 0
  post _ := 0
  initialGap := emptyGap 1 zero_le_one
  gap n := emptyGap _ (orderGap_nonneg n)
  arrival_mono := orderArrival_mono
  arrival_tendsto := (orderSchedule false).arrival_tendsto
  demand_nonneg _ := le_rfl
  initial_fresh _ := rfl
  post_zero := by simp [emptyGap, ServiceGap.residual]
  post_succ _ := by simp [emptyGap, ServiceGap.residual]

private lemma empty_workload (t : ℝ) (ht : 0 ≤ t) : emptySchedule.workload t = 0 := by
  have h := emptySchedule.isWorkConservingTrace
  have hzero : IsWorkConservingTrace emptySchedule.arrival emptySchedule.demand
      emptySchedule.initial.degree (fun n ↦ (emptySchedule.post n).degree) (fun _ ↦ 0) :=
    { h with
      workload_before_first := fun u hu _ ↦ by
        simp [emptySchedule, max_eq_left (neg_nonpos.mpr hu)]
      workload_on_gap := fun n u hlo _ ↦ by
        change orderArrival n ≤ u at hlo
        simp [emptySchedule, hlo] }
  exact workload_eq_of_same_arrivals h hzero ht

-- The empty schedule has a stationary workload law, so the means at distinct times agree.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun _ : Ω ↦ emptySchedule.workload 1) μ ∧
      Integrable (fun _ : Ω ↦ emptySchedule.workload 2) μ ∧
      (∫ _ : Ω, emptySchedule.workload 1 ∂μ) = ∫ _ : Ω, emptySchedule.workload 2 ∂μ := by
  exact WorkConservingSchedule.stationaryMean_workload_eq_of_ae_same_inputs
    (S₁ := fun _ ↦ emptySchedule) (S₂ := fun _ ↦ emptySchedule)
    (Filter.Eventually.of_forall fun _ ↦ ⟨rfl, rfl, rfl⟩)
    (fun _ _ ↦ measurable_const.aemeasurable)
    (fun u hu ↦ by rw [empty_workload u hu, empty_workload 0 le_rfl])
    (integrable_const _) (by norm_num) (by norm_num)

end MetaMathlibExtTest.Queueing
