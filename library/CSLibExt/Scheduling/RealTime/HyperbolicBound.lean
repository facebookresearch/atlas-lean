/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp

/-!
# The hyperbolic bound for rate-monotonic scheduling

A single processor runs only a finite, linearly ordered family of independent periodic tasks,
with positive integer costs and periods, arbitrary natural phases and deadlines at the next
release. Each slot runs the pending task of shortest period, breaking ties by least index, or
idles if none is pending.
As in `Tests.rmRule` in `CSLibExtTest.Scheduling.RealTime.PeriodicTasksTests`, the priority
of each request is its task's period.

If the product of one plus each task's utilization is at most two, no request overflows.
A total utilization at most $n(2^{1/n}-1)$ for $n$ tasks implies this product test;
the empty family passes both.

The proof works directly with arbitrary phases. For each period $D$, group the requests of
each task of period at most $D$ into blocks spanning at most $D$. The product bound gives a
window in which even the rounded-up block costs fit. A missed deadline would put more work
in such a window than those blocks can supply.
-/

namespace Cslib.Scheduling.RealTime

open Finset

variable {ι : Type*}

-- If every candidate time is too short, adding costs in order of candidate time
-- grows the initial demand by strictly less than the product of the utilization factors.
private theorem demand_growth (x c : ι → ℕ) (u : ι → ℝ) (a : ℕ) (s : Finset ι)
    (hu : ∀ i, 0 < u i) (hc : ∀ i, (c i : ℝ) = x i * u i)
    (h : ∀ i ∈ s, x i < a + ∑ j ∈ s with x j < x i, c j) (hs : s.Nonempty) :
    (a : ℝ) + ↑(∑ j ∈ s, c j) < a * ∏ j ∈ s, (u j + 1) := by
  classical
  induction s using Finset.induction_on_max_value x with
  | empty => simp at hs
  | insert i s hi hmax ih =>
    have prev : (a : ℝ) + ↑(∑ j ∈ s, c j) ≤ a * ∏ j ∈ s, (u j + 1) := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      refine (ih (fun j hj ↦ ?_) hne).le
      simpa only [filter_insert, ite_eq_right (not_lt.mpr (hmax j hj))] using
        h j (mem_insert_of_mem hj)
    have step : (x i : ℝ) < a + ↑(∑ j ∈ s, c j) := by
      have hx := h i (mem_insert_self i s)
      rw [filter_insert, ite_eq_right (lt_irrefl _)] at hx
      exact_mod_cast hx.trans_le (Nat.add_le_add_left (sum_le_sum_of_subset
        (filter_subset _ s)) a)
    rw [sum_insert hi, Nat.cast_add, hc, prod_insert hi]
    calc
      _ = (x i : ℝ) * u i + (a + ↑(∑ j ∈ s, c j)) := by ac_rfl
      _ < ((a : ℝ) + ↑(∑ j ∈ s, c j)) * (u i + 1) := by
        rw [mul_add, mul_one]
        exact add_lt_add_left (mul_lt_mul_of_pos_right step (hu i)) _
      _ ≤ (a * ∏ j ∈ s, (u j + 1)) * (u i + 1) :=
        mul_le_mul_of_nonneg_right prev (add_nonneg (hu i).le zero_le_one)
      _ = _ := by ac_rfl

variable [fin : Fintype ι]

-- For each period no greater than D, group as many whole periods as fit into D.
-- One block pays for releases strictly before its endpoint; two pay up to D.
private theorem exists_budget (A : TaskSet ι) (D : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (hD : ∀ i ∈ s, (A i).T ≤ D)
    (hprod : ∏ i, ((A i).C / ((A i).T : ℝ) + 1) ≤ 2) :
    ∃ t : ℕ, 0 < t ∧ t ≤ D ∧ ∃ n : ι → ℕ,
      (∀ j ∈ s, t ≤ n j * (A j).T) ∧ (∑ j ∈ s, n j * (A j).C) ≤ t := by
  let q := fun j ↦ D / (A j).T
  let x := fun j ↦ q j * (A j).T
  let c := fun j ↦ q j * (A j).C
  let u := fun j ↦ (A j).C / ((A j).T : ℝ)
  have hu (j : ι) : 0 < u j :=
    div_pos (Nat.cast_pos.mpr (A j).hC) (Nat.cast_pos.mpr (A j).hT)
  have hc (j : ι) : (c j : ℝ) = x j * u j := by
    have ht : (0 : ℝ) < (A j).T := Nat.cast_pos.mpr (A j).hT
    simp only [c, x, u, Nat.cast_mul]
    field_simp
  have hq (j : ι) (hj : j ∈ s) : 0 < q j := Nat.div_pos (hD j hj) (A j).hT
  let a := ∑ j ∈ s, c j
  -- If every endpoint failed, the demand after adding all second blocks would
  -- be strictly less than twice the initial demand, although it is exactly twice.
  have hex : ∃ i ∈ s, a + (∑ j ∈ s with x j < x i, c j) ≤ x i := by
    by_contra! h
    have growth := demand_growth x c u a s hu hc h hs
    have hp : ∏ i ∈ s, (u i + 1) ≤ 2 := by
      refine le_trans (prod_le_prod_of_subset_of_one_le₀ (subset_univ s) ?_ ?_) hprod
      · exact fun i _ ↦ add_nonneg (hu i).le zero_le_one
      · exact fun i _ _ ↦ le_add_of_nonneg_left (hu i).le
    have := growth.trans_le (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg a))
    exact this.ne (mul_two (a : ℝ)).symm
  obtain ⟨i, hi, hfit⟩ := hex
  refine ⟨x i, Nat.mul_pos (hq i hi) (A i).hT, Nat.div_mul_le_self D _,
    fun j ↦ q j + if x j < x i then q j else 0, ?_, ?_⟩
  · intro j hj
    dsimp only
    split
    · have hd := Nat.lt_mul_div_succ D (A j).hT
      rw [mul_comm] at hd
      exact (Nat.div_mul_le_self D (A i).T).trans (hd.le.trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hq j hj) _)))
    · rename_i hji
      simpa only [add_zero] using not_lt.mp hji
  · rw [sum_filter] at hfit
    simpa only [add_mul, ite_mul, zero_mul, sum_add_distrib, a, c] using hfit

-- Releases of the same task since b occupy different period-length bins.
private theorem release_bin_lt (A : TaskSet ι) (j : ι) {b k l : ℕ}
    (hb : b ≤ release A j k) (hkl : k < l) :
    (release A j k - b) / (A j).T < (release A j l - b) / (A j).T := by
  have space : release A j k + (A j).T ≤ release A j l := by
    simpa only [release, Nat.succ_mul, add_assoc] using
      Nat.add_le_add_left (Nat.mul_le_mul_right (A j).T hkl) (A j).phase
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Nat.add_div_right _ (A j).hT]
  exact Nat.div_le_div_right (by omega)

section

variable [dec : DecidableEq ι]

-- A slot spent on a request strictly increases its work by any later point up to its deadline.
private theorem work_lt_later (A : TaskSet ι) (σ : Schedule ι) (j : ι) (k : ℕ)
    {v w : ℕ} (hr : release A j k ≤ v) (hvw : v < w) (hd : w ≤ deadline A j k)
    (hrun : σ v = some j) : receivedWork A σ j k v < receivedWork A σ j k w := by
  unfold receivedWork
  rw [min_eq_left (hvw.le.trans hd), min_eq_left hd]
  apply card_lt_card
  refine ⟨filter_subset_filter _ (Ico_subset_Ico_right hvw.le), fun h ↦ ?_⟩
  have := h (mem_filter.mpr ⟨mem_Ico.mpr ⟨hr, hvw⟩, hrun⟩)
  exact (lt_irrefl v) (mem_Ico.mp (mem_filter.mp this).1).2

-- Charge t executed slots and the next unit of an unfinished request to triples
-- (task, release bin, work already received). The last unit uses no processor slot.
private theorem charge_slots (A : TaskSet ι) (σ : Schedule ι) (s : Finset ι)
    (b t : ℕ) (n : ι → ℕ) (hn : ∀ j ∈ s, t ≤ n j * (A j).T)
    (jobs : ∀ v : Fin (t + 1), ∃ j k, j ∈ s ∧ b ≤ release A j k ∧ release A j k < b + t ∧
      release A j k ≤ b + v.val ∧ b + v.val ≤ deadline A j k ∧
      receivedWork A σ j k (b + v.val) < (A j).C ∧ (v.val < t → σ (b + v.val) = some j)) :
    t + 1 ≤ ∑ j ∈ s, n j * (A j).C := by
  choose j k h using jobs
  let box : Finset ((_ : ι) × ℕ × ℕ) := s.sigma fun i ↦ range (n i) ×ˢ range (A i).C
  let f : Fin (t + 1) → ↥box := fun v ↦
    ⟨⟨j v, (release A (j v) (k v) - b) / (A (j v)).T, receivedWork A σ (j v) (k v) (b + v.val)⟩,
      by
        obtain ⟨hj, _, hr, _, _, hw, _⟩ := h v
        refine mem_sigma.mpr ⟨hj, mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr hw⟩⟩
        exact (Nat.div_lt_iff_lt_mul (A (j v)).hT).mpr (lt_of_lt_of_le (by omega) (hn _ hj))⟩
  have sep (v w : Fin (t + 1)) (hlt : v < w) : f v ≠ f w := by
    intro heq
    have hvw : v.val < w.val := hlt
    have he := congrArg Subtype.val heq
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at he
    obtain ⟨hij, hbin, hw⟩ := he
    obtain ⟨_, hbv, _, hv, _, _, run⟩ := h v
    obtain ⟨_, hbw, _, _, hd, _⟩ := h w
    rw [← hij] at hbw hd hbin hw
    have hkl : k v = k w := by
      rcases lt_trichotomy (k v) (k w) with hl | heq | hg
      · exact ((release_bin_lt A _ hbv hl).ne hbin).elim
      · exact heq
      · exact (ne_of_gt (release_bin_lt A _ hbw hg) hbin).elim
    rw [← hkl] at hd hw
    exact (work_lt_later A σ _ _ hv (by omega) hd (run (by omega))).ne hw
  have inj : Function.Injective f := by
    intro v w h
    exact le_antisymm (not_lt.mp fun hv ↦ sep w v hv h.symm) (not_lt.mp fun hw ↦ sep v w hw h)
  simpa only [Fintype.card_fin, Fintype.card_coe, box, card_sigma, card_product, card_range]
    using Fintype.card_le_of_injective f inj

end

-- A missed deadline forces more work into an interval than the budget allows.
-- Include all tasks tied in period with i so the argument needs no choice of tie order.
private theorem no_overflow_of_budget [ord : LinearOrder ι] (A : TaskSet ι) (i : ι)
    (k t : ℕ) (ht : 0 < t) (htD : t ≤ (A i).T) (n : ι → ℕ) :
    let s := univ.filter fun j ↦ (A j).T ≤ (A i).T
    (∀ j ∈ s, t ≤ n j * (A j).T) → (∑ j ∈ s, n j * (A j).C) ≤ t →
      ¬ RequestOverflow A (produceSchedule A (fun j _ ↦ (A j).T)) i k := by
  classical
  intro s hn hsum hover
  let rule : PriorityRule ι ℕ := fun j _ ↦ (A j).T
  let σ := produceSchedule A rule
  let r := release A i k
  -- At u count work still missing just before deadline drops and new releases.
  let pending := fun u ↦ ∃ j ∈ s, ∃ l, release A j l < u ∧ u ≤ deadline A j l ∧
    receivedWork A σ j l u < (A j).C
  let b := Nat.findGreatest (fun u ↦ ¬ pending u) r
  have hb : b ≤ r := Nat.findGreatest_le r
  have clear : ¬ pending b :=
    Nat.findGreatest_spec (P := fun u ↦ ¬ pending u) (Nat.zero_le r) (by simp [pending])
  have busy (u : ℕ) (hu : b < u) (hu' : u ≤ b + t) : pending u := by
    by_cases hur : u ≤ r
    · exact of_not_not (Nat.findGreatest_is_greatest hu hur)
    have hd : deadline A i k = r + (A i).T := by
      simp [r, deadline, release, Nat.succ_mul, add_assoc]
    have hut : u ≤ deadline A i k := by omega
    exact ⟨i, by simp [s], k, not_le.mp hur, hut,
      (receivedWork_mono A σ i k _ _ hut).trans_lt hover⟩
  have since {j : ι} {l u : ℕ} (hj : j ∈ s) (hu : b ≤ u) (hd : u ≤ deadline A j l)
      (hw : receivedWork A σ j l u < (A j).C) : b ≤ release A j l := by
    by_contra! h
    exact clear ⟨j, hj, l, h, hu.trans hd, (receivedWork_mono A σ j l _ _ hu).trans_lt hw⟩
  suffices t + 1 ≤ ∑ j ∈ s, n j * (A j).C from (Nat.not_succ_le_self t) (this.trans hsum)
  apply charge_slots A σ s b t n hn
  intro v
  by_cases hv : v.val < t
  · let u := b + v.val
    have hu : u < b + t := Nat.add_lt_add_left hv _
    obtain ⟨j, hj, l, hr, hd, hw⟩ := busy (u + 1) (by unfold u; omega) hu
    have live : IsLive A σ j l u := ⟨Nat.le_of_lt_succ hr, hd,
      (receivedWork_mono A σ j l u (u + 1) (Nat.le_succ _)).trans_lt hw⟩
    cases hruns : σ u with
    | none => exact ((produceSchedule_spec A rule u).1 hruns ⟨j, l, live⟩).elim
    | some m =>
      obtain ⟨p, ⟨hm, hmd, hmw⟩, _, hprio⟩ := (produceSchedule_spec A rule u).2 m hruns
      have hT : (A m).T ≤ (A j).T := (hprio j l live).elim le_of_lt fun h ↦ h.1.le
      have hms : m ∈ s := mem_filter.mpr ⟨mem_univ _, hT.trans (mem_filter.mp hj).2⟩
      exact ⟨m, p, hms, since hms (Nat.le_add_right _ _) hmd.le hmw, hm.trans_lt hu,
        hm, hmd.le, hmw, fun _ ↦ rfl⟩
  · have he : v.val = t := by omega
    obtain ⟨j, hj, l, hr, hd, hw⟩ := busy (b + t) (by omega) le_rfl
    rw [he]
    exact ⟨j, l, hj, since hj (Nat.le_add_right _ _) hd hw, hr, hr.le, hd, hw,
      fun h ↦ (lt_irrefl _ h).elim⟩

-- The empty product and the zeroth power are both one, without applying AM–GM
-- with zero total weight.
private theorem utilization_comparison (A : TaskSet ι) :
    let n := Fintype.card ι
    let U := (utilization A : ℝ)
    U ≤ n * ((2 : ℝ) ^ (n : ℝ)⁻¹ - 1) →
      (∏ i, ((A i).C / ((A i).T : ℝ) + 1)) ≤ (1 + U / n) ^ n ∧ (1 + U / n) ^ n ≤ 2 := by
  intro n U hU
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let z := fun i ↦ (A i).C / ((A i).T : ℝ) + 1
  have hz (i : ι) : 0 ≤ z i := by unfold z; positivity
  have hsum : ∑ i, z i = U + n := by
    simp [z, U, utilization, sum_add_distrib, n]
  have ham := Real.geom_mean_le_arith_mean univ (fun _ ↦ (1 : ℝ)) z
    (by simp) (by simpa using hn') (fun i _ ↦ hz i)
  have hmean : (∏ i, z i) ^ (n : ℝ)⁻¹ ≤ 1 + U / n := by
    rw [add_comm, ← div_self hn'.ne', ← add_div]
    simpa only [Real.rpow_one, one_mul, hsum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      using ham
  have hroot : 1 + U / n ≤ (2 : ℝ) ^ (n : ℝ)⁻¹ := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hn', mul_comm]
    exact hU
  have hprod : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have hp := Real.rpow_nonneg hprod (n : ℝ)⁻¹
  constructor
  · simpa only [Real.rpow_inv_natCast_pow hprod hn.ne'] using
      pow_le_pow_left₀ hp hmean n
  · simpa only [Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2) hn.ne'] using
      pow_le_pow_left₀ (hp.trans hmean) hroot n

/-- **The hyperbolic bound for rate-monotonic scheduling.** Let $n$ independent periodic tasks
on one processor have a finite linearly ordered index set, positive integer run-times $C_i$ and
periods $T_i$, and utilizations $U_i = C_i/T_i$. Only these tasks run. Write
$P = \prod_i (U_i+1)$ and $U = \sum_i U_i$.

If $P \le 2$, then for every choice of natural-number phases, each request receives its run-time
by the next release of its task. Starting at its phase, task $i$ releases one request every
$T_i$ slots. Each slot runs the pending task of shortest period, breaking ties by least index,
or idles if none is pending. Unfinished requests are dropped at their deadlines.

If $U \le n(2^{1/n}-1)$, then $P \le (1+U/n)^n \le 2$. With no tasks the schedule is feasible
vacuously, division by zero gives zero, and the product and zeroth power are both one.

Source: ATLAS, *The hyperbolic bound for rate-monotonic scheduling* (both assertions).
The discrete proof is derived here. The page credits E. Bini, G. C. Buttazzo and G. M. Buttazzo,
*Rate monotonic analysis: the hyperbolic bound*, IEEE Transactions on Computers 52(7):933–942,
2003, Section 2, Theorem 1 and its proof (not read; unverified). -/
public theorem rate_monotonic_hyperbolic_bound [ord : LinearOrder ι] (tasks : TaskSet ι) :
    let n := Fintype.card ι
    let U := (utilization tasks : ℝ)
    let P := ∏ i, ((tasks i).C / ((tasks i).T : ℝ) + 1)
    (P ≤ 2 → ∀ φ : ι → ℕ,
      let A : TaskSet ι := fun i ↦ { tasks i with phase := φ i }
      Feasible A (produceSchedule A (fun i _ ↦ (A i).T))) ∧
    (U ≤ n * ((2 : ℝ) ^ (n : ℝ)⁻¹ - 1) → P ≤ (1 + U / n) ^ n ∧ (1 + U / n) ^ n ≤ 2) := by
  intro n U P
  refine ⟨?_, utilization_comparison tasks⟩
  intro hprod φ A i k
  let s := univ.filter fun j ↦ (A j).T ≤ (A i).T
  have hi : i ∈ s := by simp [s]
  obtain ⟨t, ht, htD, jobs, hn, hsum⟩ :=
    exists_budget A (A i).T s ⟨i, hi⟩ (fun _ hj ↦ (mem_filter.mp hj).2) hprod
  exact no_overflow_of_budget A i k t ht htD jobs hn hsum

end Cslib.Scheduling.RealTime
