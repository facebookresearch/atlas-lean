/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Preemptive weighted completion time on a fixed number of processors belongs to NP

* `PreemptiveWeightedCompletionTime.preemptiveWeightedCompletionTimeFeasible_iff`: on identical
  processors, a bound on the weighted sum of completion times can be met with preemption exactly
  when it can be met without.
* `preemptiveParallelFixedMachinesWeightedCompletionTime_mem_NP`: so `Pm|pmtn|Σw_iC_i` is the same
  decision problem as `Pm||Σw_iC_i`, whose membership in NP is proved in
  `CSLibExt.Complexity.NPComplete.ParallelFixedMachinesWeightedCompletionTime`.

The equivalence is proved by induction on the number of time slots.

Source: proved here. The equivalence is credited to R. McNaughton, *Scheduling with Deadlines and
Loss Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read;
unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime

open Finset SchedulingToMinimizeWeightedCompletionTime

/-! ### Schedules without interruptions -/

section Machines

variable {ι : Type*} {m : ℕ} {p w μ σ : ι → ℕ}

/-- Every job `t` of positive length `p t` runs from its start `σ t` without interruption on a
machine `μ t < m`, and each machine runs one job at a time. Jobs of length `0` start at `0`. -/
private structure MachineSchedule (m : ℕ) (p μ σ : ι → ℕ) : Prop where
  lt : ∀ t, 0 < p t → μ t < m
  le : ∀ s t, s ≠ t → 0 < p s → 0 < p t → μ s = μ t → σ s ≤ σ t → σ s + p s ≤ σ t
  zero : ∀ t, p t = 0 → σ t = 0

/-- At most `m` jobs can be put on different machines so that those of positive length that start at
`0` stay on their machines. -/
private theorem MachineSchedule.exists_machines (h : MachineSchedule m p μ σ) {S : Finset ι}
    (hS : #S ≤ m) :
    ∃ φ : ι → ℕ, (∀ k ∈ S, φ k < m) ∧ Set.InjOn φ S ∧
      ∀ k ∈ S, 0 < p k → σ k = 0 → φ k = μ k := by
  classical
  have hi : Set.InjOn μ {k | 0 < p k ∧ σ k = 0} := fun s hs t ht hm => by
    by_contra hst
    have := h.le s t hst hs.1 ht.1 hm (by rw [hs.2, ht.2])
    have := hs.1
    have := ht.2
    omega
  obtain ⟨M, hμM, hM, hc⟩ := exists_subsuperset_card_eq (n := #S)
    (show {k ∈ S | 0 < p k ∧ σ k = 0}.image μ ⊆ range m by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
      exact mem_range.mpr (h.lt k (mem_filter.mp hk).2.1))
    (card_image_le.trans (card_filter_le _ _)) (by simpa using hS)
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (α := S) (t := M)
    (s := {k | 0 < p k ∧ σ k = 0}) (f := fun k => μ k) (by simp [hc])
    (fun k hk => hμM (mem_image_of_mem μ (mem_filter.mpr ⟨k.2, hk⟩)))
    (fun s hs t ht hst => Subtype.ext (hi hs ht hst))
  refine ⟨fun k => if hk : k ∈ S then g ⟨k, hk⟩ else 0, fun k hk => ?_, fun s hs t ht hst => ?_,
    fun k hk hp hσ => ?_⟩
  · simpa [hk] using hM (g ⟨k, hk⟩).2
  · have hs' : s ∈ S := hs
    have ht' : t ∈ S := ht
    simpa [hs', ht', Subtype.val_inj] using hst
  · simpa [hk] using hg ⟨k, hk⟩ ⟨hp, hσ⟩

variable [Fintype ι]

/-- The weighted sum of the completion times `σ t + p t`. -/
private def cost (p w σ : ι → ℕ) : ℕ := ∑ t, (σ t + p t) * w t

/-- A schedule on `m` machines of least cost for the lengths `p` and the weights `w`. -/
private structure Optimal (m : ℕ) (p w μ σ : ι → ℕ) : Prop extends MachineSchedule m p μ σ where
  cost_le : ∀ μ' σ', MachineSchedule m p μ' σ' → cost p w σ ≤ cost p w σ'

/-- In an optimal schedule, if the job `k` of positive length starts after `0`, then the jobs of
positive length on its machine that start no earlier than `k` weigh together at most as much as
those on any machine `f < m`. -/
private theorem Optimal.tail_le (h : Optimal m p w μ σ) {k : ι} (hk : 0 < p k) (hσ : 0 < σ k)
    {f : ℕ} (hf : f < m) :
    ∑ t with 0 < p t ∧ μ t = μ k ∧ σ k ≤ σ t, w t ≤ ∑ t with 0 < p t ∧ μ t = f, w t := by
  obtain rfl | hne := eq_or_ne f (μ k)
  · exact sum_le_sum_of_subset fun t => by simp +contextual
  -- Exchange the two sets of jobs: `f` runs the first one from `0`, the machine of `k` the second
  -- one from `σ k`.
  let μ' (t : ι) := if 0 < p t ∧ μ t = μ k ∧ σ k ≤ σ t then f else
    if 0 < p t ∧ μ t = f then μ k else μ t
  let σ' (t : ι) := if 0 < p t ∧ μ t = μ k ∧ σ k ≤ σ t then σ t - σ k else
    if 0 < p t ∧ μ t = f then σ t + σ k else σ t
  have hs : MachineSchedule m p μ' σ' := by
    refine ⟨fun t ht => ?_, fun s t hst hs ht hm hle => ?_, fun t ht => ?_⟩
    · have := h.lt t ht
      have := h.lt k hk
      dsimp only [μ']
      split_ifs <;> assumption
    · have h₁ := h.le s t hst hs ht
      have h₂ : μ s = μ k → σ s < σ k → σ s + p s ≤ σ k := fun hμ hlt =>
        h.le s k (by rintro rfl; exact hlt.false) hs hk hμ hlt.le
      dsimp only [μ', σ'] at hm hle ⊢
      split_ifs at hm hle ⊢ <;> omega
    · simp [σ', ht, h.zero t ht]
  have he : cost p w σ' + σ k * ∑ t with 0 < p t ∧ μ t = μ k ∧ σ k ≤ σ t, w t =
      cost p w σ + σ k * ∑ t with 0 < p t ∧ μ t = f, w t := by
    simp only [cost, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    dsimp only [σ']
    split_ifs with hA hB hB
    · omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA.2.2
      rw [hd, Nat.add_sub_cancel_left]
      ring
    · ring
    · ring
  have := h.cost_le μ' σ' hs
  exact Nat.le_of_mul_le_mul_left (by omega) hσ

/-- The jobs `k` of `S` that delay the end of the job `t` when each job of `S` gets one more unit of
length: those of positive length on the machine of `t` that start no later than `t`, and those of
length `0`, put first on the machine `φ k`, if this is the machine of `t`. -/
private def delays (p μ σ φ : ι → ℕ) (S : Finset ι) (t : ι) : Finset ι :=
  {k ∈ S | 0 < p k ∧ μ k = μ t ∧ σ k ≤ σ t ∨ p k = 0 ∧ φ k = μ t}

/-- In an optimal schedule, let `φ` put the jobs of `S` on different machines and leave those of
positive length that start at `0` on theirs. Then the weights of the jobs of positive length, each
times the number of jobs that delay it, sum to at most their total weight. -/
private theorem Optimal.sum_delays_le (h : Optimal m p w μ σ) {S : Finset ι} {φ : ι → ℕ}
    (hφm : ∀ k ∈ S, φ k < m) (hφi : Set.InjOn φ S)
    (hφ : ∀ k ∈ S, 0 < p k → σ k = 0 → φ k = μ k) :
    ∑ t with 0 < p t, #(delays p μ σ φ S t) * w t ≤ ∑ t with 0 < p t, w t := by
  have hcomm (X : ι → ι → Prop) [∀ k t, Decidable (X k t)] :
      ∑ t with 0 < p t, #{k ∈ S | X k t} * w t = ∑ k ∈ S, ∑ t with 0 < p t ∧ X k t, w t := by
    simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul, ← filter_filter]
    rw [sum_comm]
    simp only [sum_filter]
  calc
    _ = ∑ k ∈ S, ∑ t with 0 < p t ∧
        (0 < p k ∧ μ k = μ t ∧ σ k ≤ σ t ∨ p k = 0 ∧ φ k = μ t), w t := hcomm _
    _ ≤ ∑ k ∈ S, ∑ t with 0 < p t ∧ φ k = μ t, w t := sum_le_sum fun k hk => by
      by_cases hpk : 0 < p k ∧ 0 < σ k
      · convert h.tail_le hpk.1 hpk.2 (hφm k hk) using 3 with t _ t _
        · omega
        · exact and_congr_right' eq_comm
      · refine sum_le_sum_of_subset fun t ht => ?_
        have := hφ k hk
        simp only [mem_filter, mem_univ, true_and] at ht ⊢
        omega
    _ = ∑ t with 0 < p t, #{k ∈ S | φ k = μ t} * w t := (hcomm _).symm
    _ ≤ ∑ t with 0 < p t, w t := sum_le_sum fun t _ => by
      have : #{k ∈ S | φ k = μ t} ≤ 1 := card_le_one.mpr fun a ha b hb => by
        simp only [mem_filter] at ha hb
        exact hφi ha.1 hb.1 (ha.2.trans hb.2.symm)
      simpa using Nat.mul_le_mul_right (w t) this

variable [DecidableEq ι]

/-- If at most `m` jobs, those in `S`, get one more unit of length, then the least cost on `m`
machines grows by at most the total weight of the jobs whose new length `q` is positive. -/
private theorem Optimal.exists_add_unit (h : Optimal m p w μ σ) {S : Finset ι} (hS : #S ≤ m)
    {q : ι → ℕ} (hq : ∀ t, q t = p t + if t ∈ S then 1 else 0) :
    ∃ μ' σ', MachineSchedule m q μ' σ' ∧ cost q w σ' ≤ cost p w σ + ∑ t with 0 < q t, w t := by
  obtain ⟨φ, hφm, hφi, hφ⟩ := h.exists_machines hS
  let D := delays p μ σ φ S
  let μ' (t : ι) := if p t = 0 then φ t else μ t
  let σ' (t : ι) := if p t = 0 then 0 else σ t + #((D t).erase t)
  have hD {t : ι} (ht : p t ≠ 0) : #((D t).erase t) + (if t ∈ S then 1 else 0) = #(D t) := by
    split_ifs with htS
    · exact card_erase_add_one (mem_filter.mpr ⟨htS, .inl ⟨by omega, rfl, le_rfl⟩⟩)
    · rw [erase_eq_of_notMem (s := D t) fun h => htS (mem_filter.mp h).1, add_zero]
  have hnew {k : ι} (hk : p k = 0) (hkq : 0 < q k) : k ∈ S := by
    by_contra hkS
    simp [hq, hk, hkS] at hkq
  refine ⟨μ', σ', ⟨fun t ht => ?_, fun s t hst hs ht hm hle => ?_, fun t ht => ?_⟩, ?_⟩
  · dsimp only [μ']
    split_ifs with hp
    · exact hφm t (hnew hp ht)
    · exact h.lt t (Nat.pos_of_ne_zero hp)
  · -- Jobs of length `0` in `p` go before all others on their machine.
    have hpos {k t : ι} (hk : p k = 0) (hkq : 0 < q k) (ht : p t ≠ 0) (hm : φ k = μ t) :
        0 < #((D t).erase t) :=
      card_pos.mpr ⟨k, mem_erase.mpr ⟨by rintro rfl; exact ht hk,
        mem_filter.mpr ⟨hnew hk hkq, .inr ⟨hk, hm⟩⟩⟩⟩
    have hmono {s t : ι} (ht : p t ≠ 0) (hm : μ s = μ t) (hst : σ s < σ t) :
        #(D s) ≤ #((D t).erase t) := card_le_card fun k hk => by
      obtain ⟨hkS, hk⟩ := mem_filter.mp hk
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hkS, by omega⟩⟩
      rintro rfl
      omega
    have hqs := hq s
    dsimp only [μ', σ'] at hm hle ⊢
    split_ifs at hm hle ⊢ with hps hpt hpt
    · exact absurd (hφi (hnew hps hs) (hnew hpt ht) hm) hst
    · have := hpos hps hs hpt hm
      split_ifs at hqs <;> omega
    · have := hpos hpt ht hps hm.symm
      omega
    · have := hD hps
      obtain hσ | hσ := le_total (σ s) (σ t)
      · have := h.le s t hst (by omega) (by omega) hm hσ
        have := hmono hpt hm (by omega)
        omega
      · have := h.le t s hst.symm (by omega) (by omega) hm.symm hσ
        have := hmono hps hm.symm (by omega)
        have := hD hpt
        omega
  · have : p t = 0 := by have := hq t; omega
    simp [σ', this]
  · have he : cost q w σ' = cost p w σ + (∑ t with 0 < p t, #(D t) * w t +
        ∑ t with p t = 0 ∧ t ∈ S, w t) := by
      simp only [cost, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hq]
      by_cases hpt : p t = 0
      · simp [σ', hpt, h.zero t hpt]
      · simp only [σ', hpt, ↓reduceIte, Nat.pos_of_ne_zero hpt, ← hD hpt, false_and]
        ring
    have hw : ∑ t with 0 < q t, w t = ∑ t with 0 < p t, w t + ∑ t with p t = 0 ∧ t ∈ S, w t := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hq]
      by_cases hpt : p t = 0 <;> by_cases htS : t ∈ S <;> simp [hpt, htS, Nat.pos_of_ne_zero]
    rw [he, hw, add_le_add_iff_left, add_le_add_iff_right]
    exact h.sum_delays_le hφm hφi hφ

/-- If the jobs `R u`, at most `m` of them, run in each time slot `u`, and each job `t` runs only
before `C t`, then some schedule on `m` machines runs each job without interruption for as many
slots as `R` runs it before `N`, at a cost of at most the weighted sum of `C`. -/
private theorem exists_machineSchedule (w : ι → ℕ) (N : ℕ) {R : ℕ → Finset ι} {C : ι → ℕ}
    (hR : ∀ u, #(R u) ≤ m) (hC : ∀ u, ∀ t ∈ R u, u < C t) :
    ∃ μ σ, MachineSchedule m (fun t => #{u ∈ range N | t ∈ R u}) μ σ ∧
      cost (fun t => #{u ∈ range N | t ∈ R u}) w σ ≤ ∑ t, C t * w t := by
  classical
  induction N generalizing R C with
  | zero => exact ⟨0, 0, ⟨by simp, by simp, by simp⟩, by simp [cost]⟩
  | succ N ih =>
    obtain ⟨μ₀, σ₀, h₀, hc₀⟩ := ih (R := fun u => R (u + 1)) (C := fun t => C t - 1)
      (fun u => hR _) fun u t ht => by have := hC _ t ht; omega
    set p : ι → ℕ := fun t => #{u ∈ range N | t ∈ R (u + 1)} with hp
    have hex : ∃ c, ∃ μ σ, MachineSchedule m p μ σ ∧ cost p w σ = c := ⟨_, μ₀, σ₀, h₀, rfl⟩
    obtain ⟨μ, σ, h, hc⟩ := Nat.find_spec hex
    have hopt : Optimal m p w μ σ :=
      ⟨h, fun μ' σ' h' => hc.trans_le (Nat.find_min' hex ⟨μ', σ', h', rfl⟩)⟩
    have hq (t) : #{u ∈ range (N + 1) | t ∈ R u} = p t + if t ∈ R 0 then 1 else 0 := by
      simp only [hp, card_filter, sum_range_succ']
    obtain ⟨μ', σ', h', hc'⟩ := hopt.exists_add_unit (hR 0) hq
    refine ⟨μ', σ', h', hc'.trans ((Nat.add_le_add_right ((hopt.cost_le _ _ h₀).trans hc₀) _).trans
      ?_)⟩
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    split_ifs with ht
    · obtain ⟨u, hu⟩ := card_pos.mp ht
      have := hC u t (mem_filter.mp hu).2
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end Machines

/-! ### Preemptive schedules -/

/-- In a list of pieces that run one after the other, every piece ends no later than the last. -/
private theorem end_le_getLast {L : List (ℕ × ℕ)} (hL : L.Pairwise fun p q => p.1 + p.2 ≤ q.1) :
    ∀ p ∈ L, p.1 + p.2 ≤ (L.getLast?.map fun p => p.1 + p.2).getD 0 := by
  obtain rfl | ⟨L, b, rfl⟩ := L.eq_nil_or_concat'
  · simp
  · intro p hp
    rw [List.pairwise_append] at hL
    simp only [List.getLast?_concat, Option.map_some, Option.getD_some]
    obtain hp | hp := List.mem_append.mp hp
    · exact (hL.2.2 p hp b (List.mem_singleton_self b)).trans (Nat.le_add_right _ _)
    · rw [List.mem_singleton.mp hp]

/-- Pieces that run one after the other and end by `N` cover at least as many slots before `N` as
their total length. -/
private theorem sum_length_le {L : List (ℕ × ℕ)} (hL : L.Pairwise fun p q => p.1 + p.2 ≤ q.1)
    {N : ℕ} (hN : ∀ p ∈ L, p.1 + p.2 ≤ N) :
    (L.map Prod.snd).sum ≤ #{u ∈ range N | ∃ p ∈ L, p.1 ≤ u ∧ u < p.1 + p.2} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.pairwise_cons.mp hL
    have hd : Disjoint (Ico a.1 (a.1 + a.2))
        {u ∈ range N | ∃ p ∈ L, p.1 ≤ u ∧ u < p.1 + p.2} := by
      refine disjoint_left.mpr fun u hu hu' => ?_
      obtain ⟨p, hp, hpu, -⟩ := (mem_filter.mp hu').2
      exact ((mem_Ico.mp hu).2.trans_le (ha p hp)).not_ge hpu
    calc
      ((a :: L).map Prod.snd).sum = #(Ico a.1 (a.1 + a.2)) + (L.map Prod.snd).sum := by simp
      _ ≤ _ := Nat.add_le_add_left (ih hL fun p hp => hN p (List.mem_cons_of_mem a hp)) _
      _ = _ := (card_union_of_disjoint hd).symm
      _ ≤ _ := card_le_card fun u hu => by
        have := hN a List.mem_cons_self
        simp only [mem_union, mem_Ico, mem_filter, mem_range, List.exists_mem_cons_iff] at hu ⊢
        rcases hu with hu | hu
        · exact ⟨by omega, .inl hu⟩
        · exact ⟨hu.1, .inr hu.2⟩

/-- **Preemption does not decrease the least weighted sum of completion times on identical
processors.** Let `m` and `K` be natural numbers, and let finitely many tasks `t` have lengths
`l(t)` and weights `w(t)` that are natural numbers, possibly `0`. Some preemptive schedule of the
tasks on `m` processors has `∑ C(t) · w(t) ≤ K`, where `C(t)` is the completion time of `t`, if and
only if some nonpreemptive schedule on `m` processors has `∑ (σ(t) + l(t)) · w(t) ≤ K`, where `σ(t)`
is the start of `t`.

All times are natural numbers, and at most `m` tasks run at any time. A preemptive schedule splits
each task `t` into pieces of positive length, `l(t)` in total, that run one after the other; `t`
completes when its last piece ends, or at `0` if `l(t) = 0`, when it has no pieces.

Source: proved here. The result is credited to R. McNaughton, *Scheduling with Deadlines and Loss
Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
public theorem preemptiveWeightedCompletionTimeFeasible_iff
    (i : SchedulingToMinimizeWeightedCompletionTimeInstance) :
    PreemptiveWeightedCompletionTimeFeasible i ↔
      SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  constructor
  · rintro ⟨pieces, hsub, hrun, hK⟩
    have : IsTrans (ℕ × ℕ) fun p q => p.1 + p.2 ≤ q.1 :=
      ⟨fun _ q _ h₁ h₂ => (h₁.trans (Nat.le_add_right q.1 q.2)).trans h₂⟩
    have hpw (t) : (pieces t).Pairwise fun p q => p.1 + p.2 ≤ q.1 :=
      List.isChain_iff_pairwise.mp (hsub t).2.2
    let N := univ.sup (completionTime i pieces)
    let R (u : ℕ) : Finset (Task i) := {t | ∃ p ∈ pieces t, p.1 ≤ u ∧ u < p.1 + p.2}
    have hR (u) : #(R u) ≤ i.1 := by
      refine le_trans ?_ (hrun u)
      rw [card_filter]
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · exact List.countP_pos_iff.mpr (by simpa using h)
      · exact Nat.zero_le _
    have hC (u t) (ht : t ∈ R u) : u < completionTime i pieces t := by
      obtain ⟨p, hp, hpu⟩ := (mem_filter.mp ht).2
      exact hpu.2.trans_le (end_le_getLast (hpw t) p hp)
    have hl (t) : taskLength i t ≤ #{u ∈ range N | t ∈ R u} := by
      rw [← (hsub t).2.1]
      simp only [R, mem_filter, mem_univ, true_and]
      exact sum_length_le (hpw t) fun p hp =>
        (end_le_getLast (hpw t) p hp).trans (le_sup (f := completionTime i pieces) (mem_univ t))
    obtain ⟨μ, σ, hs, hc⟩ := exists_machineSchedule (weight i) N hR hC
    refine ⟨σ, fun u => ?_, le_trans (sum_le_sum fun t _ => ?_) (hc.trans hK)⟩
    · refine (card_le_card_of_injOn μ (t := range i.1) (fun t ht => ?_) fun s hs' t ht' hm =>
        ?_).trans (card_range _).le
      · have := (mem_filter.mp ht).2
        have := hl t
        exact mem_coe.mpr (mem_range.mpr (hs.lt t (by omega)))
      · by_contra hst
        have := (mem_filter.mp hs').2
        have := (mem_filter.mp ht').2
        have := hl s
        have := hl t
        have := hs.le s t hst (by omega) (by omega) hm
        have := hs.le t s (Ne.symm hst) (by omega) (by omega) hm.symm
        omega
    · exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl t) _)
  · rintro ⟨σ, hrun, hK⟩
    refine ⟨fun t => if taskLength i t = 0 then [] else [(σ t, taskLength i t)], fun t => ?_,
      fun u => ?_, le_trans (sum_le_sum fun t _ => Nat.mul_le_mul_right _ ?_) hK⟩
    · by_cases h : taskLength i t = 0 <;> simp [h, Nat.pos_of_ne_zero]
    · refine le_trans (le_of_eq ?_) (hrun u)
      rw [running, card_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : taskLength i t = 0 <;> simp [h, List.countP_singleton]
    · by_cases h : taskLength i t = 0 <;> simp [completionTime, h]

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime

open ParallelFixedMachinesWeightedCompletionTime
open PreemptiveWeightedCompletionTime (preemptiveWeightedCompletionTimeFeasible_iff)

/-- **PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP for every fixed
number `m ≥ 2` of processors (`Pm|pmtn|Σw_iC_i`).** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem preemptiveParallelFixedMachinesWeightedCompletionTime_mem_NP (m : ℕ)
    (hm : 2 ≤ m) :
    preemptiveParallelFixedMachinesWeightedCompletionTimeDec m ∈ Cslib.Complexity.NP := by
  have h : preemptiveParallelFixedMachinesWeightedCompletionTimeDec m =
      parallelFixedMachinesWeightedCompletionTimeDec m := by
    funext x
    unfold preemptiveParallelFixedMachinesWeightedCompletionTimeDec
      parallelFixedMachinesWeightedCompletionTimeDec
    split <;> simp [preemptiveWeightedCompletionTimeFeasible_iff, *]
  exact h ▸ parallelFixedMachinesWeightedCompletionTime_mem_NP m hm

end MetaMathlibExt.Complexity.NPComplete.PreemptiveParallelFixedMachinesWeightedCompletionTime
