/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to preemptive weighted completion time

The reduction uses two processors and assigns each job a weight equal to its length.
For this construction, meeting the cost bound forces a partition into two schedules of equal
load. This proves `satDec_polyManyOneRed_preemptiveWeightedCompletionTime`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime

open Finset
open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance Task taskLength weight WellFormed)

private abbrev Piece := ℕ × ℕ

private def duration (ps : List Piece) : ℕ := (ps.map Prod.snd).sum

private def ending (ps : List Piece) : ℕ :=
  (ps.getLast?.map fun p => p.1 + p.2).getD 0

private def moment (ps : List Piece) : ℕ :=
  (ps.map fun p => p.2 * (2 * p.1 + p.2)).sum

private def countAt (ps : List Piece) (u : ℕ) : ℕ :=
  ps.countP fun p => p.1 ≤ u ∧ u < p.1 + p.2

private def intervalCount (s e u : ℕ) : ℕ := if s ≤ u ∧ u < e then 1 else 0

private theorem countAt_cons (p : Piece) (ps : List Piece) (u : ℕ) :
    countAt (p :: ps) u = intervalCount p.1 (p.1 + p.2) u + countAt ps u := by
  by_cases h : p.1 ≤ u ∧ u < p.1 + p.2 <;>
    simp [countAt, intervalCount, h, Nat.add_comm]

-- The odd numbers in a piece's time slots sum to the difference of its squared endpoints.
private theorem sum_interval {H s d : ℕ} (h : s + d ≤ H) (f : ℕ → ℕ) :
    ∑ u ∈ range H, f u * intervalCount s (s + d) u =
      ∑ v ∈ range d, f (s + v) := by
  induction d with
  | zero =>
    simp [intervalCount]
  | succ d ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have hmem : s + d ∈ range H := mem_range.mpr (by omega)
    have he : (∑ v ∈ range H, if v = s + d then f v else 0) = f (s + d) := by
      simp [hmem]
    rw [← he, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases hlast : u = s + d
    · subst u
      simp [intervalCount]
    · by_cases hin : s ≤ u ∧ u < s + d
      · have : s ≤ u ∧ u < s + (d + 1) := by omega
        simp [intervalCount, hlast, hin, this]
      · have : ¬ (s ≤ u ∧ u < s + (d + 1)) := by omega
        simp [intervalCount, hlast, hin, this]

private theorem sum_odd_shift (s d : ℕ) :
    ∑ v ∈ range d, (2 * (s + v) + 1) = d * (2 * s + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; ring

private theorem sum_countAt (ps : List Piece) (H : ℕ)
    (hH : ∀ p ∈ ps, p.1 + p.2 ≤ H) (f : ℕ → ℕ) :
    ∑ u ∈ range H, f u * countAt ps u =
      (ps.map fun p => ∑ v ∈ range p.2, f (p.1 + v)).sum := by
  induction ps with
  | nil => simp [countAt]
  | cons p ps ih =>
    simp only [countAt_cons, mul_add, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_interval (hH p (List.mem_cons_self ..)),
      ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))]

-- Equality in the per-job moment inequality forces consecutive execution.
private theorem piece_bound (p : Piece) (ps : List Piece)
    (hp : ∀ q ∈ p :: ps, 0 < q.2)
    (hc : (p :: ps).IsChain fun a b => a.1 + a.2 ≤ b.1) :
    p.1 + duration (p :: ps) ≤ ending (p :: ps) ∧
    (∀ q ∈ p :: ps, q.1 + q.2 ≤ ending (p :: ps)) ∧
    moment (p :: ps) + duration (p :: ps) ^ 2 ≤ 2 * ending (p :: ps) * duration (p :: ps) ∧
    (moment (p :: ps) + duration (p :: ps) ^ 2 = 2 * ending (p :: ps) * duration (p :: ps) →
      ∀ u, countAt (p :: ps) u =
        intervalCount (ending (p :: ps) - duration (p :: ps)) (ending (p :: ps)) u) := by
  induction ps generalizing p with
  | nil =>
    simp only [duration, ending, moment, List.getLast?_singleton, Option.map_some,
      Option.getD_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, List.mem_singleton, forall_eq, le_refl, true_and, Nat.add_sub_cancel,
      countAt_cons]
    refine ⟨by nlinarith, fun _ u => ?_⟩
    simp [countAt]
  | cons q qs ih =>
    have hchain := List.isChain_cons_cons.mp hc
    obtain ⟨hf, hend, hm, heq⟩ := ih q (fun r hr => hp r (List.mem_cons_of_mem _ hr)) hchain.2
    let D := duration (q :: qs)
    let E := ending (q :: qs)
    let M := moment (q :: qs)
    change q.1 + D ≤ E at hf
    change M + D ^ 2 ≤ 2 * E * D at hm
    have hgap : p.1 + p.2 + D ≤ E := by have := hchain.1; omega
    have hpos : 0 < p.2 := hp p (by simp)
    have hmul := Nat.mul_le_mul_left (2 * p.2) hgap
    have hd : duration (p :: q :: qs) = p.2 + D := rfl
    have hE : ending (p :: q :: qs) = E := by simp [ending, E, List.getLast?_cons_cons]
    have hM : moment (p :: q :: qs) = p.2 * (2 * p.1 + p.2) + M := rfl
    rw [hd, hE, hM]
    refine ⟨by omega, ?_, by nlinarith only [hm, hmul], ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · exact hend r hr
    · intro htight u
      have hMtight : M + D ^ 2 = 2 * E * D := by nlinarith only [htight, hm, hmul]
      have hgapEq : p.1 + p.2 + D = E := by
        by_contra! hne
        have hs : p.1 + p.2 + D < E := lt_of_le_of_ne hgap hne
        have hstrict := Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < 2 * p.2)
        nlinarith only [htight, hm, hstrict]
      rw [countAt_cons, heq hMtight]
      have hleft : E - (p.2 + D) = p.1 := by omega
      have hright : E - D = p.1 + p.2 := by omega
      rw [hleft, hright]
      unfold intervalCount
      split_ifs <;> omega

private theorem sum_piece_moments {α : Type} [Fintype α] (pieces : α → List Piece) (H : ℕ)
    (hH : ∀ t, ∀ p ∈ pieces t, p.1 + p.2 ≤ H) :
    (∑ u ∈ range H, (2 * u + 1) * ∑ t, countAt (pieces t) u) = ∑ t, moment (pieces t) := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_countAt _ _ (hH t)]
  simp only [sum_odd_shift, moment]

private theorem sum_piece_loads {α : Type} [Fintype α] (pieces : α → List Piece) (H : ℕ)
    (hH : ∀ t, ∀ p ∈ pieces t, p.1 + p.2 ≤ H) :
    (∑ u ∈ range H, ∑ t, countAt (pieces t) u) = ∑ t, duration (pieces t) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hh := sum_countAt (pieces t) H (hH t) (fun _ => 1)
  simpa [duration] using hh

private theorem capacity_bound (c : ℕ → ℕ) {H S : ℕ} (hSH : S ≤ H)
    (hc : ∀ u, c u ≤ 2) (hload : ∑ u ∈ range H, c u = 2 * S) :
    2 * S ^ 2 ≤ ∑ u ∈ range H, (2 * u + 1) * c u ∧
    ((∑ u ∈ range H, (2 * u + 1) * c u) = 2 * S ^ 2 →
      ∀ u, S ≤ u → u < H → c u = 0) := by
  let a (u : ℕ) := 2 * S * c u + if u < S then 2 * (2 * u + 1) else 0
  let b (u : ℕ) := (2 * u + 1) * c u + if u < S then 4 * S else 0
  have hab (u : ℕ) : a u ≤ b u := by
    unfold a b
    split_ifs with h
    · have hc' : 2 - c u + c u = 2 := Nat.sub_add_cancel (hc u)
      have hh := Nat.mul_le_mul_right (2 - c u) (by omega : 2 * u + 1 ≤ 2 * S)
      nlinarith only [hc', hh, congrArg (fun x => (2 * u + 1) * x) hc',
        congrArg (fun x => 2 * S * x) hc']
    · simpa using Nat.mul_le_mul_right (c u) (by omega : 2 * S ≤ 2 * u + 1)
  have hs (f : ℕ → ℕ) : (∑ u ∈ range H, if u < S then f u else 0) = ∑ u ∈ range S, f u := by
    rw [← sum_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_range]
    omega
  have ha : ∑ u ∈ range H, a u = 2 * S * (2 * S) + 2 * S ^ 2 := by
    unfold a
    rw [sum_add_distrib, ← mul_sum, hload, hs, ← mul_sum]
    simpa [pow_two] using sum_odd_shift 0 S
  have hb : ∑ u ∈ range H, b u = (∑ u ∈ range H, (2 * u + 1) * c u) + S * (4 * S) := by
    unfold b
    rw [sum_add_distrib, hs]
    simp
  have hbnd : (∑ u ∈ range H, a u) ≤ ∑ u ∈ range H, b u := sum_le_sum fun u _ => hab u
  refine ⟨by rw [ha, hb] at hbnd; nlinarith only [hbnd], ?_⟩
  intro ht u hSu hu
  have habEq : (∑ u ∈ range H, a u) = ∑ u ∈ range H, b u := by
    rw [ha, hb, ht]
    ring
  have he := (sum_eq_sum_iff_of_le (fun u _ => hab u)).mp habEq u (mem_range.mpr hu)
  simp only [a, b, not_lt.mpr hSu, ↓reduceIte, Nat.add_zero] at he
  by_contra! h
  have hgt := Nat.mul_lt_mul_of_pos_right (by omega : 2 * S < 2 * u + 1)
    (Nat.pos_of_ne_zero h)
  omega

private theorem serial {α : Type} (l : α → ℕ) (A : Finset α) :
    ∃ start : α → ℕ,
      (∀ t ∈ A, start t + l t ≤ ∑ j ∈ A, l j) ∧
      (∀ u, ∑ t ∈ A, intervalCount (start t) (start t + l t) u ≤ 1) ∧
      2 * (∑ t ∈ A, (start t + l t) * l t) =
        (∑ t ∈ A, l t) ^ 2 + ∑ t ∈ A, l t ^ 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨s, hs, hr, hcost⟩ := ih
    let s' (t : α) := if t = a then 0 else l a + s t
    have hnew : s' a = 0 := ite_eq_left rfl
    have hold (t) (ht : t ∈ A) : s' t = l a + s t := ite_eq_right (ne_of_mem_of_not_mem ht ha)
    simp only [sum_insert ha]
    refine ⟨s', ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · simp [hnew]
      · rw [hold t ht, add_assoc]
        exact Nat.add_le_add_left (hs t ht) _
    · intro u
      have hrest : (∑ t ∈ A, intervalCount (s' t) (s' t + l t) u) =
          if l a ≤ u then ∑ t ∈ A, intervalCount (s t) (s t + l t) (u - l a) else 0 := by
        by_cases hu : l a ≤ u
        · rw [ite_eq_left hu]
          apply sum_congr rfl
          intro t ht
          rw [hold t ht]
          have hiff : (l a + s t ≤ u ∧ u < l a + s t + l t) ↔
              (s t ≤ u - l a ∧ u - l a < s t + l t) := by omega
          simp only [intervalCount, hiff]
        · rw [ite_eq_right hu]
          apply sum_eq_zero
          intro t ht
          rw [hold t ht]
          exact ite_eq_right (by omega)
      rw [hnew, hrest]
      by_cases hu : l a ≤ u
      · simpa [intervalCount, hu, not_lt.mpr hu] using hr (u - l a)
      · simp [intervalCount, hu, Nat.lt_of_not_ge hu]
    · rw [hnew]
      have hsum : ∑ t ∈ A, (s' t + l t) * l t =
          l a * (∑ t ∈ A, l t) + ∑ t ∈ A, (s t + l t) * l t := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro t ht
        rw [hold t ht]
        ring
      rw [hsum]
      nlinarith only [hcost]

private theorem split_intervals {n : ℕ} (l s : Fin n → ℕ) (hp : ∀ t, 0 < l t)
    (T : Finset (Fin n))
    (hcap : ∀ u, (T.filter fun t => s t ≤ u ∧ u < s t + l t).card ≤ 2) :
    ∃ A B, Disjoint A B ∧ A ∪ B = T ∧
      (∀ u, (∀ t ∈ A, s t + l t ≤ u) → ∑ t ∈ A, l t ≤ u) ∧
      (∀ u, (∀ t ∈ B, s t + l t ≤ u) → ∑ t ∈ B, l t ≤ u) := by
  induction T using Finset.induction_on_max_value s with
  | empty => exact ⟨∅, ∅, by simp⟩
  | insert t T ht hstart ih =>
    obtain ⟨A, B, hAB, rfl, ha, hb⟩ := ih fun u =>
      (card_le_card (filter_subset_filter _ (subset_insert t T))).trans (hcap u)
    have hta : t ∉ A := fun h => ht (mem_union_left _ h)
    have htb : t ∉ B := fun h => ht (mem_union_right _ h)
    have insertLoad (U : Finset (Fin n)) (hn : t ∉ U)
        (hU : ∀ u, (∀ j ∈ U, s j + l j ≤ u) → ∑ j ∈ U, l j ≤ u)
        (hend : ∀ j ∈ U, s j + l j ≤ s t) :
        ∀ u, (∀ j ∈ insert t U, s j + l j ≤ u) → ∑ j ∈ insert t U, l j ≤ u := by
      intro u hu
      rw [sum_insert hn]
      have h := hU _ hend
      have hh := hu t (mem_insert_self ..)
      omega
    by_cases hA : ∀ a ∈ A, s a + l a ≤ s t
    · refine ⟨insert t A, B, disjoint_insert_left.mpr ⟨htb, hAB⟩, insert_union ..,
        insertLoad A hta ha hA, hb⟩
    · refine ⟨A, insert t B, disjoint_insert_right.mpr ⟨hta, hAB⟩, union_insert ..,
        ha, insertLoad B htb hb ?_⟩
      push Not at hA
      obtain ⟨a, ha', hta'⟩ := hA
      intro b hb'
      by_contra! htb'
      have hab : a ≠ b := fun h => (disjoint_left.mp hAB ha') (h ▸ hb')
      have hthree : {t, a, b} ⊆
          (insert t (A ∪ B)).filter (fun j => s j ≤ s t ∧ s t < s j + l j) := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with hj | hj | hj <;> subst j
        · exact mem_filter.mpr ⟨mem_insert_self .., le_rfl, by have := hp t; omega⟩
        · have h := mem_union_left B ha'
          exact mem_filter.mpr ⟨mem_insert_of_mem h, hstart _ h, hta'⟩
        · have h := mem_union_right A hb'
          exact mem_filter.mpr ⟨mem_insert_of_mem h, hstart _ h, htb'⟩
      have hbad := (card_le_card hthree).trans (hcap (s t))
      have hta'' : t ≠ a := (ne_of_mem_of_not_mem ha' hta).symm
      have htb'' : t ≠ b := (ne_of_mem_of_not_mem hb' htb).symm
      simp [card_insert_of_notMem, hta'', htb'', hab] at hbad

private theorem feasible_of_split {i : SchedulingToMinimizeWeightedCompletionTimeInstance}
    {S : ℕ} (hm : i.1 = 2) (hp : ∀ t, 0 < taskLength i t)
    (hw : ∀ t, weight i t = taskLength i t)
    (hbound : 2 * S ^ 2 + ∑ t, taskLength i t ^ 2 ≤ 2 * i.2.2)
    (A : Finset (Task i)) (ha : ∑ t ∈ A, taskLength i t = S)
    (hb : ∑ t ∈ Aᶜ, taskLength i t = S) : PreemptiveWeightedCompletionTimeFeasible i := by
  let l := taskLength i
  obtain ⟨a, -, hra, hca⟩ := serial l A
  obtain ⟨b, -, hrb, hcb⟩ := serial l Aᶜ
  let s (t : Task i) := if t ∈ A then a t else b t
  refine ⟨fun t => [(s t, l t)], fun t => ?_, fun u => ?_, ?_⟩
  · exact ⟨by simpa using hp t, rfl, List.IsChain.singleton _⟩
  · change (∑ t, countAt [(s t, l t)] u) ≤ i.1
    rw [hm, ← sum_add_sum_compl A]
    have h₁ : (∑ t ∈ A, countAt [(s t, l t)] u) =
        ∑ t ∈ A, intervalCount (a t) (a t + l t) u := by
      apply sum_congr rfl
      intro t ht
      simp [countAt, intervalCount, s, ht]
    have h₂ : (∑ t ∈ Aᶜ, countAt [(s t, l t)] u) =
        ∑ t ∈ Aᶜ, intervalCount (b t) (b t + l t) u := by
      apply sum_congr rfl
      intro t ht
      simp [countAt, intervalCount, s, mem_compl.mp ht]
    rw [h₁, h₂]
    exact Nat.add_le_add (hra u) (hrb u)
  · simp only [completionTime, List.getLast?_singleton, Option.map_some, Option.getD_some, hw]
    change (∑ t, (s t + l t) * l t) ≤ i.2.2
    rw [← sum_add_sum_compl A]
    change 2 * S ^ 2 + ∑ t, l t ^ 2 ≤ 2 * i.2.2 at hbound
    rw [← sum_add_sum_compl A] at hbound
    have cost (U : Finset (Task i)) (f : Task i → ℕ) (hf : ∀ t ∈ U, s t = f t) :
        (∑ t ∈ U, (s t + l t) * l t) = ∑ t ∈ U, (f t + l t) * l t :=
      sum_congr rfl fun t ht => by rw [hf t ht]
    rw [cost A a (fun t ht => ite_eq_left ht),
      cost Aᶜ b (fun t ht => ite_eq_right (mem_compl.mp ht))]
    change (∑ t ∈ A, l t) = S at ha
    change (∑ t ∈ Aᶜ, l t) = S at hb
    rw [ha] at hca
    rw [hb] at hcb
    omega

private theorem split_of_feasible {i : SchedulingToMinimizeWeightedCompletionTimeInstance}
    {S : ℕ} (hm : i.1 = 2) (hp : ∀ t, 0 < taskLength i t)
    (hw : ∀ t, weight i t = taskLength i t) (ht : ∑ t, taskLength i t = 2 * S)
    (hbound : 2 * i.2.2 ≤ 2 * S ^ 2 + ∑ t, taskLength i t ^ 2)
    (h : PreemptiveWeightedCompletionTimeFeasible i) :
    ∃ A : Finset (Task i), ∑ t ∈ A, taskLength i t = S := by
  obtain ⟨ps, hs, hcap, hcost⟩ := h
  let l := taskLength i
  let C (t : Task i) := ending (ps t)
  let M (t : Task i) := moment (ps t)
  let c (u : ℕ) := ∑ t, countAt (ps t) u
  have hD (t) : duration (ps t) = l t := (hs t).2.1
  have bounds (t) :
      (∀ p ∈ ps t, p.1 + p.2 ≤ C t) ∧ l t ≤ C t ∧
      M t + l t ^ 2 ≤ 2 * (C t * l t) ∧
      (M t + l t ^ 2 = 2 * (C t * l t) →
        ∀ u, countAt (ps t) u = intervalCount (C t - l t) (C t) u) := by
    have ht₁ := hs t
    have hd := hD t
    cases he : ps t with
    | nil =>
      rw [he] at hd
      have : l t = 0 := hd.symm
      have := hp t
      change 0 < l t at this
      omega
    | cons p qs =>
      rw [he] at ht₁ hd
      obtain ⟨he₁, he₂, hle, heq⟩ := piece_bound p qs ht₁.1 ht₁.2.2
      rw [hd] at he₁ hle heq
      have hc : C t = ending (p :: qs) := congrArg ending he
      have hM : M t = moment (p :: qs) := congrArg moment he
      rw [hc, hM]
      exact ⟨he₂, (Nat.le_add_left ..).trans he₁, by simpa [Nat.mul_assoc] using hle,
        by simpa [Nat.mul_assoc] using heq⟩
  let H := S + ∑ t, C t
  have hH (t : Task i) : C t ≤ H :=
    (single_le_sum (fun j _ => Nat.zero_le (C j)) (mem_univ t)).trans (Nat.le_add_left ..)
  have hend (t) (p) (hmem : p ∈ ps t) : p.1 + p.2 ≤ H :=
    ((bounds t).1 p hmem).trans (hH t)
  have hload : ∑ u ∈ range H, c u = 2 * S := by
    rw [sum_piece_loads ps H hend]
    simpa only [hD] using ht
  have hcap' (u : ℕ) : c u ≤ 2 := by
    rw [← hm]
    exact hcap u
  obtain ⟨hlo, hzero⟩ := capacity_bound c (Nat.le_add_right ..) hcap' hload
  have hmom : (∑ u ∈ range H, (2 * u + 1) * c u) = ∑ t, M t := sum_piece_moments ps H hend
  rw [hmom] at hlo hzero
  have hcost' : (∑ t, C t * l t) ≤ i.2.2 := by
    change (∑ t, C t * weight i t) ≤ i.2.2 at hcost
    simpa only [hw, l] using hcost
  change 2 * i.2.2 ≤ 2 * S ^ 2 + ∑ t, l t ^ 2 at hbound
  have hsum := sum_le_sum (s := univ) (fun t _ => (bounds t).2.2.1)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have he : (∑ t, M t) = 2 * S ^ 2 := by omega
  have hEq : (∑ t, (M t + l t ^ 2)) = ∑ t, 2 * (C t * l t) := by
    rw [sum_add_distrib, ← mul_sum, he]
    omega
  have hline (t : Task i) (u : ℕ) :
      countAt (ps t) u = intervalCount (C t - l t) (C t) u :=
    (bounds t).2.2.2 ((sum_eq_sum_iff_of_le (fun j _ => (bounds j).2.2.1)).mp hEq t
      (mem_univ t)) u
  have hdeadline (t : Task i) : C t ≤ S := by
    by_contra! hh
    have hpos : 0 < l t := hp t
    have hl := (bounds t).2.1
    have hn := hzero he (C t - 1) (by omega) (by have := hH t; omega)
    have hlt : countAt (ps t) (C t - 1) ≤ c (C t - 1) :=
      single_le_sum (fun j _ => Nat.zero_le (countAt (ps j) (C t - 1))) (mem_univ t)
    rw [hline, intervalCount, ite_eq_left (by omega), hn] at hlt
    omega
  let start (t : Task i) := C t - l t
  have hfinish (t) : start t + l t = C t := Nat.sub_add_cancel (bounds t).2.1
  have hcard (u : ℕ) : (univ.filter fun t => start t ≤ u ∧ u < start t + l t).card ≤ 2 := by
    rw [card_eq_sum_ones, sum_filter]
    simp only [hfinish]
    simpa only [c, hline, intervalCount, start] using hcap' u
  obtain ⟨A, B, hAB, hu, ha, hb⟩ := split_intervals l start hp univ hcard
  have ha' := ha S (fun t _ => (hfinish t).le.trans (hdeadline t))
  have hb' := hb S (fun t _ => (hfinish t).le.trans (hdeadline t))
  change ∑ t, l t = _ at ht
  rw [← hu, sum_union hAB] at ht
  refine ⟨A, ?_⟩
  change ∑ t ∈ A, l t = S
  omega

open Partition

private def lengths (xs : List ℕ) : List ℕ :=
  (xs.map (· * 2)).filter (fun n => 0 < n)

private def jobs (xs : List ℕ) : List (ℕ × ℕ) :=
  (lengths xs).map fun l => (l, l)

private def budget (xs : List ℕ) : ℕ :=
  if xs.sum = 0 then 1 else xs.sum ^ 2 + 2 * (xs.map fun x => x ^ 2).sum

private def instanceOf (xs : List ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  (2, jobs xs, budget xs)

private theorem lengths_sum (xs : List ℕ) :
    (lengths xs).sum = 2 * xs.sum ∧
      ((lengths xs).map (fun x => x ^ 2)).sum = 4 * (xs.map fun x => x ^ 2).sum := by
  induction xs with
  | nil => simp [lengths]
  | cons a xs ih =>
    change ((a * 2 :: xs.map (· * 2)).filter (fun n => 0 < n)).sum = _ ∧ _
    by_cases h : a = 0
    · subst a
      simpa [lengths] using ih
    · have hp : 0 < a * 2 := by omega
      simp only [lengths, List.map_cons, List.filter_cons, decide_eq_true hp, ↓reduceIte,
        List.sum_cons] at ih ⊢
      constructor
      · rw [ih.1]
        ring
      · rw [ih.2]
        ring

private theorem lengths_partition (xs : List ℕ) :
    PartitionFeasible xs ↔ ∃ ys : List ℕ, ys.Sublist (lengths xs) ∧ ys.sum = xs.sum := by
  rw [feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨ys, hy, hsum⟩
    refine ⟨ys.filter (fun n => 0 < n), hy.filter _, ?_⟩
    have he (l : List ℕ) : (l.filter (fun n => 0 < n)).sum = l.sum := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        cases a <;> simp [ih]
    rw [he, hsum]
  · rintro ⟨ys, hy, hsum⟩
    exact ⟨ys, hy.trans List.filter_sublist, hsum⟩

private theorem instance_properties (xs : List ℕ) :
    WellFormed (instanceOf xs) ∧
    (∀ t, weight (instanceOf xs) t = taskLength (instanceOf xs) t) ∧
    List.ofFn (taskLength (instanceOf xs)) = lengths xs := by
  refine ⟨⟨by change 0 < 2; decide, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    have := (List.mem_filter.mp hn).2
    simpa using this
  · change 0 < budget xs
    unfold budget
    split
    · decide
    · rename_i h
      exact Nat.add_pos_left (pow_pos (Nat.pos_of_ne_zero h) 2) _
  · intro t
    change ((jobs xs)[t.val]).2 = ((jobs xs)[t.val]).1
    simp only [jobs, List.getElem_map]
  · apply List.ext_getElem
    · simp [instanceOf, jobs]
    · intro j hj hk
      simp [taskLength, instanceOf, jobs, List.get_eq_getElem]

private theorem instance_correct (xs : List ℕ) :
    PartitionFeasible xs ↔ PreemptiveWeightedCompletionTimeFeasible (instanceOf xs) := by
  obtain ⟨hwf, hw, he⟩ := instance_properties xs
  let i := instanceOf xs
  let l := taskLength i
  let S := xs.sum
  have ht : ∑ t, l t = 2 * S := by
    rw [← List.sum_ofFn, he]
    exact (lengths_sum xs).1
  have hq : ∑ t, l t ^ 2 = 4 * (xs.map fun x => x ^ 2).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn ((fun x : ℕ => x ^ 2) ∘ l)).sum = _
    rw [← List.map_ofFn, he]
    exact (lengths_sum xs).2
  have he' := List.exists_sublist_map_sum_eq_iff (List.finRange i.2.1.length)
    (List.nodup_finRange _) l S
  rw [← List.ofFn_eq_map, he] at he'
  have hs : PartitionFeasible xs ↔ ∃ A : Finset (Task i), ∑ t ∈ A, l t = S := by
    rw [lengths_partition, he']
    simp
  have hp (t : Task i) : 0 < l t := (hwf.2.1 _ (List.get_mem _ t)).1
  have hb : i.2.2 = if S = 0 then 1 else S ^ 2 + 2 * (xs.map fun x => x ^ 2).sum := rfl
  constructor
  · intro h
    obtain ⟨A, ha⟩ := hs.mp h
    have hC := sum_add_sum_compl A l
    rw [ha, ht] at hC
    have hc : ∑ t ∈ Aᶜ, l t = S := by omega
    refine feasible_of_split rfl hp hw ?_ A ha hc
    change 2 * S ^ 2 + ∑ t, l t ^ 2 ≤ 2 * i.2.2
    rw [hb, hq]
    split
    · rename_i hz
      rw [hz, Nat.mul_zero, sum_eq_zero_iff] at ht
      have hl (t : Task i) : l t = 0 := ht t (mem_univ t)
      have hQ : ∑ t, l t ^ 2 = 0 := by simp [hl]
      rw [hq] at hQ
      rw [hz]
      simp only [zero_pow (by decide : 2 ≠ 0), Nat.mul_zero, zero_add]
      omega
    · omega
  · intro h
    by_cases hz : S = 0
    · exact ⟨[], List.nil_sublist _, by simpa using hz.symm⟩
    · apply hs.mpr
      refine split_of_feasible rfl hp hw ht ?_ h
      change 2 * i.2.2 ≤ 2 * S ^ 2 + ∑ t, l t ^ 2
      rw [hb, ite_eq_right hz, hq]
      omega

open BitstringEncoding ComplexityTheory
open Computability (encodeNat decodeNat decode_encodeNat)
open BinaryNatEncoding (length_encodeNat)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Bits := List Bool

-- The double frame budgets space for the expansion of each input entry.
private def scanState (xs acc : Bits) : Bits := delimit (delimit xs) ++ acc

private def pendingFrames (s : Bits) : Bits := firstFrame (firstFrame s)

private def mapStep (emit : Bits → Bits) (s : Bits) : Bits :=
  let xs := pendingFrames s
  let next := scanState (afterFrame xs) (afterFrame s ++ emit (firstFrame xs))
  if xs.isEmpty then s else if next.length ≤ s.length + 16 then next else s

private theorem poly_frame_map (emit : Bits → Bits) (hpoly : IsPolyTime emit)
    (hsize : ∀ n, (emit (encodeNat n)).length ≤ 8 * (encodeNat n).length + 16) :
    ∃ f : Bits → Bits, IsPolyTime f ∧
      ∀ xs : List ℕ, f (bitEncode xs) = xs.flatMap (fun n => emit (encodeNat n)) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp : IsPolyTime pendingFrames := polyFirstFrame.comp polyFirstFrame
  have hnext : IsPolyTime fun s =>
      scanState (afterFrame (pendingFrames s))
        (afterFrame s ++ emit (firstFrame (pendingFrames s))) :=
    polyPack (((hp.comp polyAfterFrame).comp polyDelimit)) (polyAppend polyAfterFrame
      ((hp.comp polyFirstFrame).comp hpoly))
  have hs : IsPolyTime (mapStep emit) := by
    have hguard := (polyPair (polyAppend hid (polyConst (List.replicate 16 false))) hnext).comp
      polyLengthLe
    convert polyIte (hp.comp polyIsEmpty) hid (polyIte hguard hnext hid) using 2 with s
    simp only [mapStep, Function.comp_apply, List.length_append, List.length_replicate,
      decide_eq_true_eq, id_eq]
  have hi := hs.iterate 48 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [mapStep]
    split_ifs <;> omega)
  have hinit : IsPolyTime (fun s => scanState s []) := polyPack polyDelimit (polyConst [])
  refine ⟨_, (hinit.comp hi).comp polyAfterFrame, fun xs => ?_⟩
  have hf (s : Bits) : firstFrame (delimit s) = s := by
    simpa using firstFrame_delimit s []
  have hpend (s a : Bits) : pendingFrames (scanState s a) = s := by
    simp only [pendingFrames, scanState, firstFrame_delimit, hf]
  have htail (s a : Bits) : afterFrame (scanState s a) = a := afterFrame_delimit _ _
  have run (ys : List ℕ) (acc : Bits) (k : ℕ) (hk : (bitEncode ys).length ≤ k) :
      afterFrame ((mapStep emit)^[k] (scanState (bitEncode ys) acc)) =
        acc ++ ys.flatMap (fun n => emit (encodeNat n)) := by
    induction ys generalizing acc k with
    | nil =>
      have hem : bitEncode ([] : List ℕ) = [] := rfl
      have hfix : mapStep emit (scanState (bitEncode ([] : List ℕ)) acc) =
          scanState (bitEncode ([] : List ℕ)) acc := by
        simp only [mapStep, hpend, hem, List.isEmpty_nil, ↓reduceIte]
      rw [Function.iterate_fixed hfix, htail, List.flatMap_nil, List.append_nil]
    | cons y ys ih =>
      have hin : bitEncode (y :: ys) = delimit (encodeNat y) ++ bitEncode ys :=
        bitEncode_cons y ys
      have hl : (bitEncode (y :: ys)).length = 2 * (encodeNat y).length + 1 +
          (bitEncode ys).length := by rw [hin, List.length_append, length_delimit]
      have hlong : (scanState (bitEncode ys) (acc ++ emit (encodeNat y))).length ≤
          (scanState (bitEncode (y :: ys)) acc).length + 16 := by
        simp only [scanState, length_delimit, List.length_append]
        have := hsize y
        omega
      have hnon : (bitEncode (y :: ys)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hl]
        omega
      have hf' : firstFrame (bitEncode (y :: ys)) = encodeNat y := by
        rw [hin, firstFrame_delimit]
      have ht' : afterFrame (bitEncode (y :: ys)) = bitEncode ys := by
        rw [hin, afterFrame_delimit]
      have he : mapStep emit (scanState (bitEncode (y :: ys)) acc) =
          scanState (bitEncode ys) (acc ++ emit (encodeNat y)) := by
        simp only [mapStep, hpend, htail, hf', ht', hnon, Bool.false_eq_true, ↓reduceIte,
          ite_eq_left hlong]
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, he, ih _ _ (by omega), List.flatMap_cons,
          List.append_assoc]
  exact run xs [] _ (by simp [scanState, length_delimit, length_bitEncode_bits]; omega)

private theorem poly_instance : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ xs : List ℕ, f (bitEncode xs) = bitEncode (instanceOf xs) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  let encodeSquare (p : Bits) := delimit (encodeNat (decodeNat p * decodeNat p))
  let encodeJob (p : Bits) :=
    let v := encodeNat (decodeNat p + decodeNat p)
    if p.isEmpty then [] else delimit (delimit v ++ v)
  obtain ⟨sq, hsq, eqsq⟩ := poly_frame_map encodeSquare
    ((polyEncodeMul hid hid).comp polyDelimit) (by
      intro n
      have h : (n * n).size ≤ n.size + n.size := by
        rw [Nat.size_le, pow_add]
        exact Nat.mul_self_lt_mul_self (Nat.lt_size_self n)
      simp only [encodeSquare, decode_encodeNat, length_delimit, length_encodeNat]
      omega)
  have hd := polyEncodeAdd hid hid
  obtain ⟨mk, hmk, emk⟩ := poly_frame_map encodeJob
    (polyIte polyIsEmpty (polyConst []) ((polyPack hd hd).comp polyDelimit)) (by
      intro n
      have h : (n + n).size ≤ n.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self n
        omega
      simp only [encodeJob, decode_encodeNat]
      split
      · simp
      · simp only [List.length_append, length_delimit, length_encodeNat]
        omega)
  have hsquare (xs : List ℕ) : sq (bitEncode xs) = bitEncode (xs.map fun x => x ^ 2) := by
    rw [eqsq]
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      rw [List.flatMap_cons, List.map_cons, bitEncode_cons, ← ih]
      simp [encodeSquare, pow_two]
  have hempty (n : ℕ) : (encodeNat n).isEmpty = true ↔ n = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, length_encodeNat, Nat.size_eq_zero]
  have hjobs (xs : List ℕ) : mk (bitEncode xs) = bitEncode (jobs xs) := by
    rw [emk]
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      have hj : jobs (n :: xs) =
          if n = 0 then jobs xs else (n * 2, n * 2) :: jobs xs := by
        by_cases hn : n = 0
        · subst n
          rfl
        · have hp : 0 < n * 2 := by omega
          simp only [jobs, lengths, List.map_cons, List.filter_cons, hp, decide_true,
            ↓reduceIte, hn]
      rw [List.flatMap_cons, ih, hj]
      by_cases hn : n = 0
      · rw [ite_eq_left hn]
        subst n
        rfl
      · rw [ite_eq_right hn, bitEncode_cons]
        have hhead : (encodeNat n).isEmpty = false := Bool.eq_false_iff.mpr (mt (hempty n).mp hn)
        simp only [encodeJob, hhead, Bool.false_eq_true, ↓reduceIte, decode_encodeNat, Nat.mul_two]
        rfl
  let total (x : Bits) := firstFrame (reduceToSubsetSum x)
  let rawBudget (x : Bits) :=
    let a := decodeNat (total x)
    let b := decodeNat (total (sq x))
    if (total x).isEmpty then encodeNat 1 else
      encodeNat (decodeNat (encodeNat (a * a)) + decodeNat (encodeNat (b + b)))
  have hsum : IsPolyTime total := MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have hq := hsq.comp hsum
  have hK : IsPolyTime rawBudget := polyIte (hsum.comp polyIsEmpty) (polyConst (encodeNat 1))
    (polyEncodeAdd (polyEncodeMul hsum hsum) (polyEncodeAdd hq hq))
  refine ⟨_, polyPack (polyConst (encodeNat 2)) (polyPack hmk hK), fun xs => ?_⟩
  have htotal (ys : List ℕ) : total (bitEncode ys) = encodeNat ys.sum := by
    simp [total, reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]
  have hbudget : rawBudget (bitEncode xs) = encodeNat (budget xs) := by
    simp only [rawBudget]
    rw [hsquare, htotal, htotal]
    simp only [hempty, budget, decode_encodeNat, pow_two, two_mul]
    split <;> rfl
  change delimit (encodeNat 2) ++
    (delimit (mk (bitEncode xs)) ++ rawBudget (bitEncode xs)) = _
  have hpair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  rw [hjobs, hbudget, instanceOf, hpair, hpair, BinaryNatEncoding.bitEncode_nat,
    BinaryNatEncoding.bitEncode_nat]

/-- **SAT reduces to PREEMPTIVE SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS13]; McNaughton (1959);
Lenstra, Rinnooy Kan and Brucker (1977). -/
public theorem satDec_polyManyOneRed_preemptiveWeightedCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec preemptiveWeightedCompletionTimeDec := by
  obtain ⟨g, hg, he⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, hmap⟩ := poly_instance
  refine ⟨_, (hg.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf, fun x => ?_⟩
  have hcanonical : ∃ xs : List ℕ, reduceFromSubsetSum (g x) = bitEncode xs := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ := hcanonical
  rw [he, reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, hxs, hmap,
    Bool.eq_iff_iff, partitionDec_bitEncode]
  simp [preemptiveWeightedCompletionTimeDec, (instance_properties xs).1, instance_correct]

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTime
