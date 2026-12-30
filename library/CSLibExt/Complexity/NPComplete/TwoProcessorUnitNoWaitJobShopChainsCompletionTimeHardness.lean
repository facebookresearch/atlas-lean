/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Chain
import Mathlib.Tactic.GCongr

/-!
# SAT reduces to two-processor unit-time no-wait job-shop total completion time with chains
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

open Finset BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open JobShopScheduling (Task taskLength taskProcessor)

-- Add B + 1 to each item to limit a bin to three items, even when some have size zero.
private structure BinClock where
  xs : List ℕ
  B : ℕ

namespace BinClock

private def n (p : BinClock) : ℕ := p.xs.length
private def m (p : BinClock) : ℕ := p.n / 3
private def size (p : BinClock) (i : ℕ) : ℕ := p.xs.getD i 0
private def weight (p : BinClock) (i : ℕ) : ℕ := p.size i + (p.B + 1)
private def cap (p : BinClock) : ℕ := p.B + 3 * (p.B + 1)
private def valid (p : BinClock) : Bool :=
  decide (p.n % 3 = 0 ∧ ∑ i ∈ range p.n, p.size i = p.m * p.B)
private def Fits (p : BinClock) : Prop := ∃ b : ℕ → ℕ, (∀ i < p.n, b i < p.m) ∧
  ∀ t < p.m, ∑ i ∈ range p.n with b i = t, p.weight i ≤ p.cap

variable (p : BinClock)

-- A clock chain leaves one free processor per slot. Each bin has an alternating window and
-- an extra slot, with the same free processor as the first slot of the next bin.
private def stride : ℕ := 2 * p.cap + 1
private def span : ℕ := p.m * p.stride
private def budget : ℕ := (p.n + 1) * p.span
private def ticks : ℕ := 2 * p.budget + 1
private def limit : ℕ := (∑ t ∈ range p.ticks, (t + 1)) + p.budget
private def clock (t : ℕ) : ℕ := if t < p.span then 2 - t % p.stride % 2 else 2
private def len (j : ℕ) : ℕ := if j < p.ticks then 1 else 2 * p.weight (j - p.ticks)
private def cpu (j k : ℕ) : ℕ := if j < p.ticks then p.clock j else k % 2 + 1
private def job (j : ℕ) : List (ℕ × ℕ) := (List.range (p.len j)).map fun k => (1, p.cpu j k)
private def shop : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance :=
  ((2, (List.range (p.ticks + p.n)).map p.job, if p.valid then p.limit else 0),
    (List.range (2 * p.budget)).map fun j => (j, j + 1))

-- In a no-wait schedule, the start time of a job determines all its task times.
private def Runs : Prop := ∃ s : ℕ → ℕ,
  (∀ j < 2 * p.budget, s j < s (j + 1)) ∧
  (∀ i < p.ticks + p.n, ∀ j < p.ticks + p.n, ∀ k < p.len i, ∀ l < p.len j,
    s i + k = s j + l → p.cpu i k = p.cpu j l → i = j) ∧
  (∑ t ∈ range p.ticks, (s t + 1)) +
    (∑ i ∈ range p.n, (s (p.ticks + i) + 2 * p.weight i)) ≤ p.limit

private theorem partition_iff :
    ThreePartition.WellFormed (p.xs, p.B) ∧ ThreePartition.ThreePartitionFeasible (p.xs, p.B) ↔
      p.valid ∧ p.Fits := by
  let bin (b : ℕ → ℕ) (t : ℕ) := (range p.n).filter fun i => b i = t
  have counts (a : List ℕ) (t : ℕ) :
      ((List.range p.n).filter fun i => a.getD i 0 == t).length =
        (bin (fun i => a.getD i 0) t).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
    have hr : (List.range p.n).toFinset = range p.n := by ext; simp
    simp [bin, hr]
  have total (b : ℕ → ℕ) (hb : ∀ i < p.n, b i < p.m) (g : ℕ → ℕ) :
      ∑ t ∈ range p.m, ∑ i ∈ bin b t, g i = ∑ i ∈ range p.n, g i :=
    sum_fiberwise_of_maps_to (g := b) (fun i hi => mem_range.mpr (hb i (mem_range.mp hi))) g
  have load (b : ℕ → ℕ) (t : ℕ) : ∑ i ∈ bin b t, p.weight i =
      (∑ i ∈ bin b t, p.size i) + (bin b t).card * (p.B + 1) := by
    simp [weight, sum_add_distrib]
  simp only [valid, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, a, _, ha, hs⟩
    let b := fun i => a.getD i 0
    have hc (t : ℕ) (ht : t < p.m) :
        (bin b t).card = 3 ∧ ∑ i ∈ bin b t, p.size i = p.B := by
      have h := hs t ht
      rw [← counts a, sum_filter]
      exact h
    refine ⟨⟨hw, ?_⟩, b, ha, ?_⟩
    · rw [← total b ha, sum_congr rfl (fun t ht => (hc t (mem_range.mp ht)).2)]
      simp
    · intro t ht
      change ∑ i ∈ bin b t, p.weight i ≤ p.cap
      rw [load, (hc t ht).1, (hc t ht).2]
      exact le_rfl
  · rintro ⟨⟨hw, hs⟩, b, hb, hcap⟩
    -- First saturate the bin counts, then the sums of the original entries.
    have full (g : ℕ → ℕ) (d : ℕ) (hle : ∀ t < p.m, g t ≤ d)
        (heq : ∑ t ∈ range p.m, g t = p.m * d) (t : ℕ) (ht : t < p.m) : g t = d := by
      refine (hle t ht).eq_or_lt.resolve_right fun hlt => ?_
      have h := sum_lt_sum (s := range p.m) (g := fun _ => d)
        (fun u hu => hle u (mem_range.mp hu)) ⟨t, mem_range.mpr ht, hlt⟩
      simp [heq] at h
    have hc : ∀ t < p.m, (bin b t).card = 3 := by
      apply full (fun t => (bin b t).card) 3
      · intro t ht
        have h : ∑ i ∈ bin b t, p.weight i ≤ p.cap := hcap t ht
        rw [load, cap] at h
        by_contra! bad
        have := Nat.mul_le_mul_right (p.B + 1) (show 4 ≤ (bin b t).card by omega)
        omega
      · have he := total b hb (fun _ => 1)
        simp only [sum_const, smul_eq_mul, mul_one, card_range] at he
        rw [he, m]
        omega
    have hv : ∀ t < p.m, ∑ i ∈ bin b t, p.size i = p.B := by
      refine full (fun t => ∑ i ∈ bin b t, p.size i) p.B ?_ ((total b hb _).trans hs)
      intro t ht
      have h : ∑ i ∈ bin b t, p.weight i ≤ p.cap := hcap t ht
      rw [load, hc t ht, cap] at h
      exact Nat.le_of_add_le_add_right h
    let a := (List.range p.n).map b
    have get (i : ℕ) (hi : i < p.n) : a.getD i 0 = b i := by
      simp [a, List.getD_eq_getElem?_getD, hi]
    refine ⟨hw, a, by simp [a, n], fun i hi => (get i hi).symm ▸ hb i hi, fun t ht => ?_⟩
    have hbin : bin (fun i => a.getD i 0) t = bin b t :=
      filter_congr fun i hi => by simp only [get i (mem_range.mp hi)]
    change ((List.range p.n).filter fun j => a.getD j 0 == t).length = 3 ∧
      ∑ j ∈ range p.n, (if a.getD j 0 = t then p.size j else 0) = p.B
    rw [counts, ← sum_filter]
    change (bin (fun i => a.getD i 0) t).card = 3 ∧
      ∑ j ∈ bin (fun i => a.getD i 0) t, p.size j = p.B
    rw [hbin]
    exact ⟨hc t ht, hv t ht⟩

private theorem shop_wf : WellFormed p.shop ↔ p.valid := by
  have bound : 0 < p.shop.1.2.2 ↔ p.valid := by
    have h : 0 < p.limit := by
      rw [limit, ticks, sum_range_succ]
      omega
    by_cases hv : p.valid <;> simp [shop, hv, h]
  refine ⟨fun hw => bound.mp hw.1.2.2.2.2, fun hv => ?_⟩
  have jobs (u) (hu : u ∈ p.shop.1.2.1) : ∃ j, u = p.job j := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨j, rfl⟩
  have arcs (a) (ha : a ∈ p.shop.2) : a.1 < 2 * p.budget ∧ a.2 = a.1 + 1 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact ⟨List.mem_range.mp hj, rfl⟩
  refine ⟨⟨Nat.zero_lt_two, ?_, ?_, ?_, bound.mpr hv⟩, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, rfl⟩ := jobs u hu
    apply List.ne_nil_of_length_pos
    simp only [job, List.length_map, List.length_range, len, weight]
    split <;> omega
  · intro u hu t ht
    obtain ⟨j, rfl⟩ := jobs u hu
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    change 1 ≤ p.cpu j k ∧ p.cpu j k ≤ 2
    unfold cpu clock
    split_ifs <;> omega
  · intro u hu
    obtain ⟨j, rfl⟩ := jobs u hu
    apply List.isChain_iff_getElem.mpr
    intro k hk
    simp only [job, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      len, cpu] at hk ⊢
    split_ifs at * <;> omega
  · intro u hu t ht
    obtain ⟨j, rfl⟩ := jobs u hu
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    rfl
  · intro a ha
    obtain ⟨h1, h2⟩ := arcs a ha
    simp only [shop, List.length_map, List.length_range, ticks]
    omega
  · intro a ha b hb e
    exact Prod.ext e (by rw [(arcs a ha).2, (arcs b hb).2, e])
  · intro a ha b hb e
    exact Prod.ext (by have := (arcs a ha).2; have := (arcs b hb).2; omega) e
  · intro j hj
    have up {a b} (hab : Arc p.shop a b) : a < b := by
      have he : b.val = a.val + 1 := (arcs _ hab).2
      exact Fin.lt_def.mpr (by omega)
    have inc {a b} (hab : Relation.TransGen (Arc p.shop) a b) : a < b := by
      induction hab with
      | single h => exact up h
      | tail _ h ih => exact ih.trans (up h)
    exact lt_irrefl j (inc hj)

private theorem shop_iff (h : p.valid) :
    TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible p.shop ↔ p.Runs := by
  let jobs := p.shop.1.2.1
  have number : jobs.length = p.ticks + p.n := by simp [jobs, shop]
  have lengths (j : Fin jobs.length) : (jobs.get j).length = p.len j := by
    rw [List.get_eq_getElem]
    simp [jobs, shop, job]
  have pos (j : Fin jobs.length) : 0 < (jobs.get j).length := by
    rw [lengths, len, weight]
    split <;> omega
  have unit (t : Task p.shop.1) : taskLength p.shop.1 t = 1 := by
    simp [taskLength, shop, job]
  have processor (t : Task p.shop.1) : taskProcessor p.shop.1 t = p.cpu t.1 t.2 := by
    simp [taskProcessor, shop, job]
  have edge (i j : Fin jobs.length) : Arc p.shop i j ↔
      i.val < 2 * p.budget ∧ j.val = i.val + 1 := by
    simp only [Arc, shop, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, e, e'⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hi, he⟩
      exact ⟨i, hi, rfl, he.symm⟩
  have one (j : ℕ) (hj : j < 2 * p.budget) : p.len j = 1 :=
    ite_eq_left (show j < p.ticks by unfold ticks; omega)
  have total (s : ℕ → ℕ) : (∑ j : Fin jobs.length, (s j + p.len j)) =
      (∑ t ∈ range p.ticks, (s t + 1)) +
      ∑ i ∈ range p.n, (s (p.ticks + i) + 2 * p.weight i) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => s j + p.len j), number, sum_range_add]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [len, mem_range.mp hj]
    · exact sum_congr rfl fun j _ => by simp [len]
  have lim : p.shop.1.2.2 = p.limit := ite_eq_left h
  constructor
  · rintro ⟨σ, hinj, _, hstep, harc, C, hC, hsum⟩
    let s (i : ℕ) := if hi : i < jobs.length then σ ⟨⟨i, hi⟩, ⟨0, pos _⟩⟩ else 0
    have start (j : Fin jobs.length) (k : ℕ) (hk : k < (jobs.get j).length) :
        σ ⟨j, ⟨k, hk⟩⟩ = s j + k := by
      induction k with
      | zero => simp [s, j.isLt]
      | succ k ih =>
        have hk' := Nat.lt_of_succ_lt hk
        rw [hstep j ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, unit, ih hk', Nat.add_assoc]
    refine ⟨s, fun i hi => ?_, fun i hi j hj k hk l hl e he => ?_, ?_⟩
    · let a : Fin jobs.length := ⟨i, by rw [number, ticks]; omega⟩
      let b : Fin jobs.length := ⟨i + 1, by rw [number, ticks]; omega⟩
      have ha : 0 + 1 = (jobs.get a).length := by rw [lengths, one i hi]
      have H := harc a b ((edge a b).mpr ⟨hi, rfl⟩) ⟨0, pos a⟩ ⟨0, pos b⟩ ha rfl
      rw [start, start, unit] at H
      exact H
    · let a : Fin jobs.length := ⟨i, hi.trans_eq number.symm⟩
      let b : Fin jobs.length := ⟨j, hj.trans_eq number.symm⟩
      have ha : k < (jobs.get a).length := by rw [lengths]; exact hk
      have hb : l < (jobs.get b).length := by rw [lengths]; exact hl
      have H := hinj ⟨a, ⟨k, ha⟩⟩ ⟨b, ⟨l, hb⟩⟩ (by rw [processor, processor]; exact he)
        (by rw [start, start]; exact e)
      exact congrArg (fun t => t.1.val) H
    · rw [← total, ← lim]
      refine le_trans (sum_le_sum fun j _ => ?_) hsum
      let k := (jobs.get j).length - 1
      have hk : k + 1 = (jobs.get j).length := Nat.sub_add_cancel (pos j)
      have H := hC j ⟨k, Nat.lt_of_succ_le hk.le⟩ hk
      rw [start, unit, Nat.add_assoc, hk, lengths] at H
      exact H.ge
  · rintro ⟨s, hstep, hinj, hsum⟩
    refine ⟨fun t => s t.1 + t.2.val, fun t u he et => ?_, fun t u _ hl => ?_,
      fun j k l e => ?_, fun i j ha k l hk hl => ?_, fun j => s j + p.len j,
      fun j k hk => ?_, ?_⟩
    · rw [processor, processor] at he
      have ej := hinj _ (t.1.isLt.trans_eq number) _ (u.1.isLt.trans_eq number)
        _ (t.2.isLt.trans_eq (lengths _)) _ (u.2.isLt.trans_eq (lengths _)) et he
      obtain ⟨i, k⟩ := t
      obtain ⟨j, l⟩ := u
      obtain rfl : i = j := Fin.ext ej
      exact congrArg (fun z => Sigma.mk i z) (Fin.ext (Nat.add_left_cancel et))
    · rw [unit]
      exact hl
    · dsimp only
      rw [unit, e, Nat.add_assoc]
    · obtain ⟨hi, e⟩ := (edge i j).mp ha
      have hz : k.val + 1 = 1 := hk.trans ((lengths i).trans (one i hi))
      dsimp only
      rw [unit, hl, e, Nat.add_assoc, hz]
      exact hstep i hi
    · rw [unit, Nat.add_assoc, hk, lengths]
    · rw [total, lim]
      exact hsum

private theorem fits_of_runs : p.Runs → p.Fits := by
  rintro ⟨s, step, inj, cost⟩
  unfold limit at cost
  have gap (i d : ℕ) (hd : i + d < p.ticks) : s i + d ≤ s (i + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [ticks] at hd
      have h := step (i + d) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact Nat.succ_le_of_lt ((ih (by unfold ticks; omega)).trans_lt h)
  have lower (t : ℕ) (ht : t < p.ticks) : t ≤ s t := by
    have h := gap 0 t (by simpa)
    rw [zero_add] at h
    omega
  have minCost : ∑ t ∈ range p.ticks, (t + 1) ≤ ∑ t ∈ range p.ticks, (s t + 1) :=
    sum_le_sum fun t ht => Nat.add_le_add_right (lower t (mem_range.mp ht)) _
  -- A delay at or before the budget would charge an extra unit on every one of the last
  -- budget + 1 clock completions.
  have fixed (i : ℕ) (hi : i ≤ p.budget) : s i = i := by
    refine (lower i (by unfold ticks; omega)).eq_or_lt.resolve_right ?_ |>.symm
    intro late
    have htail : ∑ j ∈ range (p.budget + 1), (p.budget + j + 1 + 1) ≤
        ∑ j ∈ range (p.budget + 1), (s (p.budget + j) + 1) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have h := gap i (p.budget + j - i) (by unfold ticks; omega)
      rw [Nat.add_sub_of_le (by omega : i ≤ p.budget + j)] at h
      omega
    have hfront : ∑ t ∈ range p.budget, (t + 1) ≤ ∑ t ∈ range p.budget, (s t + 1) := by
      refine sum_le_sum fun t ht => Nat.add_le_add_right (lower t ?_) _
      have := mem_range.mp ht
      unfold ticks
      omega
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at htail
    have hc := (Nat.le_add_right _ _).trans cost
    rw [show p.ticks = p.budget + (p.budget + 1) by unfold ticks; omega,
      sum_range_add, sum_range_add (fun t => t + 1)] at hc
    omega
  let start (i : ℕ) := s (p.ticks + i)
  have end_le (i : ℕ) (hi : i < p.n) : start i + 2 * p.weight i ≤ p.budget := by
    have h := single_le_sum (f := fun j => s (p.ticks + j) + 2 * p.weight j)
      (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
    unfold start
    omega
  have free (i : ℕ) (hi : i < p.n) (k : ℕ) (hk : k < 2 * p.weight i) :
      k % 2 + 1 ≠ p.clock (start i + k) := by
    intro e
    have ub := end_le i hi
    have ht : start i + k < p.ticks := by unfold ticks; omega
    have H := inj (p.ticks + i) (by omega) (start i + k) (by omega) k
      (by simpa [len] using hk) 0 (by simp [len, ht]) (fixed (start i + k) (by omega)).symm
      (by simpa [cpu, ht] using e)
    omega
  -- The last operation uses processor 2, which the clock occupies throughout the tail.
  have inside (i : ℕ) (hi : i < p.n) : start i + 2 * p.weight i ≤ p.span := by
    have hp : 0 < p.weight i := by unfold weight; omega
    have h := free i hi (2 * p.weight i - 1) (by omega)
    unfold clock at h
    split at h <;> omega
  have parity (i : ℕ) (hi : i < p.n) (k : ℕ) (hk : k < 2 * p.weight i) :
      k % 2 = (start i + k) % p.stride % 2 := by
    have h := free i hi k hk
    have hu := inside i hi
    rw [clock, ite_eq_left (show start i + k < p.span by omega)] at h
    omega
  let b (i : ℕ) := start i / p.stride
  have st : 0 < p.stride := Nat.succ_pos _
  have base (i : ℕ) : start i % p.stride + b i * p.stride = start i := by
    rw [Nat.mul_comm, show b i = start i / p.stride from rfl, Nat.mod_add_div]
  -- An item crossing a boundary would put its odd-numbered operation at offset zero.
  have window (i : ℕ) (hi : i < p.n) : start i + 2 * p.weight i ≤ b i * p.stride + 2 * p.cap := by
    have hp : 0 < p.weight i := by unfold weight; omega
    have even := parity i hi 0 (by omega)
    rw [add_zero] at even
    have r := Nat.mod_lt (start i) st
    have eq := base i
    have hs : p.stride = 2 * p.cap + 1 := rfl
    by_contra! bad
    let k := p.stride - start i % p.stride
    have h := parity i hi k (by unfold k; omega)
    have he : start i + k = (b i + 1) * p.stride := by rw [Nat.succ_mul]; unfold k; omega
    rw [he, Nat.mul_mod_left, Nat.zero_mod] at h
    unfold k at h
    omega
  refine ⟨b, fun i hi => ?_, fun t _ => ?_⟩
  · have hu := inside i hi
    have hp : 0 < p.weight i := by unfold weight; omega
    unfold span at hu
    exact (Nat.div_lt_iff_lt_mul st).mpr (by omega)
  · let I := (range p.n).filter fun i => b i = t
    let slots (i : ℕ) := Ico (start i) (start i + 2 * p.weight i)
    have hd : (I : Set ℕ).PairwiseDisjoint slots := by
      intro i hi j hj hne
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      refine disjoint_left.mpr fun u hui huj => ?_
      obtain ⟨ai, zi⟩ := mem_Ico.mp hui
      obtain ⟨aj, zj⟩ := mem_Ico.mp huj
      have ki : u - start i < 2 * p.weight i := by omega
      have kj : u - start j < 2 * p.weight j := by omega
      have ei := Nat.add_sub_of_le ai
      have ej := Nat.add_sub_of_le aj
      have pi := parity i hi' _ ki
      have pj := parity j hj' _ kj
      rw [ei] at pi
      rw [ej] at pj
      exact hne (Nat.add_left_cancel (inj (p.ticks + i) (by omega) (p.ticks + j) (by omega)
        (u - start i) (by simpa [len] using ki) (u - start j) (by simpa [len] using kj)
        (ei.trans ej.symm) (by simp [cpu, pi, pj])))
    have sub : I.biUnion slots ⊆ Ico (t * p.stride) (t * p.stride + 2 * p.cap) := by
      intro u hu
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hin, hit⟩ := mem_filter.mp hi
      have he := window i (mem_range.mp hin)
      have ha := base i
      obtain ⟨hl, hr⟩ := mem_Ico.mp hui
      rw [← hit]
      exact mem_Ico.mpr ⟨by omega, hr.trans_le he⟩
    have hc := card_le_card sub
    rw [card_biUnion hd] at hc
    simp only [slots, Nat.card_Ico, Nat.add_sub_cancel_left, ← mul_sum] at hc
    exact Nat.le_of_mul_le_mul_left hc Nat.zero_lt_two

private theorem runs_of_fits : p.Fits → p.Runs := by
  rintro ⟨b, hb, hcap⟩
  -- Place each item after those of smaller index assigned to the same bin.
  let before (i : ℕ) := ∑ j ∈ range i with b j = b i, p.weight j
  let start (i : ℕ) := b i * p.stride + 2 * before i
  have prefix_le (i j : ℕ) (hij : i < j) :
      before i + p.weight i ≤ ∑ l ∈ range j with b l = b i, p.weight l := by
    have h := sum_le_sum_of_subset (f := p.weight)
      (filter_subset_filter (fun l => b l = b i) (range_mono hij))
    rw [sum_filter, sum_range_succ, ite_eq_left rfl, ← sum_filter] at h
    exact h
  have bound (i : ℕ) (hi : i < p.n) : before i + p.weight i ≤ p.cap :=
    (prefix_le i p.n hi).trans (hcap _ (hb i hi))
  have last (i : ℕ) (hi : i < p.n) : start i + 2 * p.weight i < (b i + 1) * p.stride := by
    have := bound i hi
    have hs : p.stride = 2 * p.cap + 1 := rfl
    rw [Nat.succ_mul (b i) p.stride]
    unfold start
    omega
  have ends (i : ℕ) (hi : i < p.n) : start i + 2 * p.weight i ≤ p.span :=
    (last i hi).le.trans (Nat.mul_le_mul_right _ (hb i hi))
  have free (i : ℕ) (hi : i < p.n) (k : ℕ) (hk : k < 2 * p.weight i) :
      p.clock (start i + k) ≠ k % 2 + 1 := by
    have he := ends i hi
    have hw := bound i hi
    have hmod : (start i + k) % p.stride = 2 * before i + k := by
      unfold start
      rw [Nat.add_assoc, Nat.mul_comm (b i), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by unfold stride; omega)]
    rw [clock, ite_eq_left (by omega : start i + k < p.span), hmod]
    omega
  have separate (i j : ℕ) (hi : i < p.n) (hij : b i < b j ∨ b i = b j ∧ i < j) :
      start i + 2 * p.weight i ≤ start j := by
    rcases hij with h | ⟨h, hij⟩
    · exact (last i hi).le.trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _))
    · have hpre : before i + p.weight i ≤ before j := by
        have he := prefix_le i j hij
        rw [h] at he
        exact he
      unfold start
      rw [h]
      omega
  let s (j : ℕ) := if j < p.ticks then j else start (j - p.ticks)
  refine ⟨s, fun j hj => ?_, fun i hi j hj k hk l hl et ep => ?_, ?_⟩
  · unfold s ticks
    split_ifs <;> omega
  · have casesJob (u : ℕ) (hu : u < p.ticks + p.n) :
        u < p.ticks ∨ ∃ v < p.n, u = p.ticks + v := by
      by_cases h : u < p.ticks
      · exact Or.inl h
      · exact Or.inr ⟨u - p.ticks, by omega, by omega⟩
    rcases casesJob i hi with hi' | ⟨a, ha, rfl⟩ <;>
      rcases casesJob j hj with hj' | ⟨c, hc, rfl⟩
    · simp [s, len, hi', hj'] at hk hl et
      omega
    · simp only [s, cpu, len, hi', Nat.not_lt_of_ge (Nat.le_add_right p.ticks c),
        ↓reduceIte, Nat.add_sub_cancel_left, Nat.lt_one_iff] at hk hl et ep
      rw [hk, add_zero] at et
      exact (free c hc l hl (et ▸ ep)).elim
    · simp only [s, cpu, len, hj', Nat.not_lt_of_ge (Nat.le_add_right p.ticks a),
        ↓reduceIte, Nat.add_sub_cancel_left, Nat.lt_one_iff] at hk hl et ep
      rw [hl, add_zero] at et
      exact (free a ha k hk (et.symm ▸ ep.symm)).elim
    · simp [s, len] at hk hl et
      by_contra ne
      have hd : b a < b c ∨ b a = b c ∧ a < c ∨ b c < b a ∨ b c = b a ∧ c < a := by omega
      rcases hd with h | h | h | h
      · have := separate a c ha (.inl h); omega
      · have := separate a c ha (.inr h); omega
      · have := separate c a hc (.inl h); omega
      · have := separate c a hc (.inr h); omega
  · unfold limit
    refine Nat.add_le_add (sum_le_sum fun t ht => ?_) ?_
    · simp [s, mem_range.mp ht]
    calc
      _ ≤ ∑ _i ∈ range p.n, p.span := sum_le_sum fun i hi => by
        simpa [s] using ends i (mem_range.mp hi)
      _ ≤ p.budget := by simp [budget, Nat.succ_mul]

end BinClock

private def parse (x : List Bool) : BinClock :=
  let i := (bitDecode (α := ThreePartition.ThreePartitionInstance) x).elim ([0], 0) id
  ⟨i.1, i.2⟩

open PolyRaw (const fst snd) in
private theorem poly_shop {f : List Bool → List Bool} (hf : IsPolyTime f) (q : Polynomial ℕ)
    (hq : ∀ x (i : ThreePartition.ThreePartitionInstance), bitDecode (f x) = some i →
      (∀ a ∈ i.1, a ≤ q.eval x.length) ∧ i.2 ≤ q.eval x.length) :
    PolyRaw fun x => (parse (f x)).shop := by
  let P := fun x => parse (f x)
  have data : PolyRaw fun x => ((P x).xs, (P x).B) := by
    apply PolyRaw.of_bits
    exact hf.comp (PolyRaw.decodeElim (g := id)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
        FrameLoop.polyDecodable_nat) PolyRaw.id (([0], 0) : ThreePartition.ThreePartitionInstance))
  have xs : PolyRaw fun x => (P x).xs := data.comp fst
  have target : PolyRaw fun x => (P x).B := data.comp snd
  have n : PolyRaw fun x => (P x).n := xs.comp .length
  have m : PolyRaw fun x => (P x).m := n.natDiv (const 3)
  have cap : PolyRaw fun x => (P x).cap := target.natAdd ((const 3).natMul
    (target.natAdd (const 1)))
  have stride : PolyRaw fun x => (P x).stride := ((const 2).natMul cap).natAdd (const 1)
  have span : PolyRaw fun x => (P x).span := m.natMul stride
  have budget : PolyRaw fun x => (P x).budget := (n.natAdd (const 1)).natMul span
  have twice : PolyRaw fun x => 2 * (P x).budget := (const 2).natMul budget
  have ticks : PolyRaw fun x => (P x).ticks := twice.natAdd (const 1)
  have small (x : List Bool) : (∀ a ∈ (P x).xs, a ≤ q.eval x.length) ∧
      (P x).B ≤ q.eval x.length := by
    unfold P parse
    cases h : bitDecode (α := ThreePartition.ThreePartitionInstance) (f x) with
    | none => simp
    | some i => exact hq x i h
  -- The numeric entries are bounded even for out-of-range lookups and failed decodings.
  have entries (z : List Bool × ℕ) (j : ℕ) : (P z.1).size j ≤ q.eval (bitEncode z).length ∧
      (P z.1).B ≤ q.eval (bitEncode z).length := by
    have hz : z.1.length ≤ (bitEncode z).length := by
      have := PolyRaw.length_le_encode_list z.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have h := TM2Composition.eval_mono q hz
    refine ⟨?_, (small z.1).2.trans h⟩
    unfold BinClock.size
    by_cases hj : j < (P z.1).xs.length
    · simpa [List.getD_eq_getElem?_getD, hj] using
        ((small z.1).1 _ (List.getElem_mem hj)).trans h
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (P z.1).xs.length ≤ j)]
  -- Bound the number of jobs by a polynomial in the encoding length, not the binary values.
  obtain ⟨r, hr⟩ : ∃ r : Polynomial ℕ, ∀ x, (P x).n ≤ r.eval (bitEncode x).length := by
    obtain ⟨F, hF, he⟩ := xs
    obtain ⟨r, hr⟩ := IsPolyTime.length_bound hF
    refine ⟨r, fun x => (PolyRaw.length_le_encode_list (P x).xs).trans ?_⟩
    rw [← he]
    exact hr _
  let R := 2 * ((r + 1) * (r * (2 * (q + 3 * (q + 1)) + 1)))
  have bound (x : List Bool) : 2 * (P x).budget ≤ R.eval (bitEncode x).length := by
    have hb := (small x).2.trans (TM2Composition.eval_mono q (PolyRaw.length_le_encode_list x))
    have hn := hr x
    have hm : (P x).m ≤ r.eval (bitEncode x).length := (Nat.div_le_self _ _).trans hn
    simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    unfold BinClock.budget BinClock.span BinClock.stride BinClock.cap
    gcongr
  have jobs : PolyRaw fun x => List.range ((P x).ticks + (P x).n) := by
    refine PolyRaw.range (ticks.natAdd n) (R + 1 + r) fun x => ?_
    simp only [Polynomial.eval_add, Polynomial.eval_one, BinClock.ticks]
    exact Nat.add_le_add (Nat.add_le_add_right (bound x) _) (hr x)
  have arcs := PolyRaw.listMap (f := fun _ j => (j, j + 1)) (twice.range R bound)
    (snd.pair (snd.natAdd (const 1)))
  have len : PolyRaw fun z : List Bool × ℕ => (P z.1).len z.2 :=
    PolyRaw.ite_comp (snd.decide_lt (fst.comp ticks)) (const 1)
      ((const 2).natMul (((fst.comp xs).getD_comp (snd.natSub (fst.comp ticks)) 0).natAdd
        ((fst.comp target).natAdd (const 1))))
  have positions : PolyRaw fun z : List Bool × ℕ => List.range ((P z.1).len z.2) := by
    refine len.range (2 * (q + (q + 1))) fun z => ?_
    obtain ⟨ha, hb⟩ := entries z (z.2 - (P z.1).ticks)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat, BinClock.len, BinClock.weight]
    split <;> omega
  have clock : PolyRaw fun z : List Bool × ℕ => (P z.1).clock z.2 := by
    have off := (snd.pair (fst.comp stride)).comp BinaryNatArith.natMod_raw
    exact PolyRaw.ite_comp (snd.decide_lt (fst.comp span))
      ((const 2).natSub ((off.pair (const 2)).comp BinaryNatArith.natMod_raw)) (const 2)
  have cpu : PolyRaw fun u : (List Bool × ℕ) × ℕ => (P u.1.1).cpu u.1.2 u.2 :=
    PolyRaw.ite_comp (fst.comp (snd.decide_lt (fst.comp ticks))) (fst.comp clock)
      (((snd.pair (const 2)).comp BinaryNatArith.natMod_raw).natAdd (const 1))
  have job : PolyRaw fun z : List Bool × ℕ => (P z.1).job z.2 :=
    PolyRaw.listMap (f := fun (z : List Bool × ℕ) k => (1, (P z.1).cpu z.2 k)) positions
      ((const 1).pair cpu)
  have content := PolyRaw.listMap (f := fun x j => (P x).job j) jobs job
  -- Count a concatenation of unary lists for the total check.
  have sum : PolyRaw fun x => ∑ i ∈ range (P x).n, (P x).size i := by
    have sizes : PolyRaw fun z : List Bool × ℕ => (P z.1).size z.2 :=
      (fst.comp xs).getD_comp snd 0
    have unary := PolyRaw.listFlatMap (f := fun x i => List.range ((P x).size i))
      xs.range_length_comp (sizes.range q fun z => (entries z z.2).1)
    refine unary.length_comp.congr fun x => ?_
    change ((List.range (P x).n).flatMap _).length = _
    induction (P x).n with
    | zero => simp
    | succ k ih => simp [List.range_succ, sum_range_succ, ih]
  have valid : PolyRaw fun x => (P x).valid := PolyRaw.decide_and
    (((n.pair (const 3)).comp BinaryNatArith.natMod_raw).decide_eq (const 0))
    (sum.decide_eq (m.natMul target))
  have lim : PolyRaw fun x => (P x).limit := by
    refine ((((ticks.natMul (ticks.natSub (const 1))).natDiv (const 2)).natAdd ticks).natAdd
      budget).congr fun x => ?_
    simp [BinClock.limit, sum_add_distrib, sum_range_id]
  exact ((const 2).pair (content.pair (valid.ite lim (const 0)))).pair arcs

public section

/-- **SAT reduces to TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust's classification
(`J2|chains; pᵢⱼ = 1; no-wait|∑ Cᵢ`). -/
public theorem satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChainsCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec := by
  obtain ⟨f, hf, he, q, hq⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  refine ⟨fun x => bitEncode (parse (f x)).shop, (poly_shop hf q hq).isPolyTime.comp polyEncode,
    fun x => ?_⟩
  have h (p : BinClock) : twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec (bitEncode p.shop) =
      true ↔ ThreePartition.WellFormed (p.xs, p.B) ∧
        ThreePartition.ThreePartitionFeasible (p.xs, p.B) := by
    rw [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
      p.partition_iff]
    simp only [decide_eq_true_eq, p.shop_wf]
    exact and_congr_right fun hv => (p.shop_iff hv).trans ⟨p.fits_of_runs, p.runs_of_fits⟩
  rw [he, Bool.eq_iff_iff, h, ThreePartition.threePartitionDec]
  unfold parse
  cases bitDecode (α := ThreePartition.ThreePartitionInstance) (f x) with
  | none => simp [ThreePartition.WellFormed]
  | some i => simp

end

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime
