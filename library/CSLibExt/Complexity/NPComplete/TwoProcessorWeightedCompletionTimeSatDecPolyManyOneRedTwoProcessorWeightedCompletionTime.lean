/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTimeDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-processor weighted completion time

This module proves `satDec_polyManyOneRed_twoProcessorWeightedCompletionTime`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime

section Helpers

open SchedulingToMinimizeWeightedCompletionTime
  (SchedulingToMinimizeWeightedCompletionTimeInstance Task taskLength weight running
    weightedCompletionTime SchedulingToMinimizeWeightedCompletionTimeFeasible)

private def Separated {α : Type} (p t : α → ℕ) (s : Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i + p i ≤ t j ∨ t j + p j ≤ t i

-- On one processor, the square of its total load measures the contribution of
-- the waiting times in a schedule without idle time.
private theorem oneProcessor_lower {α : Type} (p t : α → ℕ) (hp : ∀ i, 0 < p i)
    (s : Finset α) (hsep : Separated p t s) (b : ℕ)
    (hb : ∀ i ∈ s, t i + p i ≤ b) :
    (∑ i ∈ s, p i) ≤ b ∧
      (∑ i ∈ s, p i) ^ 2 + (∑ i ∈ s, p i ^ 2) ≤
        2 * ∑ i ∈ s, (t i + p i) * p i := by
  classical
  induction s using Finset.strongInductionOn generalizing b
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s t hs
  let r := s.erase j
  have hr : r ⊂ s := Finset.erase_ssubset hj
  have hi : insert j r = s := Finset.insert_erase hj
  have hnj : j ∉ r := Finset.notMem_erase _ _
  have hfinish (i : α) (hi : i ∈ r) : t i + p i ≤ t j := by
    have hi' := Finset.mem_erase.mp hi
    rcases hsep i hi'.2 j hj hi'.1 with h | h
    · exact h
    · have := hmax i hi'.2
      have := hp j
      omega
  obtain ⟨hload, hcost⟩ := ih r hr
    (fun i hi k hk hne => hsep i (hr.le hi) k (hr.le hk) hne) (t j) hfinish
  rw [← hi]
  simp only [Finset.sum_insert hnj]
  constructor
  · have := hb j hj
    omega
  · have h := Nat.mul_le_mul_right (p j) hload
    nlinarith only [h, hcost]

private theorem oneProcessor_pack {α : Type} (p : α → ℕ) (s : Finset α) :
    ∃ t : α → ℕ, Separated p t s ∧ (∀ i ∈ s, t i + p i ≤ ∑ j ∈ s, p j) ∧
      2 * (∑ i ∈ s, (t i + p i) * p i) =
        (∑ i ∈ s, p i) ^ 2 + (∑ i ∈ s, p i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Separated]⟩
  | insert j r hj ih =>
    obtain ⟨t, hsep, hfin, hcost⟩ := ih
    let load := ∑ i ∈ r, p i
    let u (i : α) := if i = j then load else t i
    have hu (i : α) (hi : i ∈ r) : u i = t i := by
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [u, hne]
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i hi k hk hne
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have hk' := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hne)
        exact .inr (by simpa [u, Ne.symm hne] using hfin k hk')
      · rcases Finset.mem_insert.mp hk with hk | hk
        · subst k
          exact .inl (by simpa [u, load, hne] using hfin i hi)
        · simpa only [hu i hi, hu k hk] using hsep i hi k hk hne
    · intro i hi
      rw [Finset.sum_insert hj]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [u, load, Nat.add_comm]
      · rw [hu i hi]
        have := hfin i hi
        omega
    · simp only [Finset.sum_insert hj]
      have he : (∑ i ∈ r, (u i + p i) * p i) = ∑ i ∈ r, (t i + p i) * p i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hu i hi]
      rw [he]
      simp only [u, ite_eq_left rfl, load]
      nlinarith only [hcost]

-- Assign a latest-starting job to a processor different from the one used
-- by its sole possible predecessor still running at that job's start time.
private theorem colorIntervals {α : Type} (p t : α → ℕ) (hp : ∀ i, 0 < p i)
    (s : Finset α)
    (hcap : ∀ v, (s.filter fun i => t i ≤ v ∧ v < t i + p i).card ≤ 2) :
    ∃ c : α → Bool, ∀ q, Separated p t (s.filter fun i => c i = q) := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => false, by simp [Separated]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s t hs
  let r := s.erase j
  have hr : r ⊂ s := Finset.erase_ssubset hj
  obtain ⟨c, hc⟩ := ih r hr fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hr.le)).trans (hcap v)
  let active := r.filter fun i => t j < t i + p i
  have ha : active.card ≤ 1 := by
    have hj' : j ∉ active := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hsub : insert j active ⊆ s.filter (fun i => t i ≤ t j ∧ t j < t i + p i) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with he | hi
      · subst i
        exact Finset.mem_filter.mpr ⟨hj, le_rfl, by have := hp j; omega⟩
      · obtain ⟨hi, hrun⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hr.le hi, hmax i (hr.le hi), hrun⟩
    have h := (Finset.card_le_card hsub).trans (hcap (t j))
    rw [Finset.card_insert_of_notMem hj'] at h
    omega
  have hex : ∃ q : Bool, ∀ i ∈ active, c i ≠ q := by
    by_cases hn : active.Nonempty
    · obtain ⟨i, hi⟩ := hn
      refine ⟨!c i, fun k hk => ?_⟩
      rw [Finset.card_le_one.mp ha k hk i hi]
      cases c i <;> decide
    · exact ⟨false, fun i hi => (hn ⟨i, hi⟩).elim⟩
  obtain ⟨q, hq⟩ := hex
  let d (i : α) := if i = j then q else c i
  have prev (i : α) (hi : i ∈ s.filter fun i => d i = q) (hne : i ≠ j) :
      t i + p i ≤ t j := by
    by_contra! h
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hi
    exact hq i (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hs⟩, h⟩)
      (by simpa [d, hne] using hd)
  refine ⟨d, fun b i hi k hk hne => ?_⟩
  by_cases hij : i = j
  · subst i
    have hqb : q = b := by simpa [d] using (Finset.mem_filter.mp hi).2
    subst b
    exact .inr (prev k hk (Ne.symm hne))
  by_cases hkj : k = j
  · subst k
    have hqb : q = b := by simpa [d] using (Finset.mem_filter.mp hk).2
    subst b
    exact .inl (prev i hi hne)
  have old (x : α) (hx : x ∈ s.filter fun x => d x = b) (hne : x ≠ j) :
      x ∈ r.filter fun x => c x = b := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hm⟩, by simpa [d, hne] using hd⟩
  exact hc b i (old i hi hij) k (old k hk hkj) hne

private theorem balanced_iff {α : Type} [Fintype α] (p : α → ℕ) (hp : ∀ i, 0 < p i)
    (b k : ℕ) (htotal : ∑ i, p i = 2 * b)
    (hk : 2 * k = 2 * b ^ 2 + ∑ i, p i ^ 2) :
    (∃ t : α → ℕ, (∀ v, (Finset.univ.filter fun i => t i ≤ v ∧ v < t i + p i).card ≤ 2) ∧
      (∑ i, (t i + p i) * p i) ≤ k) ↔ ∃ s : Finset α, ∑ i ∈ s, p i = b := by
  classical
  constructor
  · rintro ⟨t, hcap, hcost⟩
    obtain ⟨c, hc⟩ := colorIntervals p t hp Finset.univ hcap
    let s := Finset.univ.filter fun i => c i = true
    have hfalse : (Finset.univ.filter fun i => c i = false) = sᶜ := by
      ext i
      cases h : c i <;> simp [s, h]
    have hsep : Separated p t sᶜ := by simpa only [hfalse] using hc false
    let deadline := Finset.univ.sum fun i => t i + p i
    have hdeadline (i : α) : t i + p i ≤ deadline :=
      Finset.single_le_sum (f := fun j => t j + p j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h₁ := (oneProcessor_lower p t hp s (hc true) deadline fun i _ => hdeadline i).2
    have h₂ := (oneProcessor_lower p t hp sᶜ hsep deadline fun i _ => hdeadline i).2
    have hloads := Finset.sum_add_sum_compl s p
    have hsq := Finset.sum_add_sum_compl s (fun i => p i ^ 2)
    have hcostSplit := Finset.sum_add_sum_compl s (fun i => (t i + p i) * p i)
    rw [htotal] at hloads
    have hbound : (∑ i ∈ s, p i) ^ 2 + (∑ i ∈ sᶜ, p i) ^ 2 ≤ 2 * b ^ 2 := by omega
    refine ⟨s, ?_⟩
    let a := ∑ i ∈ s, p i
    let d := ∑ i ∈ sᶜ, p i
    change a = b
    change a + d = 2 * b at hloads
    change a ^ 2 + d ^ 2 ≤ 2 * b ^ 2 at hbound
    have hloads' : (a : ℤ) + d = 2 * (b : ℤ) := by exact_mod_cast hloads
    have hbound' : (a : ℤ) ^ 2 + (d : ℤ) ^ 2 ≤ 2 * (b : ℤ) ^ 2 := by exact_mod_cast hbound
    by_contra hne
    have hne' : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hd : (d : ℤ) = 2 * (b : ℤ) - a := by omega
    rw [hd] at hbound'
    nlinarith only [hbound', sq_pos_of_ne_zero hne']
  · rintro ⟨s, hs⟩
    obtain ⟨l, hl, _, hcl⟩ := oneProcessor_pack p s
    obtain ⟨r, hr, _, hcr⟩ := oneProcessor_pack p sᶜ
    let t (i : α) := if i ∈ s then l i else r i
    have hleft (i : α) (hi : i ∈ s) : t i = l i := by simp [t, hi]
    have hright (i : α) (hi : i ∈ sᶜ) : t i = r i := by simp [t, Finset.mem_compl.mp hi]
    refine ⟨t, ?_, ?_⟩
    · intro v
      let a := Finset.univ.filter fun i => t i ≤ v ∧ v < t i + p i
      have hcard (u : Finset α) (hsep : Separated p t u) :
          (a.filter fun i => i ∈ u).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
        have hri := (Finset.mem_filter.mp hi).2
        have hrj := (Finset.mem_filter.mp hj).2
        by_contra hne
        rcases hsep i hi' j hj' hne with h | h <;> omega
      have hls : Separated p t s := fun i hi j hj hne => by
        simpa only [hleft i hi, hleft j hj] using hl i hi j hj hne
      have hrs : Separated p t sᶜ := fun i hi j hj hne => by
        simpa only [hright i hi, hright j hj] using hr i hi j hj hne
      have h₁ := hcard s hls
      have h₂ := hcard sᶜ hrs
      simp only [Finset.mem_compl] at h₂
      have h := Finset.card_filter_add_card_filter_not (s := a) (p := fun i => i ∈ s)
      change a.card ≤ 2
      omega
    · have hloads := Finset.sum_add_sum_compl s p
      rw [htotal, hs] at hloads
      have hs' : ∑ i ∈ sᶜ, p i = b := by omega
      have h := Finset.sum_add_sum_compl s (fun i => (t i + p i) * p i)
      have h₁ : (∑ i ∈ s, (t i + p i) * p i) = ∑ i ∈ s, (l i + p i) * p i :=
        Finset.sum_congr rfl fun i hi => by rw [hleft i hi]
      have h₂ : (∑ i ∈ sᶜ, (t i + p i) * p i) = ∑ i ∈ sᶜ, (r i + p i) * p i :=
        Finset.sum_congr rfl fun i hi => by rw [hright i hi]
      rw [h₁, h₂] at h
      rw [hs] at hcl
      rw [hs'] at hcr
      have hsq := Finset.sum_add_sum_compl s (fun i => p i ^ 2)
      omega

private theorem partition_iff_finset (as : List ℕ) :
    Partition.PartitionFeasible as ↔
      ∃ s : Finset (Fin as.length), (∑ i ∈ s, as.get i) * 2 = as.sum := by
  classical
  have hmap : (List.finRange as.length).map as.get = as := List.map_get_finRange as
  constructor
  · rintro ⟨xs, hxs, hsum⟩
    rw [← hmap] at hxs
    obtain ⟨js, hj, rfl⟩ := List.sublist_map_iff.mp hxs
    refine ⟨js.toFinset, ?_⟩
    rwa [List.sum_toFinset _ (hj.nodup (List.nodup_finRange _))]
  · rintro ⟨s, hs⟩
    let js := (List.finRange as.length).filter fun i => decide (i ∈ s)
    have hjs : js.toFinset = s := by ext i; simp [js]
    have hsub : js.Sublist (List.finRange as.length) := List.filter_sublist
    have hnd : js.Nodup := hsub.nodup (List.nodup_finRange _)
    refine ⟨js.map as.get, ?_, ?_⟩
    · have hm := hsub.map as.get
      rwa [hmap] at hm
    · rwa [← List.sum_toFinset _ hnd, hjs]

private def positiveEntries (as : List ℕ) : List ℕ :=
  as.filter (fun a => a != 0)

private theorem positiveEntries_sum (as : List ℕ) : (positiveEntries as).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold positiveEntries at ih
    by_cases h : a = 0 <;> simp [positiveEntries, h, ih]

private theorem positiveEntries_partition (as : List ℕ) :
    Partition.PartitionFeasible (positiveEntries as) ↔ Partition.PartitionFeasible as := by
  simp only [Partition.PartitionFeasible, positiveEntries_sum]
  constructor
  · rintro ⟨ls, hl, he⟩
    exact ⟨ls, hl.trans List.filter_sublist, he⟩
  · rintro ⟨ls, hl, he⟩
    exact ⟨positiveEntries ls, hl.filter _, by rwa [positiveEntries_sum]⟩

-- A balanced schedule has load as.sum on each processor. Doubling the
-- processing times makes half the sum of squared lengths integral.
private def scheduleInstance (as : List ℕ) : SchedulingToMinimizeWeightedCompletionTimeInstance :=
  (2, as.map fun a => (2 * a, 2 * a), max 1 (as.sum ^ 2 + 2 * (as.map (· ^ 2)).sum))

private theorem scheduleInstance_correct (as : List ℕ) (hpos : ∀ a ∈ as, 0 < a) :
    (WellFormed (scheduleInstance as) ∧
      SchedulingToMinimizeWeightedCompletionTimeFeasible (scheduleInstance as)) ↔
      Partition.PartitionFeasible as := by
  classical
  have hw : WellFormed (scheduleInstance as) := by
    refine ⟨⟨by change 0 < 2; decide, ?_, ?_⟩, rfl⟩
    · intro pair hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      have := hpos a ha
      change 0 < 2 * a ∧ 0 < 2 * a
      omega
    · change 1 ≤ max 1 _
      exact le_max_left _ _
  simp only [hw, true_and]
  rcases as with _ | ⟨a, as⟩
  · constructor
    · intro _
      exact ⟨[], .slnil, rfl⟩
    · intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro v
        have hcard : (Finset.univ : Finset (Task (scheduleInstance []))).card ≤ 2 := by
          change (Finset.univ : Finset (Fin 0)).card ≤ 2
          simp
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
      · change (∑ _ : Fin 0, _) ≤ 1
        simp
  let xs := a :: as
  change SchedulingToMinimizeWeightedCompletionTimeFeasible (scheduleInstance xs) ↔
    Partition.PartitionFeasible xs
  let e : Task (scheduleInstance xs) ≃ Fin xs.length :=
    finCongr (List.length_map ..)
  let p (i : Task (scheduleInstance xs)) := 2 * xs.get (e i)
  have hget (i : Task (scheduleInstance xs)) :
      ((scheduleInstance xs).2.1.get i) = (p i, p i) := by
    have hi : i.val < (xs.map fun a => (2 * a, 2 * a)).length := by
      simpa only [scheduleInstance] using i.isLt
    have hs : i.val < xs.length := by simpa only [List.length_map] using hi
    change (xs.map fun a => (2 * a, 2 * a))[i.val]'hi = (2 * xs[i.val]'hs, 2 * xs[i.val]'hs)
    exact List.getElem_map (fun a => (2 * a, 2 * a))
  have hlen (i : Task (scheduleInstance xs)) : taskLength (scheduleInstance xs) i = p i :=
    congrArg Prod.fst (hget i)
  have hweight (i : Task (scheduleInstance xs)) : weight (scheduleInstance xs) i = p i :=
    congrArg Prod.snd (hget i)
  have htotal : (∑ i, p i) = 2 * xs.sum := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Equiv.sum_comp e xs.get, ← List.sum_ofFn, List.ofFn_eq_map, List.map_get_finRange]
  have hq : (∑ i, p i ^ 2) = 4 * (xs.map (· ^ 2)).sum := by
    simp only [p, mul_pow, show (2 : ℕ) ^ 2 = 4 by decide, ← Finset.mul_sum]
    congr 1
    rw [Equiv.sum_comp e (fun i => xs.get i ^ 2), ← List.sum_ofFn, List.ofFn_eq_map]
    change ((List.finRange xs.length).map ((· ^ 2) ∘ xs.get)).sum = _
    rw [← List.map_map, List.map_get_finRange]
  have hxs : 0 < xs.sum := by
    have := hpos a (by simp)
    change 0 < a + as.sum
    omega
  have hk : 2 * (scheduleInstance xs).2.2 = 2 * xs.sum ^ 2 + ∑ i, p i ^ 2 := by
    change 2 * max 1 (xs.sum ^ 2 + 2 * (xs.map (· ^ 2)).sum) = _
    have hsq := Nat.pow_pos hxs (n := 2)
    rw [max_eq_right (by omega), hq]
    omega
  have hpp (i : Task (scheduleInstance xs)) : 0 < p i :=
    Nat.mul_pos (by decide) (hpos _ (List.get_mem _ _))
  simp only [SchedulingToMinimizeWeightedCompletionTimeFeasible, running, weightedCompletionTime,
    hlen, hweight]
  change (∃ t : Task (scheduleInstance xs) → ℕ,
    (∀ v, (Finset.univ.filter fun i => t i ≤ v ∧ v < t i + p i).card ≤ 2) ∧
      (∑ i, (t i + p i) * p i) ≤ (scheduleInstance xs).2.2) ↔ _
  rw [balanced_iff p hpp xs.sum _ htotal hk, partition_iff_finset]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.toEmbedding, ?_⟩
    simp only [Finset.sum_map, Equiv.toEmbedding_apply, p, ← Finset.mul_sum] at hs ⊢
    omega
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.symm.toEmbedding, ?_⟩
    simp only [Finset.sum_map, Equiv.toEmbedding_apply, p, e.apply_symm_apply, ← Finset.mul_sum]
    omega

open BitstringEncoding ComplexityTheory Computability Function
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding (decode_list_nat blocks_decode_sound)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyConst (c : Bits) : IsPolyTime fun _ : Bits => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : Bits))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (hc : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[3 * x.length + 1] x) := by
  have h (x : Bits) : (bitEncode (f x)).length ≤ (bitEncode x).length + 3 * c := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hc x
    omega
  simpa only [length_bitEncode_bits] using IsPolyTime.iterate hf (3 * c) h

private def reverseStep (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (firstFrame s).headD false :: afterFrame s

private theorem reverseStep_poly : IsPolyTime reverseStep := by
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail)
      (polyAppend ((polyHead polyFirstFrame).comp isPolyTime_singleton) polyAfterFrame))

private theorem reverseStep_length (s : Bits) : (reverseStep s).length ≤ s.length + 2 := by
  have h := length_frames s
  unfold reverseStep
  split
  · omega
  · simp only [List.length_append, length_delimit, List.length_cons]
    have ht : (firstFrame s).tail.length ≤ (firstFrame s).length := by simp
    omega

private theorem reverseStep_iter (n : ℕ) (r a : Bits) (h : r.length ≤ n) :
    reverseStep^[n] (delimit r ++ a) = delimit [] ++ (r.reverse ++ a) := by
  induction n generalizing r a with
  | zero =>
    cases r <;> simp_all
  | succ n ih =>
    cases r with
    | nil =>
      simp only [iterate_succ_apply, reverseStep, firstFrame_delimit, List.isEmpty_nil, ite_true]
      simpa using ih [] a (by simp)
    | cons b r =>
      rw [iterate_succ_apply]
      simp only [reverseStep, firstFrame_delimit, List.isEmpty_cons, Bool.false_eq_true,
        ite_false, List.tail_cons, List.headD_cons, afterFrame_delimit]
      rw [ih r (b :: a) (by simp at h; omega)]
      simp [List.reverse_cons, List.append_assoc]

private theorem reverse_poly : IsPolyTime (List.reverse : Bits → Bits) := by
  have h := ((polyId.comp polyDelimit).comp (polyIter reverseStep_poly 2 reverseStep_length)).comp
    polyAfterFrame
  have he (x : Bits) :
      afterFrame (reverseStep^[3 * (delimit x).length + 1] (delimit x)) = x.reverse := by
    have hi := reverseStep_iter (3 * (delimit x).length + 1) x [] (by simp; omega)
    simp only [List.append_nil] at hi
    rw [hi, afterFrame_delimit]
  simpa only [Function.comp_def, id, he] using h

private def sumBits (r : Bits) : Bits := field true false (Partition.reduceToSubsetSum r)

private theorem sumBits_poly : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem sumBits_spec (ps : List Bits) :
    sumBits (ps.map delimit).flatten = encodeNat (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, Partition.reduceToSubsetSum, h]
  simp [encodeSS, field_delimit]

private def addBits (p q : Bits) : Bits := sumBits (delimit p ++ delimit q)

private theorem addBits_poly {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => addBits (f x) (g x)) :=
  (polyPack hf (hg.comp polyDelimit)).comp sumBits_poly

private theorem addBits_spec (p q : Bits) :
    addBits p q = encodeNat (decodeNat p + decodeNat q) := by
  simpa [addBits, List.append_assoc] using sumBits_spec [p, q]

private def doubleBits (p : Bits) : Bits := if p.isEmpty then [] else false :: p

private theorem doubleBits_poly : IsPolyTime doubleBits :=
  polyIte polyIsEmpty (polyConst []) (polyAppend (polyConst [false]) polyId)

private theorem doubleBits_spec (a : ℕ) : doubleBits (encodeNat a) = encodeNat (2 * a) := by
  by_cases h : a = 0
  · subst a
    rfl
  have hne : encodeNat a ≠ [] := by
    intro he
    have hd := decode_encodeNat a
    rw [he] at hd
    exact h hd.symm
  rw [Emit3.encodeNat_bit0 _ (Nat.pos_of_ne_zero h)]
  simp [doubleBits, List.isEmpty_eq_false_iff.mpr hne]

private theorem size_bound {a b k : ℕ} (h : a < 2 ^ k) (hb : b < 2 ^ k) :
    (encodeNat (a + b)).length ≤ k + 1 := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le]
  rw [pow_succ]
  omega

private def mulState (r p a : Bits) : Bits := delimit r ++ (delimit p ++ a)

-- Accumulate the product from the most significant bit. The guard also bounds growth
-- on arbitrary bitstrings, as required by the iteration lemma.
private def mulStep (s : Bits) : Bits :=
  let r := firstFrame s
  let p := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  let twice := doubleBits (normalizeNat a)
  if r.isEmpty || decide (decodeNat a < decodeNat p) then s
  else mulState r.tail p (if r.headD false then addBits twice p else twice)

private theorem mulStep_poly : IsPolyTime mulStep := by
  have hp := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hd := (ha.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp doubleBits_poly
  have hg := IsPolyTime.combine Bool.or (polyFirstFrame.comp polyIsEmpty) (polyNatLt ha hp)
  exact polyIte hg polyId (polyPack (polyFirstFrame.comp polyTail) (polyPack hp
      (polyIte (polyHead polyFirstFrame) (addBits_poly hd hp) hd)))

private theorem mulStep_length (s : Bits) : (mulStep s).length ≤ s.length + 5 := by
  let r := firstFrame s
  let p := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  change (if r.isEmpty || decide (decodeNat a < decodeNat p) then s else
    mulState r.tail p (if r.headD false then addBits (doubleBits (normalizeNat a)) p
      else doubleBits (normalizeNat a))).length ≤ _
  split
  · omega
  rename_i hg
  have he : decodeNat p ≤ decodeNat a := by
    by_contra! hn
    simp [hn] at hg
  have hlen : (decodeNat a).size ≤ a.length + 1 := by
    simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
      length_normalizeNat_le a
  have ha : decodeNat a < 2 ^ (a.length + 1) := Nat.size_le.mp hlen
  have hpow : decodeNat a < 2 ^ (a.length + 2) := by
    rw [show a.length + 2 = a.length + 1 + 1 by omega, pow_succ]
    omega
  have hdouble : 2 * decodeNat a < 2 ^ (a.length + 2) := by
    rw [show a.length + 2 = a.length + 1 + 1 by omega, pow_succ]
    omega
  have htail : r.tail.length ≤ r.length := by simp
  change 2 * r.length + (afterFrame s).length ≤ s.length at h₁
  change 2 * p.length + a.length ≤ (afterFrame s).length at h₂
  rw [normalizeNat_eq_encode_decode, doubleBits_spec]
  simp only [mulState, List.length_append, length_delimit]
  split
  · rw [addBits_spec, decode_encodeNat]
    have := size_bound hdouble (he.trans_lt hpow)
    omega
  · have := Nat.size_le.mpr hdouble
    rw [BinaryNatEncoding.length_encodeNat]
    omega

private theorem mulStep_iter (n : ℕ) (r : Bits) (a k : ℕ)
    (hn : r.length ≤ n) (hk : 1 ≤ k) :
    mulStep^[n] (mulState r (encodeNat a) (encodeNat (a * k))) =
      mulState [] (encodeNat a)
        (encodeNat (a * (2 ^ r.length * k + TM2Recursive.bitsVal r.reverse))) := by
  induction n generalizing r k with
  | zero =>
    cases r with
    | nil => simp
    | cons b r => simp at hn
  | succ n ih =>
    rw [iterate_succ_apply]
    cases r with
    | nil =>
      simp only [mulStep, mulState, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.true_or, ite_true]
      simpa [mulState] using ih [] k (by simp) hk
    | cons b r =>
      have hak : a ≤ a * k := by simpa using Nat.mul_le_mul_left a hk
      have hr : r.length ≤ n := by simp at hn; omega
      have hstep : mulStep (mulState (b :: r) (encodeNat a) (encodeNat (a * k))) =
          mulState r (encodeNat a) (encodeNat (a * (2 * k + b.toNat))) := by
        cases b <;> simp [mulStep, mulState, Nat.not_lt.mpr hak, doubleBits_spec,
          addBits_spec, decode_encodeNat, Nat.mul_add, mul_left_comm 2 a]
      rw [hstep, ih r (2 * k + b.toNat) hr (by omega)]
      congr 2
      simp only [List.length_cons, pow_succ, List.reverse_cons, EmitSS.bitsVal_append,
        List.length_reverse, EmitSS.bitsVal_cons, EmitSS.bitsVal_nil, mul_zero, add_zero]
      ring

private def squareInit (p : Bits) : Bits := mulState p.reverse.tail p p

private def squareNat (p : Bits) : Bits :=
  let s := squareInit p
  afterFrame (afterFrame (mulStep^[3 * s.length + 1] s))

private theorem squareNat_poly : IsPolyTime squareNat := by
  exact ((polyPack (reverse_poly.comp polyTail) (polyPack polyId polyId)).comp
    (polyIter mulStep_poly 5 mulStep_length)).comp (polyAfterFrame.comp polyAfterFrame)

private theorem squareNat_spec (a : ℕ) : squareNat (encodeNat a) = encodeNat (a ^ 2) := by
  cases h : (encodeNat a).reverse with
  | nil =>
    have hzero : a = 0 := by
      have he : encodeNat a = [] := by simpa using h
      simpa [he, show decodeNat [] = 0 from rfl] using (decode_encodeNat a).symm
    subst a
    rfl
  | cons b r =>
    have hb : b = true := by
      have hl := EmitSS.encodeNat_getLast a
      rw [← List.head?_reverse, h] at hl
      cases b <;> simp_all
    subst b
    have ha : a = 2 ^ r.length + TM2Recursive.bitsVal r.reverse := by
      have hv := TM2Recursive.bitsVal_encodeNat a
      have he := congrArg List.reverse h
      simp only [List.reverse_reverse, List.reverse_cons] at he
      rw [he, EmitSS.bitsVal_append] at hv
      simpa [EmitSS.bitsVal_cons, add_comm] using hv.symm
    simp only [squareNat, squareInit, h, List.tail_cons]
    have hr : r.length ≤ 3 * (mulState r (encodeNat a) (encodeNat a)).length + 1 := by
      simp [mulState]
      omega
    have hi := mulStep_iter (3 * (mulState r (encodeNat a) (encodeNat a)).length + 1)
      r a 1 hr (by decide)
    simp only [mul_one] at hi
    rw [hi]
    simp only [mulState, afterFrame_delimit]
    congr 1
    rw [← ha, pow_two]

private def squareBits (p : Bits) : Bits := squareNat (normalizeNat p)

private theorem squareBits_poly : IsPolyTime squareBits :=
  FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp squareNat_poly

private theorem squareBits_spec (p : Bits) :
    squareBits p = encodeNat (decodeNat p ^ 2) := by
  rw [squareBits, normalizeNat_eq_encode_decode, squareNat_spec]

private theorem firstFrame_bare (p : Bits) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem doubleBits_length (p : Bits) : (doubleBits p).length ≤ p.length + 1 := by
  cases p <;> simp [doubleBits]

private def jobBits (p : Bits) : Bits :=
  let q := doubleBits (normalizeNat p)
  if q.isEmpty then [] else delimit (delimit q ++ q)

private theorem jobBits_poly : IsPolyTime jobBits := by
  have h := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp doubleBits_poly
  exact polyIte (h.comp polyIsEmpty) (polyConst []) ((polyPack h h).comp polyDelimit)

private theorem jobBits_length (p : Bits) : (jobBits p).length ≤ 6 * p.length + 15 := by
  have h := length_normalizeNat_le p
  have hd := doubleBits_length (normalizeNat p)
  dsimp only [jobBits]
  split
  · simp
  · simp only [length_delimit, List.length_append]
    omega

private theorem jobBits_spec (p : Bits) :
    jobBits p = bitEncode ((positiveEntries [decodeNat p]).map fun a => (2 * a, 2 * a)) := by
  rw [jobBits, normalizeNat_eq_encode_decode, doubleBits_spec]
  by_cases h : decodeNat p = 0
  · simp [h, positiveEntries]
    rfl
  · have hn : encodeNat (2 * decodeNat p) ≠ [] := by
      intro he
      have hd := decode_encodeNat (2 * decodeNat p)
      rw [he] at hd
      change 0 = 2 * decodeNat p at hd
      omega
    have hfilter : positiveEntries [decodeNat p] = [decodeNat p] := by
      simp [positiveEntries, h]
    rw [hfilter, ite_eq_right (by simpa using hn)]
    change _ = delimit (delimit (encodeNat (2 * decodeNat p)) ++ encodeNat (2 * decodeNat p)) ++ []
    rw [List.append_nil]

private theorem jobsBits_spec (ps : List Bits) :
    (ps.map jobBits).flatten =
      bitEncode ((positiveEntries (ps.map decodeNat)).map fun a => (2 * a, 2 * a)) := by
  have hencode (l r : List (ℕ × ℕ)) : bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
    change (((l ++ r).map bitEncode).map delimit).flatten = _
    rw [List.map_append, List.map_append, List.flatten_append]
    rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, jobBits_spec p, ih]
    rw [← hencode]
    congr 1
    by_cases h : decodeNat p = 0 <;> simp [positiveEntries, h]

private def tripleFrame (r : Bits) : Bits := delimit (delimit (delimit r))

private theorem tripleFrame_poly : IsPolyTime tripleFrame :=
  (polyDelimit.comp polyDelimit).comp polyDelimit

-- The three framing layers on the remaining input account for the emitted job
-- and the growth of the sum of squares when each payload is consumed.
private def buildState (remaining squares jobs : Bits) : Bits :=
  tripleFrame remaining ++ (delimit squares ++ jobs)

private def remainingBits (s : Bits) : Bits := firstFrame (firstFrame (firstFrame s))

private def buildStep (s : Bits) : Bits :=
  let r := remainingBits s
  let a := firstFrame (afterFrame s)
  let j := afterFrame (afterFrame s)
  if r.isEmpty then s
  else buildState (afterFrame r) (addBits a (squareBits (firstFrame r)))
    (j ++ jobBits (firstFrame r))

private theorem buildStep_poly : IsPolyTime buildStep := by
  have hr := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have ha := polyAfterFrame.comp polyFirstFrame
  have hj := polyAfterFrame.comp polyAfterFrame
  have hp := hr.comp polyFirstFrame
  exact polyIte (hr.comp polyIsEmpty) polyId
    (polyAppend ((hr.comp polyAfterFrame).comp tripleFrame_poly)
      (polyPack (addBits_poly ha (hp.comp squareBits_poly)) (polyAppend hj (hp.comp jobBits_poly))))

private theorem squareBits_length (p : Bits) : (squareBits p).length ≤ 2 * p.length + 2 := by
  have h := length_normalizeNat_le p
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at h
  rw [squareBits_spec, BinaryNatEncoding.length_encodeNat]
  apply Nat.size_le.mpr
  have hn : decodeNat p < 2 ^ (p.length + 1) := Nat.size_le.mp h
  rw [show 2 * p.length + 2 = (p.length + 1) * 2 by omega, pow_mul]
  exact Nat.pow_lt_pow_left hn (by decide)

private theorem addBits_length (p q : Bits) :
    (addBits p q).length ≤ p.length + q.length + 3 := by
  have hp := length_normalizeNat_le p
  have hq := length_normalizeNat_le q
  rw [normalizeNat_eq_encode_decode] at hp hq
  rw [addBits_spec]
  have h := SSVerify.length_addB false (encodeNat (decodeNat p)) (encodeNat (decodeNat q))
  rw [SSVerify.addB_encodeNat] at h
  simp only [Bool.toNat_false, Nat.add_zero] at h
  omega

private theorem buildStep_length (s : Bits) : (buildStep s).length ≤ s.length + 33 := by
  have h₀ := length_frames s
  have h₁ := length_frames (firstFrame s)
  have h₂ := length_frames (firstFrame (firstFrame s))
  have h₃ := length_frames (remainingBits s)
  have h₄ := length_frames (afterFrame s)
  have hs := squareBits_length (firstFrame (remainingBits s))
  have hj := jobBits_length (firstFrame (remainingBits s))
  have ha := addBits_length (firstFrame (afterFrame s)) (squareBits (firstFrame (remainingBits s)))
  change 2 * (remainingBits s).length + _ ≤ _ at h₂
  dsimp only [buildStep]
  split
  · omega
  · simp only [buildState, tripleFrame, List.length_append, length_delimit]
    omega

private theorem buildStep_iter (n : ℕ) (ps : List Bits) (a : ℕ) (j : Bits) (hn : ps.length ≤ n) :
    buildStep^[n] (buildState ((ps.map delimit).flatten) (encodeNat a) j) =
      buildState [] (encodeNat (a + (ps.map fun p => decodeNat p ^ 2).sum))
        (j ++ (ps.map jobBits).flatten) := by
  induction n generalizing ps a j with
  | zero =>
    cases ps with
    | nil => simp
    | cons p ps => simp at hn
  | succ n ih =>
    rw [iterate_succ_apply]
    cases ps with
    | nil =>
      simpa [buildStep, buildState, remainingBits, tripleFrame, firstFrame_bare] using
        ih [] a j (by simp)
    | cons p ps =>
      have hp : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
        cases p <;> rfl
      have hstep :
          buildStep (buildState (((p :: ps).map delimit).flatten) (encodeNat a) j) =
            buildState ((ps.map delimit).flatten) (encodeNat (a + decodeNat p ^ 2))
              (j ++ jobBits p) := by
        simp [buildStep, buildState, remainingBits, tripleFrame, firstFrame_bare, hp,
          addBits_spec, squareBits_spec, decode_encodeNat]
      rw [hstep, ih ps _ _ (by simp at hn; omega)]
      simp [Nat.add_assoc, List.append_assoc]

private def buildResult (r : Bits) : Bits :=
  let s := buildState r [] []
  afterFrame (buildStep^[3 * s.length + 1] s)

private theorem buildResult_poly : IsPolyTime buildResult := by
  unfold buildResult
  simp only [buildState, List.append_nil]
  exact ((polyAppend tripleFrame_poly (polyConst (delimit []))).comp
    (polyIter buildStep_poly 33 buildStep_length)).comp polyAfterFrame

private def boundBits (r : Bits) : Bits :=
  addBits (squareNat (sumBits r)) (doubleBits (firstFrame (buildResult r)))

private theorem boundBits_poly : IsPolyTime boundBits :=
  addBits_poly (sumBits_poly.comp squareNat_poly)
    ((buildResult_poly.comp polyFirstFrame).comp doubleBits_poly)

private def convert (r : Bits) : Bits :=
  delimit (encodeNat 2) ++ (delimit (afterFrame (buildResult r)) ++
    if (boundBits r).isEmpty then [true] else boundBits r)

private theorem convert_poly : IsPolyTime convert :=
  polyAppend (polyConst _) (polyPack (buildResult_poly.comp polyAfterFrame)
    (polyIte (boundBits_poly.comp polyIsEmpty) (polyConst [true]) boundBits_poly))

private theorem encode_max_one (n : ℕ) :
    (if (encodeNat n).isEmpty then [true] else encodeNat n) = encodeNat (max 1 n) := by
  by_cases h : n = 0
  · subst n
    rfl
  have hn : encodeNat n ≠ [] := by
    intro he
    have hd := decode_encodeNat n
    rw [he] at hd
    exact h hd.symm
  rw [max_eq_right (Nat.pos_of_ne_zero h)]
  simp [List.isEmpty_eq_false_iff.mpr hn]

private theorem positiveEntries_sq (as : List ℕ) :
    ((positiveEntries as).map (· ^ 2)).sum = (as.map (· ^ 2)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold positiveEntries at ih
    by_cases h : a = 0 <;> simp [positiveEntries, h, ih]

private theorem encodePair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem convert_spec (ps : List Bits) :
    convert ((ps.map delimit).flatten) =
      bitEncode (scheduleInstance (positiveEntries (ps.map decodeNat))) := by
  let r := (ps.map delimit).flatten
  let q := (ps.map fun p => decodeNat p ^ 2).sum
  have hr : ps.length ≤ 3 * (buildState r [] []).length + 1 := by
    have := length_le_length_flatten_delimit ps
    simp only [r, buildState, tripleFrame, List.length_append, length_delimit, List.length_nil]
    omega
  have h := buildStep_iter _ ps 0 [] hr
  simp only [Nat.zero_add, List.nil_append, show encodeNat 0 = [] from rfl] at h
  have hb : buildResult r = delimit (encodeNat q) ++ (ps.map jobBits).flatten := by
    unfold buildResult
    change afterFrame (buildStep^[3 * (buildState r [] []).length + 1] (buildState r [] [])) = _
    rw [h]
    simp [buildState, tripleFrame, q]
  unfold convert boundBits
  change (delimit (encodeNat 2) ++ (delimit (afterFrame (buildResult r)) ++ _)) = _
  rw [hb, afterFrame_delimit, firstFrame_delimit, jobsBits_spec]
  rw [sumBits_spec, squareNat_spec, doubleBits_spec, addBits_spec,
    decode_encodeNat, decode_encodeNat, encode_max_one]
  rw [← positiveEntries_sum (ps.map decodeNat)]
  have hq : q = ((positiveEntries (ps.map decodeNat)).map (· ^ 2)).sum := by
    simp only [positiveEntries_sq, q, List.map_map, Function.comp_def]
  rw [hq, scheduleInstance, encodePair, encodePair]
  simp only [BinaryNatEncoding.bitEncode_nat]

private def reducePartition (r : Bits) : Bits :=
  if (undelimitBlocks r).isSome then convert r else []

private theorem reducePartition_poly : IsPolyTime reducePartition :=
  polyIte polyUndelimitBlocksIsSome convert_poly (polyConst [])

private theorem reducePartition_correct (r : Bits) :
    Partition.partitionDec r = twoProcessorWeightedCompletionTimeDec (reducePartition r) := by
  classical
  cases h : undelimitBlocks r with
  | none =>
    simp only [Partition.partitionDec, decode_list_nat, h, Option.map_none,
      reducePartition, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some ps =>
    have hr := blocks_decode_sound h
    have hp : ∀ a ∈ positiveEntries (ps.map decodeNat), 0 < a := by
      intro a ha
      have := (List.mem_filter.mp ha).2
      simpa [bne_iff_ne, Nat.pos_iff_ne_zero] using this
    simp only [Partition.partitionDec, decode_list_nat, h, Option.map_some, reducePartition,
      Option.isSome_some, ite_true]
    rw [hr, convert_spec]
    simp only [twoProcessorWeightedCompletionTimeDec, bitDecode_bitEncode,
      scheduleInstance_correct _ hp, positiveEntries_partition]

end Helpers

/-- **SAT reduces to TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bruno, Coffman and Sethi (1974), with a simpler proof by
Lenstra, Rinnooy Kan and Brucker (1977), as recorded in Lawler, *Elements of Scheduling*, §7.3 and
its historical notes. -/
public theorem satDec_polyManyOneRed_twoProcessorWeightedCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorWeightedCompletionTimeDec := by
  have hsat := Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact (Partition.partition_npComplete.2 _ hsat).trans
    ⟨reducePartition, reducePartition_poly, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime
