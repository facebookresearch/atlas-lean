/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalLateWorkDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to single-machine total late work

The decision problem uses binary-encoded processing times, due dates and late-work bounds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def jobs (b : ℕ) (as : List ℕ) : TotalLateWorkInstance :=
  ((b + 1, b + (b + 1)) :: as.map (fun a => (a, b)), b)

private def gadget (q : ℕ × List ℕ) : TotalLateWorkInstance :=
  jobs q.1 (q.2.filter (· != 0))

private theorem capacity {n : ℕ} {p σ : Fin (n + 1) → ℕ}
    (hσ : IsOneProcessorSchedule p σ) (b : ℕ) :
    ∑ j : Fin n, (min (σ j.succ + p j.succ) b - σ j.succ) ≤ b := by
  let slots (j : Fin n) := Finset.Ico (σ j.succ) (min (σ j.succ + p j.succ) b)
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint slots := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨hi, hi'⟩ := Finset.mem_Ico.mp ht
    obtain ⟨hj, hj'⟩ := Finset.mem_Ico.mp ht'
    rcases lt_or_gt_of_ne (hσ.1.ne (Fin.succ_injective _ |>.ne hij)) with h | h
    · exact (not_lt_of_ge ((hσ.2 _ _ h).trans hj)) (hi'.trans_le (min_le_left _ _))
    · exact (not_lt_of_ge ((hσ.2 _ _ h).trans hi)) (hj'.trans_le (min_le_left _ _))
  have hsub : Finset.univ.biUnion slots ⊆ Finset.range b := by
    intro t ht
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (min_le_right _ _))
  simpa [Finset.card_biUnion hd, slots] using Finset.card_le_card hsub

private theorem select {n b : ℕ} {p σ : Fin (n + 1) → ℕ}
    (hp : p 0 = b + 1) (hσ : IsOneProcessorSchedule p σ)
    (htotal : ∑ j : Fin n, p j.succ = 2 * b)
    (hc : min (p 0) (σ 0 + p 0 - (b + (b + 1))) +
      ∑ j : Fin n, min (p j.succ) (σ j.succ + p j.succ - b) ≤ b) :
    ∃ E : Finset (Fin n), ∑ j ∈ E, p j.succ = b := by
  let early (j : Fin n) := min (σ j.succ + p j.succ) b - σ j.succ
  let late (j : Fin n) := min (p j.succ) (σ j.succ + p j.succ - b)
  have he : ∑ j, early j ≤ b := capacity hσ b
  have hsum : ∑ j, early j + ∑ j, late j = 2 * b := by
    rw [← Finset.sum_add_distrib, ← htotal]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [early, late]
    omega
  change _ + ∑ j, late j ≤ b at hc
  have hanchor : σ 0 ≤ b := by omega
  let E : Finset (Fin n) := Finset.univ.filter (fun j => σ j.succ < σ 0)
  have hE (j : Fin n) : early j = if σ j.succ < σ 0 then p j.succ else 0 := by
    by_cases hj : σ j.succ < σ 0
    · have h := (hσ.2 _ _ hj).trans hanchor
      simp [early, hj, min_eq_left h]
    · have hne : σ j.succ ≠ σ 0 := hσ.1.ne (Fin.succ_ne_zero j)
      have h := hσ.2 _ _ (show σ 0 < σ j.succ by omega)
      have hjb : b ≤ σ j.succ := by omega
      simp [early, hj, Nat.sub_eq_zero_of_le ((min_le_right _ _).trans hjb)]
  have hE' : ∑ j, early j = ∑ j ∈ E, p j.succ := by
    simp only [hE, E, Finset.sum_filter]
  exact ⟨E, by omega⟩

private theorem arrange {n b : ℕ} {p : Fin (n + 1) → ℕ}
    (hpos : ∀ i, 0 < p i) (E : Finset (Fin n))
    (hE : ∑ j ∈ E, p j.succ = b) :
    ∃ σ : Fin (n + 1) → ℕ, IsOneProcessorSchedule p σ ∧ σ 0 = b ∧
      (∀ j ∈ E, σ j.succ + p j.succ ≤ b) := by
  let elapsed (A : Finset (Fin n)) (i : Fin n) := ∑ j ∈ A with j < i, p j.succ
  have bound (A B : Finset (Fin n)) (i : Fin n) (hi : i ∈ A)
      (h : ∀ j ∈ A, j ≤ i → j ∈ B) : elapsed A i + p i.succ ≤ ∑ j ∈ B, p j.succ := by
    unfold elapsed
    rw [add_comm, ← Finset.sum_insert (f := fun j : Fin n => p j.succ)
      (by simp : i ∉ A.filter (· < i))]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h _ hi le_rfl
    · exact h _ (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.le
  have sep (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : i < j) :
      elapsed A i + p i.succ ≤ elapsed A j :=
    bound A _ i hi fun k hk hki => Finset.mem_filter.mpr ⟨hk, hki.trans_lt hj⟩
  let σ : Fin (n + 1) → ℕ := Fin.cases b
    (fun j => if j ∈ E then elapsed E j else b + p 0 + elapsed Eᶜ j)
  have he (j : Fin n) (hj : j ∈ E) : σ j.succ + p j.succ ≤ b := by
    simpa [σ, hj, hE] using bound E E j hj (fun _ hk _ => hk)
  have hl (j : Fin n) (hj : j ∉ E) : b + p 0 ≤ σ j.succ := by simp [σ, hj]
  have order : ∀ i j, i ≠ j → σ i + p i ≤ σ j ∨ σ j + p j ≤ σ i := by
    refine Fin.cases (fun j h => ?_) (fun i => Fin.cases (fun h => ?_) (fun j h => ?_))
    · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j h
      by_cases hj : j ∈ E
      · exact Or.inr (he j hj)
      · exact Or.inl (hl j hj)
    · by_cases hi : i ∈ E
      · exact Or.inl (he i hi)
      · exact Or.inr (hl i hi)
    · have hij : i ≠ j := fun e => h (congrArg Fin.succ e)
      by_cases hi : i ∈ E <;> by_cases hj : j ∈ E
      · simpa [σ, hi, hj] using (lt_or_gt_of_ne hij).imp (sep E i j hi) (sep E j i hj)
      · exact Or.inl ((he i hi).trans ((Nat.le_add_right _ _).trans (hl j hj)))
      · exact Or.inr ((he j hj).trans ((Nat.le_add_right _ _).trans (hl i hi)))
      · simp only [σ, Fin.cases_succ, ite_eq_right hi, ite_eq_right hj]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · left
          have := sep Eᶜ i j (Finset.mem_compl.mpr hi) hlt
          omega
        · right
          have := sep Eᶜ j i (Finset.mem_compl.mpr hj) hlt
          omega
  refine ⟨σ, ⟨?_, ?_⟩, rfl, he⟩
  · intro i j h
    by_contra hn
    rcases order i j hn with hle | hle
    · have := hpos i
      omega
    · have := hpos j
      omega
  · intro j i h
    rcases order i j (ne_of_apply_ne σ h.ne) with hle | hle
    · exact hle
    · omega

private theorem feasible_jobs (as : List ℕ) (b : ℕ) (hp : ∀ a ∈ as, 0 < a)
    (hsum : as.sum = 2 * b) :
    TotalLateWorkFeasible (jobs b as) ↔ ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  classical
  let rows := as.map (fun a => (a, b))
  let p : Fin (rows.length + 1) → ℕ := processingTime (jobs b as)
  have h0 : p 0 = b + 1 := rfl
  have hget (j : Fin rows.length) : p j.succ = (rows.get j).1 := rfl
  have hd0 : dueDate (jobs b as) (0 : Fin (rows.length + 1)) = b + (b + 1) := rfl
  have hd (j : Fin rows.length) : dueDate (jobs b as) j.succ = b := by
    change (rows.get j).2 = b
    obtain ⟨a, _, he⟩ := List.mem_map.mp (rows.get_mem j)
    rw [← he]
  have hsum' : ∑ j : Fin rows.length, p j.succ = 2 * b := by
    simp only [hget, List.get_eq_getElem]
    rw [Fin.sum_univ_fun_getElem rows Prod.fst]
    simpa [rows, List.map_map, Function.comp_def] using hsum
  have hlist : (List.finRange rows.length).map (fun j => p j.succ) = as := by
    change (List.finRange rows.length).map (Prod.fst ∘ rows.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [rows, List.map_map, Function.comp_def]
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange rows.length)
    (fun j => p j.succ) b
  rw [hlist] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [hsub]
  constructor
  · rintro ⟨σ, hσ, hc⟩
    apply select h0 hσ hsum'
    change (∑ j : Fin (rows.length + 1), lateWork (jobs b as) j (σ j + p j)) ≤ b at hc
    simpa only [Fin.sum_univ_succ, lateWork, hd0, hd] using hc
  · rintro ⟨E, hE⟩
    have hall : ∀ i, 0 < p i := by
      refine Fin.cases (by rw [h0]; omega) (fun j => ?_)
      rw [hget]
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (rows.get_mem j)
      rw [← he]
      exact hp a ha
    obtain ⟨σ, hσ, hσ0, he⟩ := arrange hall E hE
    refine ⟨σ, hσ, ?_⟩
    have cost0 : lateWork (jobs b as) (0 : Fin (rows.length + 1)) (σ 0 + p 0) = 0 := by
      change min (p 0) (σ 0 + p 0 - dueDate (jobs b as) (0 : Fin (rows.length + 1))) = 0
      simp [h0, hσ0, hd0]
    change (∑ j : Fin (rows.length + 1), lateWork (jobs b as) j (σ j + p j)) ≤ b
    rw [Fin.sum_univ_succ, cost0, zero_add]
    have hcomp : ∑ j ∈ Eᶜ, p j.succ = b := by
      have := Finset.sum_add_sum_compl E (fun j => p j.succ)
      omega
    calc
      _ ≤ ∑ j, if j ∈ Eᶜ then p j.succ else 0 := by
        apply Finset.sum_le_sum
        intro j _
        change min (p j.succ) (σ j.succ + p j.succ - dueDate (jobs b as) j.succ) ≤ _
        by_cases hj : j ∈ E
        · simp [hd, Nat.sub_eq_zero_of_le (he j hj), hj]
        · simp [hj]
      _ = ∑ j ∈ Eᶜ, p j.succ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = b := hcomp

private theorem feasible_gadget (q : ℕ × List ℕ) (hsum : q.2.sum = 2 * q.1) :
    TotalLateWorkFeasible (gadget q) ↔ ∃ s : List ℕ, s.Sublist q.2 ∧ s.sum = q.1 := by
  change TotalLateWorkFeasible (jobs q.1 (q.2.filter (· != 0))) ↔ _
  rw [feasible_jobs _ _ (fun a ha => Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp ha).2))
    ((List.sum_filter_bne_zero _).trans hsum)]
  constructor
  · rintro ⟨s, hs, hsum'⟩
    exact ⟨s, hs.trans List.filter_sublist, hsum'⟩
  · rintro ⟨s, hs, hsum'⟩
    exact ⟨_, hs.filter (· != 0), (List.sum_filter_bne_zero s).trans hsum'⟩

private theorem polyGadget : PolyRaw gadget := by
  let Q := ℕ × List ℕ
  have hb : PolyRaw (fun q : Q => q.1) := PolyRaw.fst
  have ha : PolyRaw (fun q : Q => q.1 + 1) := hb.comp PolyRaw.succ
  have hd : PolyRaw (fun q : Q => q.1 + (q.1 + 1)) :=
    (hb.pair ha).comp BinaryNatArith.natAdd_raw
  have hv : PolyRaw (fun q : Q × ℕ => (q.2, q.1.1)) :=
    PolyRaw.snd.pair (PolyRaw.fst.comp hb)
  have he : PolyRaw (fun q : Q × ℕ => decide (q.2 = 0)) :=
    (PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have hmap : PolyRaw (fun q : Q => (q.2.filter (· != 0)).map (fun a => (a, q.1))) := by
    refine (PolyRaw.listFlatMap (f := fun (q : Q) a => if a = 0 then [] else [(a, q.1)])
      PolyRaw.snd ((he.ite PolyRaw.nil hv.singleton).congr fun q => by simp)).congr ?_
    rintro ⟨b, as⟩
    change (as.flatMap fun a => if a = 0 then [] else [(a, b)]) = _
    induction as with
    | nil => rfl
    | cons a as ih => by_cases h : a = 0 <;> simp [List.flatMap_cons, h, ih]
  exact ((ha.pair hd).cons hmap).pair hb

private def reduce (x : List Bool) : List Bool :=
  match bitDecode (α := List ℕ) x with
  | none => []
  | some as => bitEncode (gadget (as.sum, as.map (· * 2)))

private theorem polyReduce : IsPolyTime reduce := by
  obtain ⟨f, hf, h⟩ := polyGadget
  have hr := polyIte (polyDecodable_list polyDecodable_nat _ polyId)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) (polyConst [])
  convert hr using 2 with x
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [reduce, hx]
  | some as =>
    simp only [reduce, hx, Option.isSome_some, ↓reduceIte, Function.comp_apply,
      Partition.reduceToSubsetSum, ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
    exact (h (as.sum, as.map (· * 2))).symm

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = totalLateWorkDec (reduce x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none => simp [Partition.partitionDec, totalLateWorkDec, reduce, hx]; rfl
  | some as =>
    have hs : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, hx, decide_eq_true_eq, reduce, totalLateWorkDec,
      bitDecode_bitEncode, Partition.feasible_iff_doubled_sublist,
      feasible_gadget (as.sum, as.map (· * 2)) hs]

/-- **SAT reduces to SINGLE-MACHINE TOTAL LATE WORK.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Potts and Van Wassenhove (1992). -/
public theorem satDec_polyManyOneRed_totalLateWork :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalLateWorkDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
