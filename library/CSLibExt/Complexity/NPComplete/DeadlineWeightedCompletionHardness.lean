/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Group.List.Basic
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to sequencing to minimize weighted completion time with deadlines

The target language uses binary positive processing times, weights, deadlines and budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

open Finset SequencingToMinimizeWeightedTardiness
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Instance := SequencingToMinimizeWeightedTardinessInstance
private abbrev Input := ℕ × List ℕ
private abbrev Bits := List Bool

private def slack (t : ℕ) := (2 * t + 1) * (2 * t + 1)

private def span (t : ℕ) := slack t + 1

private def budget (t : ℕ) := span t * (t + 1) + slack t

private def item (t a : ℕ) : ℕ × ℕ × ℕ := (a, a, 2 * t + span t)

private def separator (t : ℕ) : ℕ × ℕ × ℕ := (span t, 1, span t + t)

private def positive (as : List ℕ) := as.filter (· != 0)

private def gadget (p : Input) : Instance :=
  (separator p.1 :: (positive p.2).map (item p.1), budget p.1)

private theorem positive_sum (as : List ℕ) : (positive as).sum = as.sum :=
  List.sum_filter_bne_zero as

private theorem split_iff (i : Instance) (z : Task i) (t : ℕ)
    (hl : ∀ j, 0 < taskLength i j) (hz : taskLength i z = span t) (hw : weight i z = 1)
    (hd : deadline i z = span t + t)
    (ho : ∀ j ≠ z, weight i j = taskLength i j ∧ deadline i j = 2 * t + span t)
    (hsum : ∑ j ∈ univ.erase z, taskLength i j = 2 * t) (hk : i.2 = budget t) :
    DeadlineWeightedCompletionFeasible i ↔
      ∃ S : Finset (Task i), z ∉ S ∧ ∑ j ∈ S, taskLength i j = t := by
  classical
  let A := univ.erase z
  let l := taskLength i
  have hA : ∑ j ∈ A, l j = 2 * t := hsum
  change l z = span t at hz
  unfold DeadlineWeightedCompletionFeasible
  rw [hk]
  constructor
  · rintro ⟨σ, hσ, hdead, hc⟩
    let S := A.filter fun j => σ j < σ z
    have hS : S ⊆ A := filter_subset _ _
    have hearly : ∑ j ∈ S, l j ≤ t := by
      have hbefore := work_le_start hσ S z fun j hj => (mem_filter.mp hj).2
      have hsep := hdead z
      change (∑ j ∈ S, l j) ≤ σ z at hbefore
      change σ z + l z ≤ deadline i z at hsep
      rw [hd, hz] at hsep
      omega
    have hlate : (∑ j ∈ A \ S, l j) * span t ≤
        ∑ j ∈ A, (σ j + l j) * weight i j := by
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset (sdiff_subset : A \ S ⊆ A))
      apply sum_le_sum
      intro j hj
      obtain ⟨ha, hns⟩ := mem_sdiff.mp hj
      have hn := (mem_erase.mp ha).1
      have hlt : σ z < σ j := lt_of_le_of_ne
        (le_of_not_gt fun h => hns (mem_filter.mpr ⟨ha, h⟩)) (hσ.1.ne hn.symm)
      have hb := hσ.2 j z hlt
      change σ z + l z ≤ σ j at hb
      rw [hz] at hb
      rw [(ho j hn).1, mul_comm (σ j + l j)]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [← sum_erase_add _ _ (mem_univ z), hw, mul_one] at hc
    change (∑ j ∈ A, (σ j + l j) * weight i j) + (σ z + l z) ≤ budget t at hc
    rw [hz] at hc
    have hlate' : ∑ j ∈ A \ S, l j ≤ t := by
      by_contra! h
      have hm := Nat.mul_le_mul_right (span t) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, add_mul, one_mul] at hm
      unfold budget at hc
      rw [mul_add, mul_one, mul_comm (span t) t] at hc
      have hgap : slack t < span t := Nat.lt_succ_self _
      omega
    have htotal := sum_sdiff (f := l) hS
    rw [hA] at htotal
    refine ⟨S, fun h => notMem_erase _ _ (hS h), ?_⟩
    change (∑ j ∈ S, l j) = t
    omega
  · rintro ⟨S, hn, he⟩
    have hS : S ⊆ A := fun j hj => mem_erase.mpr ⟨fun e => hn (e ▸ hj), mem_univ _⟩
    let n := i.1.length
    let r : Task i → ℕ := fun j => if j ∈ S then j.val else if j = z then n else n + 1 + j.val
    have hr : Function.Injective r := by
      intro a b hab
      have ha : a.val < n := a.isLt
      have hb : b.val < n := b.isLt
      apply Fin.ext
      unfold r at hab
      split_ifs at hab <;> first | omega | grind
    let σ := packed l r
    have start : σ z = t := by
      have hset : univ.filter (fun j => r j < r z) = S := by
        ext j
        have hj : j.val < n := j.isLt
        by_cases h : j ∈ S
        · simp [r, hn, h, hj]
        · simp [r, hn, h]
          split <;> omega
      change (∑ j with r j < r z, l j) = t
      rw [hset, he]
    have early (j : Task i) (hj : j ∈ S) : σ j + l j ≤ t := by
      rw [← he]
      apply packed_finish l r j S hj
      intro k h
      have hj' : j.val < n := j.isLt
      simp only [r, ite_eq_left hj] at h
      split_ifs at h <;> first | assumption | omega
    have total (j : Task i) : σ j + l j ≤ 2 * t + span t := by
      have h := packed_finish l r j univ (mem_univ _) (fun _ _ => mem_univ _)
      rwa [← sum_erase_add _ _ (mem_univ z), hA, hz] at h
    refine ⟨σ, packed_schedule hl hr, ?_, ?_⟩
    · intro j
      by_cases hj : j = z
      · subst j
        change σ z + l z ≤ deadline i z
        rw [start, hz, hd, add_comm]
      · rw [(ho j hj).2]
        exact total j
    let cost (j : Task i) := (σ j + l j) * weight i j
    have bound (U : Finset (Task i)) (hu : U ⊆ A) (m : ℕ)
        (hm : ∀ j ∈ U, σ j + l j ≤ m) :
        ∑ j ∈ U, cost j ≤ m * ∑ j ∈ U, l j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      unfold cost
      rw [(ho j (mem_erase.mp (hu hj)).1).1]
      exact Nat.mul_le_mul_right _ (hm j hj)
    have hlateSum : ∑ j ∈ A \ S, l j = t := by
      have h := sum_sdiff (f := l) hS
      rw [hA, he] at h
      omega
    have hearly := bound S hS t early
    have hlate := bound (A \ S) sdiff_subset (2 * t + span t) (fun j _ => total j)
    rw [he] at hearly
    rw [hlateSum] at hlate
    have hsep : cost z = t + span t := by simp [cost, start, hz, hw]
    change ∑ j, cost j ≤ budget t
    rw [← sum_erase_add _ _ (mem_univ z), hsep, ← sum_sdiff hS]
    have hslack : t * t + 2 * t * t + t ≤ slack t := by unfold slack; nlinarith
    unfold budget
    nlinarith

private theorem gadget_correct (as : List ℕ) (t : ℕ) (hs : as.sum = 2 * t) :
    deadlineWeightedCompletionDec (bitEncode (gadget (t, as))) = true ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  classical
  let i := gadget (t, as)
  let z : Task i := ⟨0, by simp [i, gadget]⟩
  have hspan : 0 < span t := Nat.succ_pos _
  have hform : WellFormed i := by
    refine ⟨?_, by change 0 < budget t; unfold budget; positivity⟩
    intro j hj
    change j ∈ separator t :: (positive as).map (item t) at hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨hspan, Nat.one_pos, by change 0 < span t + t; omega⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have hp : 0 < a := by
      have h := (List.mem_filter.mp ha).2
      simpa [Nat.pos_iff_ne_zero] using h
    exact ⟨hp, hp, by change 0 < 2 * t + span t; omega⟩
  let indices := (List.finRange i.1.length).filter (· ≠ z)
  have hmap : indices.map (taskLength i) = positive as := by
    change indices.map (Prod.fst ∘ i.1.get) = _
    rw [← List.map_map, List.map_get_filter_ne_finRange]
    change ((positive as).map (item t)).map Prod.fst = _
    simp [Function.comp_def, item]
  have hsum : ∑ j ∈ univ.erase z, taskLength i j = 2 * t := by
    have hi : indices.toFinset = univ.erase z := by ext; simp [indices]
    rw [← hi, List.sum_toFinset _ ((List.nodup_finRange _).filter _), hmap, positive_sum, hs]
  have ho (j : Task i) (hj : j ≠ z) : weight i j = taskLength i j ∧
      deadline i j = 2 * t + span t := by
    have hm : i.1.get j ∈ indices.map i.1.get :=
      List.mem_map.mpr ⟨j, by simp [indices, hj], rfl⟩
    rw [List.map_get_filter_ne_finRange] at hm
    change i.1.get j ∈ (positive as).map (item t) at hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    rw [weight, taskLength, deadline, ← ha]
    exact ⟨rfl, rfl⟩
  have hsub := List.exists_sublist_map_sum_eq_iff indices ((List.nodup_finRange _).filter _)
    (taskLength i) t
  rw [hmap] at hsub
  have hsub' : (∃ s : List ℕ, s.Sublist (positive as) ∧ s.sum = t) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨s, hs.trans List.filter_sublist, he⟩
    · rintro ⟨s, hs, he⟩
      exact ⟨positive s, hs.filter _, by rwa [positive_sum]⟩
  change deadlineWeightedCompletionDec (bitEncode i) = true ↔ _
  simp only [deadlineWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq, hform, true_and]
  rw [split_iff i z t (fun j => (hform.1 _ (i.1.get_mem j)).1) rfl rfl rfl ho hsum rfl,
    ← hsub', hsub]
  refine exists_congr fun S => and_congr_left fun _ => ?_
  simp only [indices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h j hj e => h (e ▸ hj), fun h hj => h z hj rfl⟩

private def itemRows (t a : ℕ) : List (ℕ × ℕ × ℕ) :=
  if decide (0 < a) then [item t a] else []

private theorem flatMap_itemRows (t : ℕ) (as : List ℕ) :
    as.flatMap (itemRows t) = (positive as).map (item t) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold positive at ih
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [positive, itemRows, ih]
    · simp [positive, itemRows, ha, ha.ne', ih]

private theorem polyItems (hd : PolyRaw (fun p : Input => 2 * p.1 + span p.1)) :
    PolyRaw (fun p : Input => (positive p.2).map (item p.1)) := by
  have ha : PolyRaw (fun p : Input × ℕ => p.2) := PolyRaw.snd
  have hdeadline : PolyRaw (fun p : Input × ℕ => 2 * p.1.1 + span p.1.1) :=
    PolyRaw.fst.comp hd
  have hitem : PolyRaw (fun p : Input × ℕ => item p.1.1 p.2) := ha.pair (ha.pair hdeadline)
  have hpos : PolyRaw (fun p : Input × ℕ => decide (0 < p.2)) :=
    ((PolyRaw.const 0).pair ha).comp PolyRaw.natLt
  have hrow : PolyRaw (fun p : Input × ℕ => itemRows p.1.1 p.2) :=
    PolyRaw.ite hpos hitem.singleton PolyRaw.nil
  have hrows : PolyRaw (fun p : Input => p.2.flatMap (itemRows p.1)) :=
    PolyRaw.listFlatMap (f := fun p => itemRows p.1) PolyRaw.snd hrow
  exact hrows.congr fun p => flatMap_itemRows p.1 p.2

private theorem polyGadget : PolyRaw gadget := by
  have ht : PolyRaw (fun p : Input => p.1) := PolyRaw.fst
  have htwice := PolyRaw.natMul (PolyRaw.const 2) ht
  have hu := PolyRaw.natAdd htwice (PolyRaw.const 1)
  have hslack : PolyRaw (fun p : Input => slack p.1) := PolyRaw.natMul hu hu
  have hspan : PolyRaw (fun p : Input => span p.1) := PolyRaw.natAdd hslack (PolyRaw.const 1)
  have hbudget : PolyRaw (fun p : Input => budget p.1) :=
    PolyRaw.natAdd (PolyRaw.natMul hspan (PolyRaw.natAdd ht (PolyRaw.const 1))) hslack
  have hsep : PolyRaw (fun p : Input => separator p.1) :=
    hspan.pair ((PolyRaw.const 1).pair (hspan.natAdd ht))
  exact (hsep.cons (polyItems (htwice.natAdd hspan))).pair hbudget

private def bad : Instance := ([], 0)

private def emit (x : Bits) : Bits := bitEncode ((bitDecode (α := Input) x).elim bad gadget)

private theorem polyEmit : IsPolyTime emit :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
    polyGadget bad).comp polyEncode

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then emit (Partition.reduceToSubsetSum x)
  else bitEncode bad

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (polyDecodable_list polyDecodable_nat _ Cslib.Complexity.PolynomialEncoding.polyId)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyEmit) (polyConst _)

private theorem encode_input (t : ℕ) (as : List ℕ) :
    bitEncode ((t, as) : Input) = Cslib.Complexity.Karp.encodeSS as t := by
  change delimit (Computability.encodeNat t) ++ bitEncode as = _
  rw [Cslib.Complexity.Karp.encodeSS]
  congr 1
  induction as with
  | nil => rfl
  | cons a as ih => simp only [PolyRaw.encode_cons, PolyRaw.encode_nat, List.flatMap_cons, ih]

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = deadlineWeightedCompletionDec (reduce x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [reduce, Partition.partitionDec, hx, deadlineWeightedCompletionDec, bad, WellFormed]
  | some as =>
    have hflag : (bitDecode (α := List ℕ) x).isSome = true := by simp [hx]
    have hmap : Partition.reduceToSubsetSum x = bitEncode (as.sum, as.map (· * 2)) := by
      rw [Partition.reduceToSubsetSum, hx, encode_input]
    rw [Bool.eq_iff_iff, Partition.partitionDec, hx, decide_eq_true_eq, reduce,
      ite_eq_left hflag, hmap, emit, bitDecode_bitEncode, Option.elim_some,
      Partition.feasible_iff_doubled_sublist]
    apply (gadget_correct _ _ ?_).symm
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2

/-- **SAT reduces to SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH DEADLINES.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4], comment; Lenstra, Rinnooy
Kan, and Brucker (1977), Theorem 4(b). -/
public theorem satDec_polyManyOneRed_deadlineWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec deadlineWeightedCompletionDec := by
  obtain ⟨f, hf, he⟩ := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
