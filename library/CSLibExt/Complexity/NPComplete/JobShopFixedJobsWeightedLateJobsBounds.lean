/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsDefs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Short schedules for job shops with a bound on the weight of late jobs

Cap each start time by the largest release date plus the total processing time of
strictly earlier starts, counting one extra unit per operation. Taking the minimum
with the original start preserves the order of distinct starts even when some
processing times vanish. No completion time increases.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness
open JobShopScheduling (Task taskLength)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

variable {i : JobShopFixedJobsWeightedTardinessInstance} {k : ℕ}

private def horizon (i : JobShopFixedJobsWeightedTardinessInstance) : ℕ :=
  Finset.univ.sup (releaseDate i) + ∑ t : Task i.1, (taskLength i.1 t + 1)

/-- A feasible schedule may be chosen with all operation ends at most `horizon i`.
The extra unit in each summand buys strict separation on the same machine. -/
private theorem exists_bounded_schedule (hw : WellFormed k i)
    (hf : JobShopFixedJobsWeightedLateJobsFeasible i) :
    ∃ σ C, IsSchedule i σ C ∧
      (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < C j), weight i j) ≤ i.1.2.2 ∧
      ∀ t, σ t + taskLength i.1 t ≤ horizon i := by
  obtain ⟨σ, C, ⟨hinj, hmach, hchain, hrel, hend, hprec⟩, hcost⟩ := hf
  let before (t : Task i.1) := Finset.univ.filter fun u => σ u < σ t
  let p (t : Task i.1) := taskLength i.1 t + 1
  let R := Finset.univ.sup (releaseDate i)
  let cap (t : Task i.1) := R + ∑ u ∈ before t, p u
  let τ (t : Task i.1) := min (σ t) (cap t)
  have insert_time (t : Task i.1) :
      R + ∑ u ∈ insert t (before t), p u = cap t + taskLength i.1 t + 1 := by
    rw [Finset.sum_insert (by simp [before])]
    unfold cap p
    omega
  have gap (t u : Task i.1) (h : σ t < σ u) : cap t + taskLength i.1 t < cap u := by
    have hs : insert t (before t) ⊆ before u := by
      refine Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) ?_
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.trans h⟩
    exact (insert_time t).symm.trans_le (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset hs) R)
  have strict (t u : Task i.1) (h : σ t < σ u) : τ t < τ u := by
    have := gap t u h
    unfold τ
    omega
  have waitFor (t u : Task i.1) (h : σ t + taskLength i.1 t ≤ σ u) :
      τ t + taskLength i.1 t ≤ τ u := by
    rcases (Nat.le_of_add_right_le h).eq_or_lt with he | hl
    · have heq : before t = before u := by simp only [before, he]
      simp only [τ, cap, heq, he]
      omega
    · have := gap t u hl
      unfold τ
      omega
  have lastExists (j : Job i) : ∃ l : Fin (i.1.2.1.get j).length,
      l.val + 1 = (i.1.2.1.get j).length := by
    have h := List.length_pos_iff.mpr (hw.2.2.1 _ (List.get_mem _ j))
    exact ⟨⟨(i.1.2.1.get j).length - 1, by omega⟩, Nat.sub_add_cancel h⟩
  choose last hlast using lastExists
  let D (j : Job i) := τ ⟨j, last j⟩ + taskLength i.1 ⟨j, last j⟩
  have earlier (j : Job i) : D j ≤ C j := by
    rw [hend j _ (hlast j)]
    exact Nat.add_le_add_right (min_le_left _ _) _
  refine ⟨τ, D, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t u hm he
    apply hinj t u hm
    exact le_antisymm (not_lt.mp fun h => (strict u t h).ne he.symm)
      (not_lt.mp fun h => (strict t u h).ne he)
  · intro t u hm h
    apply waitFor
    apply hmach t u hm
    rcases lt_trichotomy (σ u) (σ t) with hl | he | hg
    · exact hl
    · have := hinj t u hm he.symm
      subst u
      exact (lt_irrefl _ h).elim
    · exact (asymm h (strict t u hg)).elim
  · exact fun j l l' h => waitFor _ _ (hchain j l l' h)
  · intro j l h
    exact le_min (hrel j l h) ((Finset.le_sup (f := releaseDate i)
      (Finset.mem_univ j)).trans (Nat.le_add_right _ _))
  · intro j l h
    have : l = last j := Fin.ext (by have := hlast j; omega)
    subst l
    rfl
  · intro a b hab l
    apply waitFor
    rw [← hend a _ (hlast a)]
    exact hprec a b hab l
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) hcost
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (earlier j)⟩
  · intro t
    have h : cap t + taskLength i.1 t + 1 ≤ horizon i := by
      rw [← insert_time]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
    exact (Nat.add_le_add_right (min_le_right _ _) _).trans (Nat.le_of_succ_le h)

-- The length of the frame around the first component pays for a possible extra
-- bit on normalising a noncanonical natural number.
private theorem first_size {α : Type} [BitstringEncoding α] (x : List Bool) (a : ℕ × α)
    (h : bitDecode x = some a) : a.1.size ≤ x.length := by
  obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts (a := a.1) (b := a.2) h
  have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at hn
  change some (Computability.decodeNat p) = some a.1 at hp
  rw [← Option.some.inj hp, List.length_append, length_delimit]
  omega

private theorem input_bounds {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed k i) :
    i.1.2.1.length ≤ x.length ∧ Fintype.card (Task i.1) ≤ x.length ∧
      (horizon i).size ≤ x.length + 1 + x.length := by
  obtain ⟨shop, rest, hs, hshop, hrest⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨_, tail, hm, -, htail⟩ := decoded_pair_parts (a := i.1.1) (b := i.1.2) hshop
  obtain ⟨jobs, _, hj, hjobs, -⟩ := decoded_pair_parts (a := i.1.2.1) (b := i.1.2.2) htail
  obtain ⟨data, _, hd, hdata, -⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hrest
  have lengths : jobs.length ≤ x.length ∧ data.length ≤ x.length := by
    rw [hs, hm, hj, hd]
    simp only [List.length_append, length_delimit]
    omega
  have hcard : Fintype.card (Task i.1) ≤ x.length := by
    have h := FrameLoop.sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hjobs
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn] at h
    simp only [Fintype.card_sigma, Fintype.card_fin, List.get_eq_getElem]
    exact h.trans lengths.1
  refine ⟨(decoded_list_length_le hjobs).trans lengths.1, hcard, Nat.size_le.mpr ?_⟩
  have hr : Finset.univ.sup (releaseDate i) < 2 ^ x.length := by
    have h := FrameLoop.sum_le_of_decode (fun a => a.1.size) first_size hdata
    suffices Finset.univ.sup (releaseDate i) ≤ 2 ^ x.length - 1 by
      have := Nat.two_pow_pos x.length
      omega
    apply Finset.sup_le
    intro j _
    have hj' : j.val < i.2.1.length := hw.2.2.2.2.2.1.symm ▸ j.isLt
    unfold releaseDate
    rw [List.getD_eq_getElem _ _ hj']
    have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ × ℕ => a.1.size)
      (List.getElem_mem hj'))
    exact Nat.le_sub_one_of_lt (Nat.size_le.mp (hb.trans (h.trans lengths.2)))
  have hp (t : Task i.1) : taskLength i.1 t + 1 ≤ 2 ^ x.length := by
    let sizes (row : List (ℕ × ℕ)) := (row.map fun a => a.1.size).sum
    have hall := FrameLoop.sum_le_of_decode sizes
      (fun _ _ => FrameLoop.sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) first_size) hjobs
    have hrow := List.le_sum_of_mem (List.mem_map_of_mem (f := sizes) (List.get_mem _ t.1))
    have ht := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size)
      (List.get_mem _ t.2))
    exact Nat.size_le.mp (ht.trans (hrow.trans (hall.trans lengths.1)))
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun t => taskLength i.1 t + 1)
    (2 ^ x.length) (fun t _ => hp t)
  rw [Finset.card_univ, smul_eq_mul] at hsum
  calc
    horizon i < 2 ^ x.length + x.length * 2 ^ x.length :=
      Nat.add_lt_add_of_lt_of_le hr (hsum.trans (Nat.mul_le_mul_right _ hcard))
    _ = (x.length + 1) * 2 ^ x.length := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ 2 ^ (x.length + 1 + x.length) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

/-- One row per job, listing the start and finish of each operation in job order. -/
@[expose] public def operationTimes (i : JobShopFixedJobsWeightedTardinessInstance)
    (σ : Task i.1 → ℕ) : List (List (ℕ × ℕ)) :=
  List.ofFn fun j : Job i => List.ofFn fun l : Fin (i.1.2.1.get j).length =>
    (σ ⟨j, l⟩, σ ⟨j, l⟩ + taskLength i.1 ⟨j, l⟩)

/-- A well-formed feasible instance decoded from `x` has a schedule meeting the late-weight
budget whose start and finish times, grouped by job, use at most `n * (24 * n + 19)` bits
in the canonical encoding, where `n` is the length of `x`. -/
public theorem exists_short_schedule {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed k i) (hf : JobShopFixedJobsWeightedLateJobsFeasible i) :
    ∃ σ C, IsSchedule i σ C ∧
      (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < C j), weight i j) ≤ i.1.2.2 ∧
      (bitEncode (operationTimes i σ)).length ≤ x.length * (24 * x.length + 19) := by
  obtain ⟨σ, C, hσ, hc, hbound⟩ := exists_bounded_schedule hw hf
  obtain ⟨hj, ht, hs⟩ := input_bounds hx hw
  refine ⟨σ, C, hσ, hc, ?_⟩
  have frames {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α) :
      (bitEncode (List.ofFn f)).length = ∑ j, (2 * (bitEncode (f j)).length + 1) := by
    change (((List.ofFn f).map bitEncode).map delimit).flatten.length = _
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      length_delimit]
  have rowBound (j : Job i) :
      (bitEncode (List.ofFn fun l : Fin (i.1.2.1.get j).length =>
        (σ ⟨j, l⟩, σ ⟨j, l⟩ + taskLength i.1 ⟨j, l⟩))).length ≤
        (i.1.2.1.get j).length * (12 * x.length + 9) := by
    rw [frames]
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (i.1.2.1.get j).length))
      (fun l => 2 * (bitEncode (σ ⟨j, l⟩, σ ⟨j, l⟩ + taskLength i.1 ⟨j, l⟩)).length + 1)
      (12 * x.length + 9) (by
        intro l _
        have he := (Nat.size_le_size (hbound ⟨j, l⟩)).trans hs
        have hb := (Nat.size_le_size (Nat.le_add_right (σ ⟨j, l⟩)
          (taskLength i.1 ⟨j, l⟩))).trans he
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        dsimp only
        omega)
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  unfold operationTimes
  rw [frames]
  refine le_trans (Finset.sum_le_sum (fun j _ => Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (rowBound j)) 1)) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp only [Fintype.card_sigma, Fintype.card_fin] at ht
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)) hj).trans ?_
  rw [Nat.mul_left_comm, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
