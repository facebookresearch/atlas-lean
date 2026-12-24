/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.WeightedTardyJobs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to total tardiness with release times

Reduce via binary PARTITION. Double the entries, discarding zeros, and write `b` for the
original sum. For `b > 0`, insert a job of length `2b` released at `b` with deadline `2b`.
It spends the entire tardiness budget `b` even if started at release. The remaining jobs,
with common deadline `4b`, must therefore fill the two gaps of length `b` exactly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Two gaps around the compulsory job -/

-- The load in any time window is bounded by its length.
private theorem window_bound {n : ℕ} {p σ : Fin n → ℕ} (hs : IsOneProcessorSchedule p σ)
    (S : Finset (Fin n)) (u v : ℕ) (hw : ∀ i ∈ S, u ≤ σ i ∧ σ i + p i ≤ v) :
    ∑ i ∈ S, p i ≤ v - u := by
  let slots (i : Fin n) := Finset.Ico (σ i) (σ i + p i)
  have hd : (S : Set (Fin n)).PairwiseDisjoint slots := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    simp only [slots, Finset.mem_Ico] at ht ht'
    rcases lt_or_gt_of_ne (hs.1.ne hij) with h | h
    · have := hs.2 j i h
      omega
    · have := hs.2 i j h
      omega
  have hsub : S.biUnion slots ⊆ Finset.Ico u v := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_Ico.mpr ⟨(hw i hi).1.trans (Finset.mem_Ico.mp ht).1,
      (Finset.mem_Ico.mp ht).2.trans_le (hw i hi).2⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at h
  simpa [slots] using h

-- Schedule each side in index order, with no idle time within a side.
private theorem fill_gaps {n b : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0 < p i)
    (S : Finset (Fin n)) (hl : ∑ i ∈ S, p i = b) (hr : ∑ i ∈ Sᶜ, p i = b) :
    ∃ σ : Fin n → ℕ, IsOneProcessorSchedule p σ ∧
      ∀ i, σ i + p i ≤ b ∨ 3 * b ≤ σ i ∧ σ i + p i ≤ 4 * b := by
  let start (A : Finset (Fin n)) (i : Fin n) := ∑ j ∈ A with j < i, p j
  have bound (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (B : Finset (Fin n))
      (h : ∀ j ∈ A, j ≤ i → j ∈ B) : start A i + p i ≤ ∑ j ∈ B, p j := by
    unfold start
    rw [add_comm, ← Finset.sum_insert (by simp : i ∉ A.filter (· < i))]
    apply Finset.sum_le_sum_of_subset
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h _ hi le_rfl
    · exact h _ (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.le
  have end_le (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
      start A i + p i ≤ ∑ j ∈ A, p j := bound A i hi A fun _ hj _ => hj
  have sep (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hij : i < j) :
      start A i + p i ≤ start A j :=
    bound A i hi _ fun _ hk hki => Finset.mem_filter.mpr ⟨hk, hki.trans_lt hij⟩
  let σ (i : Fin n) := if i ∈ S then start S i else 3 * b + start Sᶜ i
  have left (i : Fin n) (hi : i ∈ S) : σ i + p i ≤ b := by
    simpa [σ, hi, hl] using end_le S i hi
  have right (i : Fin n) (hi : i ∉ S) : 3 * b ≤ σ i ∧ σ i + p i ≤ 4 * b := by
    have h := end_le Sᶜ i (Finset.mem_compl.mpr hi)
    rw [hr] at h
    simp only [σ, ite_eq_right hi]
    omega
  have apart (i j : Fin n) (hne : i ≠ j) : σ i + p i ≤ σ j ∨ σ j + p j ≤ σ i := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [σ, ite_eq_left hi, ite_eq_left hj]
      exact (lt_or_gt_of_ne hne).imp (sep S i j hi) (sep S j i hj)
    · exact .inl ((left i hi).trans (by have := (right j hj).1; omega))
    · exact .inr ((left j hj).trans (by have := (right i hi).1; omega))
    · simp only [σ, ite_eq_right hi, ite_eq_right hj, add_assoc, add_le_add_iff_left]
      exact (lt_or_gt_of_ne hne).imp (sep Sᶜ i j (Finset.mem_compl.mpr hi))
        (sep Sᶜ j i (Finset.mem_compl.mpr hj))
  refine ⟨σ, ⟨?_, ?_⟩, fun i => (em (i ∈ S)).imp (left i) (right i)⟩
  · intro i j he
    by_contra hn
    have := apart i j hn
    have := hp i
    have := hp j
    omega
  · intro i j h
    exact (apart j i (ne_of_apply_ne σ h.ne)).resolve_right (by omega)

private abbrev instanceOf (xs : List ℕ) (b : ℕ) : TotalTardinessWithReleaseTimesInstance :=
  ((2 * b, b, 2 * b) :: xs.map (fun a => (a, 0, 4 * b)), b)

private theorem gaps_iff {n b : ℕ} (p : Fin n → ℕ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 2 * b) :
    (∃ σ : Fin (n + 1) → ℕ, IsOneProcessorSchedule (Fin.cons (2 * b) p) σ ∧ b ≤ σ 0 ∧
      σ 0 + ∑ i : Fin n, (σ i.succ + p i - 4 * b) ≤ b) ↔
    ∃ S : Finset (Fin n), ∑ i ∈ S, p i = b := by
  constructor
  · rintro ⟨σ, hs, hrel, hcost⟩
    have h0 : σ 0 = b := by omega
    have hon (i : Fin n) : σ i.succ + p i ≤ 4 * b := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin n => σ j.succ + p j - 4 * b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    let τ (i : Fin n) := σ i.succ
    have hτ : IsOneProcessorSchedule p τ := by
      refine ⟨hs.1.comp (Fin.succ_injective n), fun i j h => ?_⟩
      simpa [τ] using hs.2 i.succ j.succ h
    let S := Finset.univ.filter fun i => τ i < b
    have hl : ∑ i ∈ S, p i ≤ b := by
      suffices ∑ i ∈ S, p i ≤ b - 0 by simpa
      apply window_bound hτ
      intro i hi
      have hi' : σ i.succ < σ 0 := h0.symm ▸ (Finset.mem_filter.mp hi).2
      exact ⟨Nat.zero_le _, by simpa [h0, τ] using hs.2 0 i.succ hi'⟩
    have hr : ∑ i ∈ Sᶜ, p i ≤ 4 * b - 3 * b := by
      apply window_bound hτ
      intro i hi
      have hne := hs.1.ne (Fin.succ_ne_zero i)
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, τ] at hi
      have h := hs.2 i.succ 0 (by omega)
      rw [Fin.cons_zero] at h
      exact ⟨by unfold τ; omega, hon i⟩
    have := S.sum_add_sum_compl p
    exact ⟨S, by omega⟩
  · rintro ⟨S, hS⟩
    obtain ⟨τ, hs, hw⟩ := fill_gaps p hp S hS (by have := S.sum_add_sum_compl p; omega)
    let σ : Fin (n + 1) → ℕ := Fin.cons b τ
    have hne (i : Fin n) : τ i ≠ b := by have := hp i; have := hw i; omega
    refine ⟨σ, ⟨?_, ?_⟩, le_rfl, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [σ, hne, Ne.symm (hne _), hs.1.eq_iff]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [σ, Fin.cons_zero,
        Fin.cons_succ]
      · omega
      · rename_i j
        have := hw j
        omega
      · rename_i i
        have := hw i
        omega
      · exact hs.2 _ _
    · have hz (i : Fin n) : τ i + p i - 4 * b = 0 := by have := hw i; omega
      simp [σ, hz]

private theorem instance_correct (xs : List ℕ) (b : ℕ) (hb : 0 < b)
    (hpos : ∀ a ∈ xs, 0 < a) (hsum : xs.sum = 2 * b) :
    totalTardinessWithReleaseTimesDec (bitEncode (instanceOf xs b)) = true ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  classical
  let jobs := xs.map (fun a => (a, 0, 4 * b))
  let p (i : Fin jobs.length) := (jobs.get i).1
  have hj (i : Fin jobs.length) : 0 < p i ∧ (jobs.get i).2 = (0, 4 * b) := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (jobs.get_mem i)
    unfold p
    rw [← he]
    exact ⟨hpos a ha, rfl⟩
  have hw : WellFormed (instanceOf xs b) := by
    simpa [WellFormed, instanceOf, hb] using hpos
  have hlen : taskLength (instanceOf xs b) = Fin.cons (2 * b) p := by
    funext i
    change Fin (jobs.length + 1) at i
    cases i using Fin.cases <;> rfl
  have hload : ∑ i, p i = 2 * b := by
    change ∑ i : Fin jobs.length, (jobs[i.val]).1 = _
    rw [Fin.sum_univ_fun_getElem jobs Prod.fst]
    simpa [jobs, Function.comp_def] using hsum
  have hlist : (List.finRange jobs.length).map p = xs := by
    change (List.finRange jobs.length).map (Prod.fst ∘ jobs.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [jobs, Function.comp_def]
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange jobs.length) p b
  rw [hlist] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  rw [hsub, ← gaps_iff p (fun i => (hj i).1) hload]
  simp only [totalTardinessWithReleaseTimesDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq, and_iff_right hw, TotalTardinessWithReleaseTimesFeasible, hlen]
  apply exists_congr
  intro σ
  apply and_congr_right
  intro _
  rw [Finset.sum_filter_of_ne (by intros; omega)]
  have hr : (∀ i, releaseTime (instanceOf xs b) i ≤ σ i) ↔ b ≤ σ 0 := by
    refine ⟨fun h => h 0, fun h i => ?_⟩
    change Fin (jobs.length + 1) at i
    cases i using Fin.cases with
    | zero => exact h
    | succ i =>
      change (jobs.get i).2.1 ≤ _
      rw [(hj i).2]
      exact Nat.zero_le _
  rw [hr]
  apply and_congr_right
  intro _
  change (∑ i : Fin (jobs.length + 1),
    (σ i + (Fin.cons (2 * b) p : Fin (jobs.length + 1) → ℕ) i -
      deadline (instanceOf xs b) i)) ≤ b ↔ _
  rw [Fin.sum_univ_succ]
  have hd (i : Fin jobs.length) : deadline (instanceOf xs b) i.succ = 4 * b :=
    congrArg Prod.snd (hj i).2
  have hd0 : deadline (instanceOf xs b) 0 = 2 * b := rfl
  simp only [hd, hd0, Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel]

/-! ### Encoding the jobs -/

-- Discard empty number blocks: PARTITION allows zeros but job lengths must be positive.
private def stripZeros := blocks [] (fun c => [true, c])
  (fun last => if last = none then [] else [false])

private theorem stripZeros_encode (xs : List ℕ) :
    stripZeros (bitEncode xs) = bitEncode (xs.filter (· != 0)) := by
  have frame (a : ℕ) (as : List ℕ) :
      bitEncode (a :: as) = delimit (encodeNat a) ++ bitEncode as := rfl
  induction xs with
  | nil => exact blocks_nil _ _ _
  | cons a xs ih =>
    unfold stripZeros at ih ⊢
    rw [frame, blocks_frame, ih, List.filter_cons]
    by_cases h : a = 0
    · subst a
      rfl
    have ha : encodeNat a ≠ [] := fun he => h (by
      have := decode_encodeNat a
      rw [he] at this
      exact this.symm)
    have he := FrameMap.delimit_append (encodeNat a) []
    simp only [List.append_nil, delimit] at he
    simp [h, ha, frame, he]

-- On each job (a, d, a), copy the first frame, insert the empty release-time
-- frame, unframe the due date and discard the final copy of the length.
private def jobStep : Fin 5 → Bool → Fin 5 × List Bool
  | 0, true => (1, [true])
  | 0, false => (2, [false, false])
  | 1, c => (0, [c])
  | 2, true => (3, [])
  | 2, false => (4, [])
  | 3, c => (2, [c])
  | _, _ => (4, [])

private def jobsMap := frameMap jobStep (fun _ => []) 0

private theorem job_scan (a d r : List Bool) :
    scan jobStep (fun _ => []) 0 (delimit a ++ (delimit d ++ r)) =
      delimit a ++ false :: d := by
  have drop : scan jobStep (fun _ => []) 4 r = [] := by
    induction r with
    | nil => rfl
    | cons c r ih => exact ih
  have emit : scan jobStep (fun _ => []) 2 (delimit d ++ r) = d := by
    induction d with
    | nil => exact drop
    | cons c d ih => exact congrArg (c :: ·) ih
  induction a with
  | nil => exact congrArg (fun z => false :: false :: z) emit
  | cons c a ih => exact congrArg (fun z => true :: c :: z) ih

private theorem jobsMap_encode (xs : List ℕ) (d : ℕ) :
    jobsMap (bitEncode (xs.map (fun a => (a, d, a)))) =
      bitEncode (xs.map (fun a => (a, 0, d))) := by
  have enc (ys : List (ℕ × ℕ × ℕ)) : bitEncode ys = ((ys.map bitEncode).map delimit).flatten := rfl
  have h (a : ℕ) : scan jobStep (fun _ => []) 0 (bitEncode (a, d, a)) =
      bitEncode (a, 0, d) := job_scan (encodeNat a) (encodeNat d) (encodeNat a)
  rw [jobsMap, enc, frameMap_frames, enc]
  simp only [List.map_map, Function.comp_def, h]

-- `Partition.reduceToSubsetSum` supplies the sum and the doubled lengths. For a
-- positive sum, prefixing a low zero bit doubles its canonical binary encoding.
private def assemble (f : List Bool → List Bool) (y : List Bool) : List Bool :=
  let b := firstFrame y
  let xs := stripZeros (afterFrame y)
  if b.isEmpty then bitEncode (([], 1) : TotalTardinessWithReleaseTimesInstance)
  else if xs.isEmpty then []
  else
    let twice := false :: b
    let barrier := delimit twice ++ (delimit b ++ twice)
    let jobs := firstFrame (f (delimit (false :: twice) ++ xs))
    delimit (delimit barrier ++ jobsMap jobs) ++ b

private theorem poly_assemble {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (assemble f) := by
  have hx : IsPolyTime (fun y => stripZeros (afterFrame y)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have ht : IsPolyTime (fun y => false :: firstFrame y) := polyAppend (polyConst [false])
    polyFirstFrame
  have hbar := polyPack ht (polyPack polyFirstFrame ht)
  have hj := ((polyPack (polyAppend (polyConst [false]) ht) hx).comp hf).comp polyFirstFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _)
    (polyIte (hx.comp polyIsEmpty) (polyConst []) (polyPack
      (polyPack hbar (hj.comp (polyFrameMap jobStep (fun _ => []) 0))) polyFirstFrame))

private theorem double_encode {b : ℕ} (hb : 0 < b) :
    encodeNat (2 * b) = false :: encodeNat b := by
  rw [Nat.mul_comm, TM2Recursive.encodeNat_eq_cons (by omega : b * 2 ≠ 0)]
  simp

private theorem encodeSS_eq (xs : List ℕ) (b : ℕ) :
    Cslib.Complexity.Karp.encodeSS xs b = delimit (encodeNat b) ++ bitEncode xs := by
  change _ = _ ++ ((xs.map encodeNat).map delimit).flatten
  simp only [Cslib.Complexity.Karp.encodeSS, List.flatMap_def, List.map_map, Function.comp_def]

private theorem assemble_pos {f : List Bool → List Bool}
    (hf : ∀ (as : List ℕ) (t : ℕ), as ≠ [] →
      f (bitEncode (t, as)) = bitEncode (as.map (fun a => (a, t, a)), t))
    (xs : List ℕ) (b : ℕ) (hb : 0 < b) (hsum : xs.sum = 2 * b) :
    assemble f (Cslib.Complexity.Karp.encodeSS xs b) =
      bitEncode (instanceOf (xs.filter (· != 0)) b) := by
  let ps := xs.filter (· != 0)
  have hp : ps ≠ [] := by
    have h : ps.sum = 2 * b := (List.sum_filter_bne_zero xs).trans hsum
    intro he
    rw [he, List.sum_nil] at h
    omega
  have hn : (bitEncode ps).isEmpty = false := by
    cases he : ps with
    | nil => exact (hp he).elim
    | cons a as =>
      change (delimit (encodeNat a) ++ bitEncode as).isEmpty = false
      cases encodeNat a <;> rfl
  have hne : (encodeNat b).isEmpty = false := by
    cases he : encodeNat b with
    | nil =>
      have h := decode_encodeNat b
      rw [he] at h
      exact (hb.ne (show 0 = b from h)).elim
    | cons => rfl
  have h4 : encodeNat (4 * b) = false :: false :: encodeNat b := by
    rw [show 4 * b = 2 * (2 * b) by omega, double_encode (by omega), double_encode hb]
  have hout := hf ps (4 * b) hp
  change f (delimit (encodeNat (4 * b)) ++ bitEncode ps) =
    delimit (bitEncode (ps.map (fun a => (a, 4 * b, a)))) ++ encodeNat (4 * b) at hout
  rw [h4] at hout
  unfold ps at hn hout
  rw [encodeSS_eq, assemble]
  simp only [firstFrame_delimit, afterFrame_delimit, stripZeros_encode, hne, hn,
    Bool.false_eq_true, ↓reduceIte, hout, jobsMap_encode]
  rw [← double_encode hb]
  rfl

private theorem assemble_correct {f : List Bool → List Bool}
    (hf : ∀ (as : List ℕ) (t : ℕ), as ≠ [] →
      f (bitEncode (t, as)) = bitEncode (as.map (fun a => (a, t, a)), t)) (x : List Bool) :
    Partition.partitionDec x =
      totalTardinessWithReleaseTimesDec (assemble f (Partition.reduceToSubsetSum x)) := by
  classical
  rw [Partition.partitionDec, Partition.reduceToSubsetSum]
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Cslib.Complexity.Karp.noSS, encodeSS_eq, assemble, firstFrame_delimit,
      afterFrame_delimit, stripZeros_encode]
    rfl
  | some as =>
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Partition.feasible_iff_doubled_sublist]
    by_cases h0 : as.sum = 0
    · rw [h0, encodeSS_eq, assemble]
      simp only [firstFrame_delimit]
      have hw : WellFormed ([], 1) := by simp [WellFormed]
      have he : TotalTardinessWithReleaseTimesFeasible ([], 1) := by
        refine ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, ?_⟩
        simp [Task]
      have hy : totalTardinessWithReleaseTimesDec
          (bitEncode (([], 1) : TotalTardinessWithReleaseTimesInstance)) = true := by
        simp [totalTardinessWithReleaseTimesDec, hw, he]
      exact iff_of_true ⟨[], List.nil_sublist _, rfl⟩ hy
    have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hb := Nat.pos_of_ne_zero h0
    rw [assemble_pos hf _ _ hb hsum, instance_correct _ _ hb _
      ((List.sum_filter_bne_zero _).trans hsum)]
    · constructor
      · rintro ⟨s, hs, he⟩
        exact ⟨_, hs.filter (· != 0), (List.sum_filter_bne_zero s).trans he⟩
      · rintro ⟨s, hs, he⟩
        exact ⟨s, hs.trans List.filter_sublist, he⟩
    · intro a ha
      exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp ha).2)

/-- **SAT reduces to SEQUENCING TO MINIMIZE TOTAL TARDINESS WITH RELEASE TIMES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS5], comment, and [SS1];
Lenstra, Rinnooy Kan, and Brucker (1977), Theorems 4(a) and 1(j). -/
public theorem satDec_polyManyOneRed_totalTardinessWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalTardinessWithReleaseTimesDec := by
  obtain ⟨f, hpoly, hf⟩ := WeightedTardyJobs.Reduction.exists_polyTime_commonDueDate
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨assemble f ∘ Partition.reduceToSubsetSum,
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (poly_assemble hpoly),
      assemble_correct hf⟩

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
