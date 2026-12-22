/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.Knapsack
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to serial batching with total weighted completion time

Double the entries of a PARTITION instance of sum `t`, choose a power of two `B > 2t`,
and add two copies of `B - t`. A sublist of sum `B` must include exactly one copy.
Give each job weight equal to its processing time. With setup and one extra job both of size
`8B`, a schedule costing at most `179B²` must put the extra job in the first nonempty batch:
otherwise that job alone costs at least `192B²`. Merging all later jobs without idle time
cannot increase the cost. If their total is `y`, the resulting cost without idle time is
`179B² + (y - B)²`. The power of two lets finite-state scans write the bound using shifts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open Finset

private theorem cost_lower {i : SerialBatchingWeightedCompletionInstance}
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (A : Finset (Fin (numJobs i))) (c : ℕ)
    (hc : ∀ j ∈ A, c ≤ completion i b S j) :
    (∑ j ∈ A, proc i j) * c ≤ ∑ j ∈ A, proc i j * completion i b S j := by
  rw [sum_mul]
  exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hc j hj)

-- Once the remaining work fits within one setup, every extra batch costs at least
-- as much as the earlier jobs save by finishing before the end of the work.
private theorem tail_cost {i : SerialBatchingWeightedCompletionInstance}
    {b : Fin (numJobs i) → ℕ} {S : ℕ → ℕ} (hs : IsBatchSchedule i b S)
    (A : Finset (Fin (numJobs i))) (c : ℕ) (hc : ∀ j ∈ A, c ≤ S (b j))
    (hsmall : ∑ j ∈ A, proc i j ≤ i.1) :
    (∑ j ∈ A, proc i j) * (c + i.1 + ∑ j ∈ A, proc i j) ≤
      ∑ j ∈ A, proc i j * completion i b S j := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image b hA
  let p := fun j => b j = b a
  let F := A.filter p
  let R := A.filter fun j => ¬p j
  let z := ∑ j ∈ F, proc i j
  let w := ∑ j ∈ R, proc i j
  have hzw : z + w = ∑ j ∈ A, proc i j := sum_filter_add_sum_filter_not A p _
  have hz : z ≤ ∑ j ∈ univ.filter p, proc i j :=
    sum_le_sum_of_subset (filter_subset_filter _ (subset_univ A))
  have hfirst : c + i.1 + z ≤ batchCompletion i b S (b a) :=
    Nat.add_le_add (Nat.add_le_add_right (hc a ha) _) hz
  have hF := cost_lower (b := b) (S := S) F (c + i.1 + z) (by
    intro j hj
    have he : b j = b a := (mem_filter.mp hj).2
    unfold completion
    rw [he]
    exact hfirst)
  have hR := cost_lower (b := b) (S := S) R (c + i.1 + z + i.1) (by
    intro j hj
    obtain ⟨hj, hne⟩ := mem_filter.mp hj
    have h := hfirst.trans (hs a j (lt_of_le_of_ne (hmin j hj) (Ne.symm hne)))
    unfold completion batchCompletion
    omega)
  rw [← hzw, ← sum_filter_add_sum_filter_not A p (fun j => proc i j * completion i b S j)]
  refine le_trans ?_ (Nat.add_le_add hF hR)
  change (z + w) * (c + i.1 + (z + w)) ≤ z * (c + i.1 + z) + w * (c + i.1 + z + i.1)
  nlinarith only [Nat.mul_le_mul_left w (hzw.le.trans hsmall)]

private theorem late_jobs {i : SerialBatchingWeightedCompletionInstance} {B : ℕ}
    (hB : 0 < B) (hs : i.1 = 8 * B) (hk : i.2.2 = 179 * B ^ 2)
    (hw : weight i = proc i) (ht : ∑ j, proc i j = 10 * B)
    (a : Fin (numJobs i)) (ha : proc i a = 8 * B)
    (hf : SerialBatchingWeightedCompletionFeasible i) :
    ∃ A : Finset (Fin (numJobs i)), ∑ j ∈ A, proc i j = B := by
  obtain ⟨b, S, hsch, hcost⟩ := hf
  rw [hw, hk] at hcost
  let p := fun j => b j = b a
  let F := univ.filter p
  let R := univ.filter fun j => ¬p j
  let x := ∑ j ∈ F, proc i j
  let y := ∑ j ∈ R, proc i j
  have hxy : x + y = 10 * B := (sum_filter_add_sum_filter_not univ p (proc i)).trans ht
  have hx : 8 * B ≤ x := ha ▸ (single_le_sum (f := proc i) (fun _ _ => Nat.zero_le _)
    (show a ∈ F from mem_filter.mpr ⟨mem_univ _, rfl⟩))
  have hfirst (j) : b a ≤ b j := by
    by_contra! h
    have hstart := hsch j a h
    unfold batchCompletion at hstart
    have hc : 24 * B ≤ completion i b S a := by
      change 24 * B ≤ S (b a) + i.1 + x
      omega
    have hsingle := single_le_sum (f := fun j => proc i j * completion i b S j)
      (fun _ _ => Nat.zero_le _) (mem_univ a)
    rw [ha] at hsingle
    have hbad := (Nat.mul_le_mul_left (8 * B) hc).trans (hsingle.trans hcost)
    nlinarith only [hbad, Nat.mul_pos hB hB]
  have hfinish : i.1 + x ≤ batchCompletion i b S (b a) :=
    Nat.add_le_add_right (Nat.le_add_left _ _) _
  have hF := cost_lower (b := b) (S := S) F (i.1 + x) (by
    intro j hj
    have he : b j = b a := (mem_filter.mp hj).2
    unfold completion
    rw [he]
    exact hfinish)
  have hR := tail_cost hsch R (i.1 + x) (by
    intro j hj
    exact hfinish.trans (hsch a j (lt_of_le_of_ne (hfirst j) (Ne.symm (mem_filter.mp hj).2))))
    (show y ≤ i.1 by omega)
  rw [← sum_filter_add_sum_filter_not univ p] at hcost
  have bound : x * (i.1 + x) + y * (i.1 + x + i.1 + y) ≤ 179 * B ^ 2 :=
    (Nat.add_le_add hF hR).trans hcost
  rw [hs] at bound
  refine ⟨R, ?_⟩
  change y = B
  rcases lt_trichotomy y B with h | h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
    rw [hd] at hxy bound
    have he : x = 9 * y + 10 * (d + 1) := by omega
    rw [he] at bound
    nlinarith only [bound, Nat.zero_le d, Nat.zero_le (d ^ 2)]
  · exact h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
    rw [hd] at hxy bound
    have he : x + (d + 1) = 9 * B := by omega
    nlinarith only [bound, congrArg (fun u => u * x) he, congrArg (fun u => u * B) he,
      Nat.zero_le d, Nat.zero_le (d ^ 2)]

private theorem two_batches {i : SerialBatchingWeightedCompletionInstance} {B : ℕ}
    (hs : i.1 = 8 * B) (hk : i.2.2 = 179 * B ^ 2)
    (hw : weight i = proc i) (ht : ∑ j, proc i j = 10 * B)
    (A : Finset (Fin (numJobs i))) (hA : ∑ j ∈ A, proc i j = B) :
    SerialBatchingWeightedCompletionFeasible i := by
  let b := fun j => if j ∈ A then 1 else 0
  let S := fun k : ℕ => if k = 0 then 0 else 17 * B
  have h₀ : univ.filter (fun j => b j = 0) = Aᶜ := by ext; simp [b]
  have h₁ : univ.filter (fun j => b j = 1) = A := by ext; simp [b]
  have hAc : ∑ j ∈ Aᶜ, proc i j = 9 * B := by
    have := sum_add_sum_compl A (proc i)
    omega
  have hc₀ : batchCompletion i b S 0 = 17 * B := by
    rw [batchCompletion, h₀, hAc, hs]
    simp [S]; omega
  have hc₁ : batchCompletion i b S 1 = 26 * B := by
    rw [batchCompletion, h₁, hA, hs]
    simp [S]; omega
  refine ⟨b, S, ?_, ?_⟩
  · intro j k h
    by_cases hj : j ∈ A <;> by_cases hkj : k ∈ A <;> simp [b, hj, hkj] at h
    rw [show b j = 0 by simp [b, hj], hc₀, show b k = 1 by simp [b, hkj]]
    simp [S]
  · rw [hw, hk, ← sum_add_sum_compl A]
    have h₁' : ∑ j ∈ A, proc i j * completion i b S j = B * (26 * B) := by
      rw [← hA, sum_mul]
      exact sum_congr rfl fun j hj => by
        rw [completion, show b j = 1 by simp [b, hj], hc₁, hA]
    have h₀' : ∑ j ∈ Aᶜ, proc i j * completion i b S j = 9 * B * (17 * B) := by
      rw [← hAc, sum_mul]
      exact sum_congr rfl fun j hj => by
        rw [completion, show b j = 0 by simp [b, mem_compl.mp hj], hc₀]
    rw [h₁', h₀']
    exact le_of_eq (by ring)

private def padded (as : List ℕ) (t B : ℕ) : List ℕ :=
  8 * B :: (B - t) :: (B - t) :: as

-- The anchor is too large and the unpadded list too small. Exactly one pad is needed.
private theorem padded_iff (as : List ℕ) (t B : ℕ) (ht : as.sum = 2 * t) (hb : 2 * t < B) :
    (∃ s : List ℕ, s.Sublist (padded as t B) ∧ s.sum = B) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  constructor
  · rintro ⟨s, hs, he⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨u, rfl, _⟩
    · rcases List.sublist_cons_iff.mp hs with hs | ⟨u, rfl, hu⟩
      · rcases List.sublist_cons_iff.mp hs with hs | ⟨u, rfl, hu⟩
        · have := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
          omega
        · exact ⟨u, hu, by rw [List.sum_cons] at he; omega⟩
      · rcases List.sublist_cons_iff.mp hu with hu | ⟨v, rfl, _⟩
        · exact ⟨u, hu, by rw [List.sum_cons] at he; omega⟩
        · simp only [List.sum_cons] at he
          omega
    · rw [List.sum_cons] at he
      omega
  · rintro ⟨s, hs, he⟩
    exact ⟨(B - t) :: s, ((hs.cons_cons _).cons _).cons _, by rw [List.sum_cons]; omega⟩

private def gadget (as : List ℕ) (t B : ℕ) : SerialBatchingWeightedCompletionInstance :=
  (8 * B, (padded as t B).map (fun x => (x, x)), 179 * B ^ 2)

private theorem gadget_iff (as : List ℕ) (t B : ℕ) (ht : as.sum = 2 * t) (hb : 2 * t < B) :
    SerialBatchingWeightedCompletionFeasible (gadget as t B) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  let i := gadget as t B
  have hw : weight i = proc i := by
    funext j
    have hj : i.2.1.get j ∈ i.2.1 := List.get_mem _ _
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hj
    unfold weight proc
    rw [← hv]
  have hlist : (List.finRange (numJobs i)).map (proc i) = padded as t B := by
    change (List.finRange i.2.1.length).map (Prod.fst ∘ i.2.1.get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    simp [i, gadget, List.map_map, Function.comp_def]
  have htotal : ∑ j, proc i j = 10 * B := by
    rw [← List.toFinset_finRange (numJobs i), List.sum_toFinset _ (List.nodup_finRange _),
      hlist, padded, List.sum_cons, List.sum_cons, List.sum_cons]
    omega
  let a : Fin (numJobs i) := ⟨0, by simp [i, numJobs, gadget, padded]⟩
  have ha : proc i a = 8 * B := rfl
  rw [← padded_iff as t B ht hb, ← hlist,
    List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)]
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := late_jobs (B := B) (by omega) rfl rfl hw htotal a ha hf
    exact ⟨A, fun j _ => List.mem_finRange j, hA⟩
  · rintro ⟨A, -, hA⟩
    exact two_batches (B := B) rfl rfl hw htotal A hA

/-! ### Writing the instance in polynomial time -/

open BitstringEncoding ComplexityTheory Computability TM2Recursive
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool

private def scale (p : Bits) : ℕ := 2 * 2 ^ p.length

-- Subtract the little-endian payload from `scale p`: copy through the first set bit,
-- then complement the remaining bits. The extra top bit makes the result canonical.
private def padBits (seen : Bool) : Bits → Bits :=
  scan (fun s b => (s || b, [if s then !b else b]))
    (fun s => if s then [true] else [false, true]) seen

private theorem padBits_spec (s : Bool) (p : Bits) :
    bitsVal (padBits s p) + bitsVal p + s.toNat = scale p ∧
      (padBits s p).getLast? = some true := by
  induction p generalizing s with
  | nil => cases s <;> decide
  | cons b p ih =>
    have step : padBits s (b :: p) = (if s then !b else b) :: padBits (s || b) p := rfl
    rw [step, EmitSS.bitsVal_cons, EmitSS.bitsVal_cons, List.getLast?_cons]
    obtain ⟨hv, he⟩ := ih (s || b)
    rw [he]
    refine ⟨?_, rfl⟩
    unfold scale at *
    rw [List.length_cons, pow_succ]
    cases s <;> cases b <;> simp [Bool.toNat] at hv ⊢ <;> omega

private theorem padBits_encode (t : ℕ) :
    padBits false (encodeNat t) = encodeNat (scale (encodeNat t) - t) := by
  obtain ⟨hv, he⟩ := padBits_spec false (encodeNat t)
  rw [bitsVal_encodeNat] at hv
  rw [← hv, Bool.toNat_false, Nat.add_zero, Nat.add_sub_cancel,
    EmitSS.encodeNat_bitsVal _ (by simp [he])]

-- Emit a fixed number of zero bits per input bit, then the fixed high part.
private def shifted (k m : ℕ) : Bits → Bits :=
  scan (fun _ _ => ((), List.replicate k false)) (fun _ => encodeNat m) ()

private theorem shifted_encode (k m : ℕ) (hm : 0 < m) (p : Bits) :
    shifted k m p = encodeNat ((2 ^ p.length) ^ k * m) := by
  have hshift (n : ℕ) (hn : 0 < n) :
      List.replicate k false ++ encodeNat n = encodeNat (2 ^ k * n) := by
    have hlast : (List.replicate k false ++ encodeNat n).getLast? ≠ some false := by
      have hne : encodeNat n ≠ [] := fun h => by
        have := bitsVal_encodeNat n
        rw [h, EmitSS.bitsVal_nil] at this
        omega
      rw [List.getLast?_append]
      have := EmitSS.encodeNat_getLast n
      cases h : (encodeNat n).getLast? with
      | none => simp [hne] at h
      | some b => simpa [h] using this
    have h := EmitSS.encodeNat_bitsVal _ hlast
    rw [EmitSS.bitsVal_append, EmitSS.bitsVal_eq_zero (by simp), bitsVal_encodeNat,
      List.length_replicate, zero_add] at h
    exact h.symm
  induction p with
  | nil => simp [shifted, scan]
  | cons b p ih =>
    change List.replicate k false ++ shifted k m p = _
    rw [ih, hshift _ (by positivity), List.length_cons, pow_succ, mul_pow]
    congr 1
    ring

open Knapsack.Reduction (pair transform isPolyTime_transform encodeItems_encodeSS)

private def writeInstance (x : Bits) : Bits :=
  let p := field true false x
  let a := shifted 1 16 p
  let u := delimit (pair (padBits false p))
  let jobs := field true false (transform x)
  delimit a ++ (delimit (delimit (pair a) ++ (u ++ (u ++ jobs))) ++ shifted 2 716 p)

private theorem polyWriteInstance : IsPolyTime writeInstance := by
  have hp := polyField true false
  have ha : IsPolyTime (fun x => shifted 1 16 (field true false x)) :=
    hp.comp (show IsPolyTime (shifted 1 16) from polyScan _ _ _)
  have hc : IsPolyTime (fun x => shifted 2 716 (field true false x)) :=
    hp.comp (show IsPolyTime (shifted 2 716) from polyScan _ _ _)
  have hd : IsPolyTime (fun x => padBits false (field true false x)) :=
    hp.comp (show IsPolyTime (padBits false) from polyScan _ _ _)
  have job {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (fun x => delimit (pair (f x))) :=
    (polyAppend (hf.comp polyDelimit) hf).comp polyDelimit
  exact polyAppend (ha.comp polyDelimit) (polyAppend
    ((polyAppend (job ha) (polyAppend (job hd) (polyAppend (job hd)
      (isPolyTime_transform.comp hp)))).comp polyDelimit) hc)

private theorem writeInstance_encode (as : List ℕ) (t : ℕ) :
    writeInstance (encodeSS as t) = bitEncode (gadget as t (scale (encodeNat t))) := by
  have ha : shifted 1 16 (encodeNat t) = encodeNat (8 * scale (encodeNat t)) := by
    rw [shifted_encode _ _ (by decide)]
    unfold scale
    congr 1
    ring
  have hk : shifted 2 716 (encodeNat t) = encodeNat (179 * scale (encodeNat t) ^ 2) := by
    rw [shifted_encode _ _ (by decide)]
    unfold scale
    congr 1
    ring
  simp only [writeInstance, encodeSS, transform, undelimit_delimit, encodeItems_encodeSS,
    field_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, ha, hk, padBits_encode]
  rfl

open Partition

-- The first conversion always produces a canonical PARTITION instance, even on malformed
-- SUBSET-SUM strings. The reverse conversion gives precisely the doubled entries we need.
private theorem fromSubsetSumRed :
    Cslib.Complexity.PolyManyOneRed subsetSumDec serialBatchingWeightedCompletionDec := by
  refine ⟨writeInstance ∘ reduceToSubsetSum ∘ reduceFromSubsetSum,
    HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyWriteInstance), ?_⟩
  intro x
  obtain ⟨as, he⟩ : ∃ as : List ℕ, reduceFromSubsetSum x = bitEncode as := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  rw [reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, he]
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writeInstance_encode]
  have hb : 2 * as.sum < scale (encodeNat as.sum) := by
    rw [scale, BinaryNatEncoding.length_encodeNat]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide)
  have ht : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  have hw : WellFormed (gadget (as.map (· * 2)) as.sum (scale (encodeNat as.sum))) := by
    change 0 < 8 * scale (encodeNat as.sum)
    omega
  rw [Bool.eq_iff_iff, partitionDec_bitEncode, feasible_iff_doubled_sublist]
  simp only [serialBatchingWeightedCompletionDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    true_and, gadget_iff _ _ _ ht hb]

/-- **SAT reduces to SERIAL-BATCHING TOTAL WEIGHTED COMPLETION TIME.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Albers and Brucker (1993), as recorded by Baptiste and
Jouglet (2001), Table 1. -/
public theorem satDec_polyManyOneRed_serialBatchingWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serialBatchingWeightedCompletionDec := by
  exact satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans
      (vertexCoverDec_polyManyOneRed_subsetSumDec.trans fromSubsetSumRed)))

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
