/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange

/-!
# Two-processor weighted completion time belongs to NP

`twoProcessorTaskSizeWeightedCompletion_mem_NP` checks the load at each listed start.
Zero-weight tasks can wait until all positive-weight tasks have finished.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := TwoProcessorTaskSizeWeightedCompletionInstance
private abbrev Job (i : Input) := Fin i.1.1.length
private abbrev Bits := List Bool

private def cost (i : Input) (s : Job i → ℕ) :=
  ∑ j, weight i j * (s j + (i.1.1.get j).1)

private def active (i : Input) (s : Job i → ℕ) (t : ℕ) :=
  Finset.univ.filter fun j => 0 < weight i j ∧ s j ≤ t ∧ t < s j + (i.1.1.get j).1

private def load (i : Input) (s : Job i → ℕ) (t : ℕ) :=
  ∑ j ∈ active i s t, (i.1.1.get j).2

private theorem deadline {i : Input} {s : Job i → ℕ} (h : cost i s ≤ i.1.2)
    (j : Job i) (hj : 0 < weight i j) : s j + (i.1.1.get j).1 ≤ i.1.2 :=
  (Nat.le_mul_of_pos_left _ hj).trans
    ((Finset.single_le_sum (f := fun k => weight i k * (s k + (i.1.1.get k).1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h)

private theorem load_bound {i : Input} {s : Job i → ℕ}
    (h : ∀ j, load i s (s j) ≤ 2) (t : ℕ) : load i s t ≤ 2 := by
  by_cases he : (active i s t).Nonempty
  · obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (active i s t) s he
    have ht := (Finset.mem_filter.mp hj).2.2.1
    apply le_trans _ (h j)
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨hu, hw, _, hk'⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hu, hw, hm k hk, ht.trans_lt hk'⟩
  · simp [load, Finset.not_nonempty_iff_eq_empty.mp he]

private theorem restore {i : Input} (hw : WellFormed i) (s : Job i → ℕ)
    (hc : cost i s ≤ i.1.2) (hl : ∀ j, load i s (s j) ≤ 2) :
    TwoProcessorTaskSizeWeightedCompletionFeasible i := by
  let m := ∑ j : Job i, (i.1.1.get j).1
  let r (j : Job i) := if 0 < weight i j then s j else i.1.2 + j.val * m
  have sep (j k : Job i) (hj : ¬0 < weight i j) (hk : ¬0 < weight i k)
      (h : j < k) : r j + (i.1.1.get j).1 ≤ r k := by
    have hp : (i.1.1.get j).1 ≤ m := Finset.single_le_sum (f := fun a => (i.1.1.get a).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hm := Nat.mul_le_mul_right m (show j.val + 1 ≤ k.val from h)
    rw [Nat.succ_mul] at hm
    simp only [r, ite_eq_right hj, ite_eq_right hk]
    omega
  refine ⟨r, ?_, le_trans (le_of_eq ?_) hc⟩
  · intro t
    let a := Finset.univ.filter fun j => r j ≤ t ∧ t < r j + (i.1.1.get j).1
    change ∑ j ∈ a, (i.1.1.get j).2 ≤ 2
    by_cases ht : t < i.1.2
    · apply le_trans _ (load_bound hl t)
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨hu, h₁, h₂⟩ := Finset.mem_filter.mp hj
      by_cases hp : 0 < weight i j
      · simp only [r, ite_eq_left hp] at h₁ h₂
        exact Finset.mem_filter.mpr ⟨hu, hp, h₁, h₂⟩
      · simp only [r, ite_eq_right hp] at h₁
        omega
    have zero (j) (hj : j ∈ a) : ¬0 < weight i j := by
      intro hp
      have he := (Finset.mem_filter.mp hj).2.2
      simp only [r, ite_eq_left hp] at he
      exact ht (he.trans_le (deadline hc j hp))
    have noLt (j k) (hj : j ∈ a) (hk : k ∈ a) : ¬j < k := by
      intro h
      exact (Nat.not_lt_of_le (Finset.mem_filter.mp hk).2.1)
        ((Finset.mem_filter.mp hj).2.2.trans_le (sep j k (zero j hj) (zero k hk) h))
    by_cases ha : a.Nonempty
    · obtain ⟨j, hj⟩ := ha
      have he : a = {j} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj, fun k hk => le_antisymm (le_of_not_gt (noLt j k hj hk))
          (le_of_not_gt (noLt k j hk hj))⟩
      rw [he, Finset.sum_singleton]
      exact (hw.1 _ (i.1.1.get_mem j)).2
    · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 < weight i j
    · simp [r, hp]
    · simp [Nat.eq_zero_of_not_pos hp]

private theorem trim {i : Input} (hf : TwoProcessorTaskSizeWeightedCompletionFeasible i) :
    ∃ s : Job i → ℕ, (∀ j, s j ≤ i.1.2) ∧ cost i s ≤ i.1.2 ∧ ∀ j, load i s (s j) ≤ 2 := by
  obtain ⟨r, hr, hc⟩ := hf
  let s (j : Job i) := if 0 < weight i j then r j else 0
  refine ⟨s, ?_, le_trans (le_of_eq ?_) hc, ?_⟩
  · intro j
    unfold s
    split
    · rename_i hp
      exact (Nat.le_add_right _ _).trans (deadline (s := r) hc j hp)
    · exact Nat.zero_le _
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hp : 0 < weight i j
    · simp [s, hp]
    · simp [Nat.eq_zero_of_not_pos hp]
  · intro j
    apply le_trans _ (hr (s j))
    apply Finset.sum_le_sum_of_subset
    intro k hk
    obtain ⟨hu, hp, h⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hu, by simpa only [show s k = r k from ite_eq_left hp] using h⟩

-- The target field of the PARTITION reduction sums a framed list of naturals.
private theorem polyTotal {f : Bits → ℕ → ℕ} {n : Bits → Bits}
    (h : IsPolyTime fun x => (List.range (n x).length).flatMap fun j =>
      delimit (encodeNat (f x j))) :
    IsPolyTime fun x => encodeNat (∑ j : Fin (n x).length, f x j.val) := by
  have hp := h.comp (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert hp using 2 with x
  have enc (l : List ℕ) :
      (l.flatMap fun j => delimit (encodeNat (f x j))) = bitEncode (l.map (f x)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, ih]
      rfl
  simp only [Function.comp_apply, enc, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  rw [← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

private theorem polyIndex {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime fun x => encodeNat (a x).length := by
  have h := polyTotal (f := fun _ _ => 1) (n := a)
    (polyTabulate ha (polyConst []) (f := fun _ _ => delimit (encodeNat 1))
      (polyConst _))
  simpa using h

private theorem polySum {f : Bits → ℕ → ℕ} {n c : Bits → Bits}
    (hn : IsPolyTime n) (hc : IsPolyTime c)
    (hf : IsPolyTime fun s => encodeNat (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => encodeNat (∑ j : Fin (n x).length, f (c x) j.val) := by
  apply polyTotal (n := n) (f := fun x j => f (c x) j)
  have h := polyTabulate hn hc (f := fun a b => delimit (encodeNat (f b a.length)))
    (hf.comp polyDelimit)
  simpa only [List.length_replicate] using h

private theorem marks_length {x : Bits} {l : List ℕ} (h : bitDecode x = some l) :
    (frameMarks x).length = l.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some bitDecode hm]

private def tasks (x : Bits) := firstFrame (firstFrame x)
private def limit (x : Bits) := afterFrame (firstFrame x)
private def entry (l : Bits) (j : ℕ) := frameAt (encodeNat j) l

private def payment (p : Bits) (j : ℕ) :=
  decodeNat (entry (afterFrame (firstFrame p)) j) *
    (decodeNat (entry (afterFrame p) j) + decodeNat (firstFrame (entry (tasks (firstFrame p)) j)))

private def demand (q : Bits) (j : ℕ) :=
  let p := firstFrame q
  let t := decodeNat (afterFrame q)
  let a := entry (tasks (firstFrame p)) j
  let s := decodeNat (entry (afterFrame p) j)
  if 0 < decodeNat (entry (afterFrame (firstFrame p)) j) ∧ s ≤ t ∧
      t < s + decodeNat (firstFrame a) then decodeNat (afterFrame a) else 0

private def capacity (p t : Bits) :=
  !(decide (2 < ∑ j : Fin (frameMarks (afterFrame p)).length,
    demand (delimit p ++ t) j.val))

private def sizes (_ a : Bits) :=
  decide (0 < decodeNat (afterFrame a)) && !decide (2 < decodeNat (afterFrame a))

private def raw (x w : Bits) :=
  let n := frameMarks w
  frameCountEq (encodeNat n.length) (tasks x) &&
    frameCountEq (encodeNat n.length) (afterFrame x) &&
    allF sizes [] (tasks x) &&
    !decide (decodeNat (limit x) < ∑ j : Fin n.length, payment (delimit x ++ w) j.val) &&
    allF capacity (delimit x ++ w) w

private def verify (p : Bits × Bits) :=
  (bitDecode (α := Input) p.1).isSome && (bitDecode (α := List ℕ) p.2).isSome && raw p.1 p.2

private theorem polyPayment :
    IsPolyTime fun s => encodeNat (payment (afterFrame s) (firstFrame s).length) := by
  have j := polyIndex polyFirstFrame
  have x := polyAfterFrame.comp polyFirstFrame
  have a := polyFrameAt j ((x.comp polyFirstFrame).comp polyFirstFrame)
  have b := polyFrameAt j (polyAfterFrame.comp polyAfterFrame)
  have w := polyFrameAt j (x.comp polyAfterFrame)
  simpa only [payment, entry, tasks, Function.comp_def, decode_encodeNat] using
    polyEncodeMul w (polyEncodeAdd b (a.comp polyFirstFrame))

private theorem polyDemand :
    IsPolyTime fun s => encodeNat (demand (afterFrame s) (firstFrame s).length) := by
  have j := polyIndex polyFirstFrame
  have p := polyAfterFrame.comp polyFirstFrame
  have t := polyAfterFrame.comp polyAfterFrame
  have x := p.comp polyFirstFrame
  have a := polyFrameAt j ((x.comp polyFirstFrame).comp polyFirstFrame)
  have b := polyFrameAt j (p.comp polyAfterFrame)
  have w := polyFrameAt j (x.comp polyAfterFrame)
  have z := polyConst (encodeNat 0)
  have g := combine Bool.and (polyNatLt z w) (combine Bool.and (polyNotB (polyNatLt t b))
    (polyNatLt t (polyEncodeAdd b (a.comp polyFirstFrame))))
  have h := polyIte g (polyEncodeAdd (a.comp polyAfterFrame) z) z
  convert h using 2 with s
  simp only [demand, decode_encodeNat, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt, add_zero]
  split
  · rename_i hg
    exact (ite_eq_left hg).symm
  · rename_i hg
    exact (ite_eq_right hg).symm

private theorem polyCapacity :
    IsPolyTime fun s => capacity (firstFrame s) (afterFrame s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have h := polySum (f := demand) ((polyFirstFrame.comp polyAfterFrame).comp hm)
    (polyPack polyFirstFrame polyAfterFrame) polyDemand
  simpa only [capacity, Function.comp_def, decode_encodeNat] using
    polyNotB (polyNatLt (polyConst (encodeNat 2)) h)

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have n := hw.comp hm
  have a := (hx.comp polyFirstFrame).comp polyFirstFrame
  have k := (hx.comp polyFirstFrame).comp polyAfterFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have sz : IsPolyTime fun s => sizes (firstFrame s) (afterFrame s) := by
    simpa only [sizes, Function.comp_def, decode_encodeNat] using
      combine Bool.and (polyNatLt (polyConst (encodeNat 0)) b)
        (polyNotB (polyNatLt (polyConst (encodeNat 2)) b))
  have pay := polySum (f := payment) n (polyPack hx hw) polyPayment
  have budget := polyNotB (polyNatLt k pay)
  simp only [decode_encodeNat] at budget
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyIndex n) a) (polyFrameCountEq (polyIndex n) (hx.comp polyAfterFrame)))
    (polyAllF (P := sizes) sz (polyConst []) a)) budget)
    (polyAllF (P := capacity) polyCapacity (polyPack hx hw) hw)

private theorem polyVerify : IsPolyTime verify := by
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  have ns := polyDecodable_list polyDecodable_nat
  have jobs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod jobs polyDecodable_nat) ns
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (ns _ w)) (polyRaw x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem readEntry {α : Type} [BitstringEncoding α] {l : List α} {x : Bits}
    (h : bitDecode x = some l) (j : ℕ) (hj : j < l.length) :
    bitDecode (entry x j) = some l[j] := by
  simpa only [entry, decode_encodeNat] using
    frameAt_decode h (j := encodeNat j) (by rwa [decode_encodeNat])

private theorem raw_lengths {x w : Bits} {i : Input} {l : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some l) (h : raw x w = true) :
    i.1.1.length = l.length ∧ i.2.length = i.1.1.length := by
  obtain ⟨hi, hb⟩ := decode_pair_fields hx
  have ha := (decode_pair_fields hi).1
  simp only [raw, tasks, Bool.and_eq_true, frameCountEq_decode ha, frameCountEq_decode hb,
    marks_length hw, decode_encodeNat, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2.trans h.1.1.1.1.symm⟩

private theorem raw_iff {x w : Bits} {i : Input} {s : Job i → ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn s))
    (hn : i.2.length = i.1.1.length) :
    raw x w = true ↔ WellFormed i ∧ cost i s ≤ i.1.2 ∧ ∀ j, load i s (s j) ≤ 2 := by
  obtain ⟨hi, hb⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields hi
  have bound : decodeNat (limit x) = i.1.2 := Option.some.inj hk
  have len : (frameMarks w).length = i.1.1.length := (marks_length hw).trans List.length_ofFn
  have start (j : Job i) : decodeNat (entry w j.val) = s j := by
    have h := readEntry hw j.val (by simp)
    rw [List.getElem_ofFn] at h
    exact Option.some.inj h
  have wt (j : Job i) : decodeNat (entry (afterFrame x) j.val) = weight i j := by
    have hj : j.val < i.2.length := hn.symm ▸ j.isLt
    rw [weight, List.getD_eq_getElem _ _ hj]
    exact Option.some.inj (readEntry hb j.val hj)
  have job (j : Job i) :
      decodeNat (firstFrame (entry (tasks x) j.val)) = (i.1.1.get j).1 ∧
      decodeNat (afterFrame (entry (tasks x) j.val)) = (i.1.1.get j).2 := by
    obtain ⟨hp, hd⟩ := decode_pair_fields (readEntry ha j.val j.isLt)
    exact ⟨Option.some.inj hp, Option.some.inj hd⟩
  have pay : (∑ j : Job i, payment (delimit x ++ w) j.val) = cost i s := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [payment, firstFrame_delimit, afterFrame_delimit, wt j, start j, (job j).1]
  have cap : allF capacity (delimit x ++ w) w =
      (List.ofFn s).all (fun t => !decide (2 < load i s t)) := by
    apply allF_decode hw
    intro b t ht
    have et : decodeNat b = t := Option.some.inj ht
    have eq : (∑ j : Job i, demand (delimit (delimit x ++ w) ++ b) j.val) = load i s t := by
      rw [load, active, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp only [demand, firstFrame_delimit, afterFrame_delimit, et, wt j, start j,
        (job j).1, (job j).2]
    rw [capacity, afterFrame_delimit, len, eq]
  have sz : allF sizes [] (tasks x) =
      i.1.1.all (fun a => decide (0 < a.2) && !decide (2 < a.2)) := by
    apply allF_decode ha
    intro b a h
    have e : decodeNat (afterFrame b) = a.2 := Option.some.inj (decode_pair_fields h).2
    rw [sizes, e]
  have count : frameCountEq (encodeNat (frameMarks w).length) (tasks x) = true := by
    simp [tasks, frameCountEq_decode ha, len, decode_encodeNat]
  unfold raw
  dsimp only
  rw [count, sz, cap, frameCountEq_decode hb, len, decode_encodeNat, pay, bound]
  simp [WellFormed, TwoProcessorTaskSizeTotalCompletion.WellFormed, hn, List.mem_ofFn,
    and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {s : Job i → ℕ} (hs : ∀ j, s j ≤ i.1.2) :
    (bitEncode (List.ofFn s)).length ≤ x.length * (2 * (x.length + 1) + 1) := by
  have hi := (decode_pair_fields hx).1
  have hn := decoded_fst_list_length_le hi
  have hb := length_frames x
  have hk : decodeNat (limit x) = i.1.2 := Option.some.inj (decode_pair_fields hi).2
  have hk' : i.1.2.size ≤ x.length + 1 := by
    rw [← hk, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have hl := length_afterFrame_le (firstFrame x)
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
    unfold limit
    omega
  apply le_trans (list_nat_encode_length_le _ (x.length + 1) ?_)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ (hn.trans (by omega))
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size (hs j)).trans hk'

end Helpers

open BitstringEncoding

/-- **TWO-PROCESSOR TASKS, TOTAL WEIGHTED COMPLETION TIME `P2|size_i|Σw_iC_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTaskSizeWeightedCompletion_mem_NP :
    twoProcessorTaskSizeWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  open Polynomial in
    refine ⟨X * (C 2 * (X + 1) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorTaskSizeWeightedCompletionDec, hx, verify]
  | some i =>
    simp only [twoProcessorTaskSizeWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨s, hs, hc, hl⟩ := trim hf
      refine ⟨bitEncode (List.ofFn s), by simpa using short hx hs, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (raw_iff hx (bitDecode_bitEncode (List.ofFn s)) hi.2).mpr ⟨hi, hc, hl⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨l, hw⟩ := Option.isSome_iff_exists.mp hv.1.2
      obtain ⟨he, hn⟩ := raw_lengths hx hw hv.2
      let s (j : Job i) := l.get (Fin.cast he j)
      have el : l = List.ofFn s := List.ext_getElem (by simpa using he.symm)
        (by intros; simp [s])
      rw [el] at hw
      obtain ⟨hi, hc, hl⟩ := (raw_iff hx hw hn).mp hv.2
      exact ⟨hi, restore hi s hc hl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
