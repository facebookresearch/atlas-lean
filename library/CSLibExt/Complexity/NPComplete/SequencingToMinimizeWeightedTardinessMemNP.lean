/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sequencing to minimize weighted tardiness belongs to NP

The certificate gives the job count, a list covering the job indices, start times and
weighted tardiness allowances, all in binary. Checking zero and closure under successor
makes the index loop exhaustive, even if two jobs have identical data. For each job we
compare its finish with every later start and check its allowance by moving the weighted
deadline to the other side of the inequality. The target of the PARTITION reduction sums
the allowances. Since weights are positive, no start need exceed its deadline plus the
budget, giving a quadratic bit bound without restricting idle time separately.

The polynomial-time many-one reduction
from SAT (`Cslib.CookLevin.satDec`), `satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness`,
is proved in `CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Input := SequencingToMinimizeWeightedTardinessInstance
private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ

private def every (P : Bits → ℕ → Bool) (c js : Bits) :=
  allF (fun y j => P y (decodeNat j)) c js

private theorem every_eq {js : Bits} {l : List ℕ} (h : bitDecode js = some l)
    (P : Bits → ℕ → Bool) (c : Bits) : every P c js = l.all (P c) := by
  apply allF_decode h
  intro b a ha
  rw [show decodeNat b = a from Option.some.inj ha]

private def containsIndex (j js : Bits) :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) j js

private def nextIndex (c : Bits) (j : ℕ) :=
  decide (j < decodeNat (firstFrame c)) &&
    (decide (j + 1 = decodeNat (firstFrame c)) || containsIndex (encodeNat (j + 1)) (afterFrame c))

private def covers (n js : Bits) :=
  (decide (decodeNat n = 0) || containsIndex [] js) && every nextIndex (delimit n ++ js) js

private theorem covers_iff {js : Bits} {l : List ℕ} (h : bitDecode js = some l) (n : Bits) :
    covers n js = true ↔ ∀ j, j ∈ l ↔ j < decodeNat n := by
  have mem (a : Bits) : containsIndex a js = true ↔ decodeNat a ∈ l := by
    unfold containsIndex
    rw [anyF_decode (Q := fun b => decide (decodeNat a = b)) h (by
      intro b k hb
      rw [show decodeNat b = k from Option.some.inj hb])]
    simp
  simp only [covers, every_eq h, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    mem, List.all_eq_true, nextIndex, firstFrame_delimit, afterFrame_delimit,
    decode_encodeNat, show decodeNat [] = 0 from rfl]
  constructor
  · rintro ⟨h0, hs⟩ j
    refine ⟨fun hj => (hs j hj).1, ?_⟩
    induction j with
    | zero => intro hj; exact h0.resolve_left (by omega)
    | succ j ih => intro hj; exact (hs j (ih (by omega))).2.resolve_left (by omega)
  · intro hl
    simp only [hl]
    exact ⟨by omega, fun j hj => ⟨hj, by omega⟩⟩

private def lookup (j : ℕ) (xs : Bits) := frameAt (encodeNat j) xs

-- The context gives the current index, its start and finish, and the start table.
private def separate (c : Bits) (k : ℕ) :=
  let r := afterFrame c
  let t := lookup k (afterFrame (afterFrame r))
  decide (decodeNat (firstFrame c) = k) || decide (decodeNat t < decodeNat (firstFrame r)) ||
    !decide (decodeNat t < decodeNat (firstFrame (afterFrame r)))

-- The context gives the input jobs followed by the three certificate lists.
private def checkJob (c : Bits) (j : ℕ) :=
  let a := lookup j (firstFrame c)
  let w := decodeNat (firstFrame (afterFrame a))
  let d := decodeNat (afterFrame (afterFrame a))
  let len := decodeNat (firstFrame a)
  let tables := afterFrame (afterFrame c)
  let s := lookup j (firstFrame tables)
  let finish := decodeNat s + len
  let charge := decodeNat (lookup j (afterFrame tables))
  decide (0 < len) && decide (0 < w) && decide (0 < d) &&
    !decide (charge + d * w < finish * w) &&
    every separate (delimit (encodeNat j) ++ (delimit s ++
      (delimit (encodeNat finish) ++ firstFrame tables))) (firstFrame (afterFrame c))

private def check (x y : Bits) :=
  let n := firstFrame y
  let tables := afterFrame (afterFrame y)
  let budget := afterFrame x
  let total := firstFrame (Partition.reduceToSubsetSum (afterFrame tables))
  frameCountEq n (firstFrame x) && frameCountEq n (firstFrame tables) &&
    frameCountEq n (afterFrame tables) && covers n (firstFrame (afterFrame y)) &&
    decide (0 < decodeNat budget) && !decide (decodeNat budget < decodeNat total) &&
    every checkJob (delimit (firstFrame x) ++ afterFrame y) (firstFrame (afterFrame y))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    check q.1 q.2

private def cost (i : Input) (s : Task i → ℕ) (j : Task i) :=
  (s j + taskLength i j - deadline i j) * weight i j

private theorem jobs_iff {i : Input} {s b : Task i → ℕ} {jobs js ss bs : Bits} {l : List ℕ}
    (hi : bitDecode jobs = some i.1) (hj : bitDecode js = some l)
    (hs : bitDecode ss = some (List.ofFn s)) (hb : bitDecode bs = some (List.ofFn b))
    (hl : ∀ j, j ∈ l ↔ j < i.1.length) :
    every checkJob (delimit jobs ++ (delimit js ++ (delimit ss ++ bs))) js = true ↔
      ∀ j : Task i, (0 < taskLength i j ∧ 0 < weight i j ∧ 0 < deadline i j) ∧
        cost i s j ≤ b j ∧ ∀ k, j = k ∨ s k < s j ∨ s j + taskLength i j ≤ s k := by
  have loop (P : Bits → ℕ → Bool) (c : Bits) :
      every P c js = true ↔ ∀ j : Task i, P c j.val = true := by
    rw [every_eq hj, List.all_eq_true]
    simp only [hl, Fin.forall_iff]
  have get {α : Type} [BitstringEncoding α] {xs : Bits} {f : Task i → α}
      (h : bitDecode xs = some (List.ofFn f)) (j : Task i) :
      bitDecode (lookup j.val xs) = some (f j) := by
    have h' := frameAt_decode h (j := encodeNat j.val) (by simp)
    simpa [lookup, decode_encodeNat] using h'
  rw [loop]
  apply forall_congr'
  intro j
  have ha := get (f := i.1.get) (by simpa using hi) j
  obtain ⟨hp, hr⟩ := decode_pair_fields ha
  obtain ⟨hw, hd⟩ := decode_pair_fields hr
  have start (k : Task i) : decodeNat (lookup k.val ss) = s k := Option.some.inj (get hs k)
  have charge : decodeNat (lookup j.val bs) = b j := Option.some.inj (get hb j)
  simp only [checkJob, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, loop,
    separate, decode_encodeNat, start, charge, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, cost, Nat.sub_mul, Nat.sub_le_iff_le_add,
    taskLength, weight, deadline, Option.some.inj hp, Option.some.inj hw, Option.some.inj hd,
    Fin.val_inj, and_assoc, or_assoc]

private theorem check_iff {x y : Bits} {i : Input} {n : ℕ} {l : List ℕ} {s b : Task i → ℕ}
    (hx : bitDecode x = some i)
    (hy : bitDecode y = some (n, l, List.ofFn s, List.ofFn b)) :
    check x y = true ↔ i.1.length = n ∧ (∀ j, j ∈ l ↔ j < i.1.length) ∧
      WellFormed i ∧ IsOneProcessorSchedule (taskLength i) s ∧
      (∀ j, cost i s j ≤ b j) ∧ ∑ j, b j ≤ i.2 := by
  obtain ⟨hi, hk⟩ := decode_pair_fields hx
  obtain ⟨hn, hr⟩ := decode_pair_fields hy
  obtain ⟨js, r, he, hj, hsb⟩ := decoded_pair_parts hr
  obtain ⟨ss, bs, rfl, hs, hb⟩ := decoded_pair_parts hsb
  have htotal : decodeNat (firstFrame (Partition.reduceToSubsetSum bs)) = ∑ j, b j := by
    simp [Partition.reduceToSubsetSum, hb, Cslib.Complexity.Karp.encodeSS, decode_encodeNat,
      List.sum_ofFn]
  simp only [check, he, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    frameCountEq_decode hi, frameCountEq_decode hs, frameCountEq_decode hb, covers_iff hj,
    List.length_ofFn, Option.some.inj hn, Option.some.inj hk, decide_eq_true_eq, htotal,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_assoc]
  by_cases h : i.1.length = n
  · subst n
    simp only [true_and]
    refine and_congr_right fun hl => ?_
    rw [jobs_iff hi hj hs hb hl]
    constructor
    · rintro ⟨hk', ht, hrow⟩
      refine ⟨⟨List.forall_mem_iff_get.mpr (fun j => (hrow j).1), hk'⟩, ⟨?_, ?_⟩,
        fun j => (hrow j).2.1, ht⟩
      · intro j k heq
        have := (hrow j).1.1
        rcases (hrow j).2.2 k with heq' | hlt | hle
        · exact heq'
        · omega
        · omega
      · intro k j hlt
        rcases (hrow j).2.2 k with heq | hlt' | hle
        · subst k; omega
        · omega
        · exact hle
    · rintro ⟨⟨hw, hk'⟩, ⟨hinj, hsep⟩, hc, ht⟩
      refine ⟨hk', ht, fun j => ⟨hw _ (List.get_mem _ j), hc j, fun k => ?_⟩⟩
      rcases lt_trichotomy (s k) (s j) with hlt | heq | hgt
      · exact .inr (.inl hlt)
      · exact .inl (hinj heq.symm)
      · exact .inr (.inr (hsep k j hgt))
  · simp [h]

/-! ### Running time on arbitrary bit strings -/

private theorem polyEvery {P : Bits → ℕ → Bool}
    (hp : IsPolyTime fun z => P (firstFrame z) (decodeNat (afterFrame z)))
    {c js : Bits → Bits} (hc : IsPolyTime c) (hj : IsPolyTime js) :
    IsPolyTime fun z => every P (c z) (js z) :=
  polyAllF (P := fun y j => P y (decodeNat j)) hp hc hj

private theorem polyCovers {n js : Bits → Bits} (hn : IsPolyTime n) (hj : IsPolyTime js) :
    IsPolyTime fun z => covers (n z) (js z) := by
  have mem {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun z => containsIndex (a z) (b z) :=
    polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y))
      (polyNatEq polyFirstFrame polyAfterFrame) ha hb
  have succ : IsPolyTime fun z => encodeNat (decodeNat (afterFrame z) + 1) := by
    simpa only [decode_encodeNat] using polyEncodeAdd polyAfterFrame (polyConst (encodeNat 1))
  have count := polyFirstFrame.comp polyFirstFrame
  have step := combine Bool.and (polyNatLt polyAfterFrame count)
    (combine Bool.or (polyNatEq succ count) (mem succ (polyFirstFrame.comp polyAfterFrame)))
  refine combine Bool.and (combine Bool.or (polyNatEq hn (polyConst []))
    (mem (polyConst []) hj)) (polyEvery (P := nextIndex) ?_ (polyPack hn hj) hj)
  simpa only [decode_encodeNat, nextIndex, Function.comp_apply] using step

private theorem polyIndex : IsPolyTime fun z => encodeNat (decodeNat (afterFrame z)) := by
  simpa only [Function.comp_def, normalizeNat_eq_encode_decode] using
    polyAfterFrame.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem polySeparate : IsPolyTime fun z =>
    separate (firstFrame z) (decodeNat (afterFrame z)) := by
  have r := polyFirstFrame.comp polyAfterFrame
  have rest := r.comp polyAfterFrame
  have t := polyFrameAt polyIndex (rest.comp polyAfterFrame)
  exact combine Bool.or (combine Bool.or (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    polyAfterFrame) (polyNatLt t (r.comp polyFirstFrame)))
    (polyNotB (polyNatLt t (rest.comp polyFirstFrame)))

private theorem polyJob : IsPolyTime fun z =>
    checkJob (firstFrame z) (decodeNat (afterFrame z)) := by
  have a := polyFrameAt polyIndex (polyFirstFrame.comp polyFirstFrame)
  have len := a.comp polyFirstFrame
  have w := (a.comp polyAfterFrame).comp polyFirstFrame
  have d := (a.comp polyAfterFrame).comp polyAfterFrame
  have lists := polyFirstFrame.comp polyAfterFrame
  have tables := lists.comp polyAfterFrame
  have starts := tables.comp polyFirstFrame
  have s := polyFrameAt polyIndex starts
  have finish := polyEncodeAdd s len
  have charge := polyFrameAt polyIndex (tables.comp polyAfterFrame)
  have positive := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) len)
    (polyNatLt (polyConst []) w)) (polyNatLt (polyConst []) d)
  have payment := polyNotB (polyNatLt (polyEncodeAdd charge (polyEncodeMul d w))
    (polyEncodeMul finish w))
  have others := polyEvery (P := separate) polySeparate
    (polyPack polyIndex (polyPack s (polyPack finish starts))) (lists.comp polyFirstFrame)
  simpa only [Function.comp_apply, decode_encodeNat, checkJob, lookup,
    show decodeNat [] = 0 from rfl] using!
    combine Bool.and (combine Bool.and positive payment) others

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have y := polyAfterFrame.comp bits
  have jobs := x.comp polyFirstFrame
  have n := y.comp polyFirstFrame
  have rest := y.comp polyAfterFrame
  have js := rest.comp polyFirstFrame
  have tables := rest.comp polyAfterFrame
  have bs := tables.comp polyAfterFrame
  have budget := x.comp polyAfterFrame
  have total := (bs.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame
  have lengths := combine Bool.and (combine Bool.and (polyFrameCountEq n jobs)
    (polyFrameCountEq n (tables.comp polyFirstFrame))) (polyFrameCountEq n bs)
  have inputs := combine Bool.and (combine Bool.and lengths (polyCovers n js))
    (polyNatLt (polyConst []) budget)
  have checks : IsPolyTime fun z => check (StreamScan.unframeBits (firstFrame z))
      (StreamScan.unframeBits (afterFrame z)) :=
    combine Bool.and (combine Bool.and inputs (polyNotB (polyNatLt budget total)))
      (polyEvery (P := checkJob) polyJob (polyPack jobs rest) js)
  have nat := polyDecodable_nat
  have list := polyDecodable_list nat
  have inst : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat))) nat
  have cert : PolyDecodable Certificate :=
    polyDecodable_prod nat (polyDecodable_prod list (polyDecodable_prod list list))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ y)) checks) ?_
  rintro ⟨u, v⟩
  simp only [verify, Function.comp_apply,
    show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

/-! ### Size and correctness of the certificate -/

private def witness (i : Input) (s : Task i → ℕ) : Certificate :=
  (i.1.length, List.range i.1.length, List.ofFn s, List.ofFn (cost i s))

private theorem witness_bound {x : Bits} {i : Input} {s : Task i → ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (ht : ∑ j, cost i s j ≤ i.2) :
    (bitEncode (witness i s)).length ≤ 20 * (x.length + 1) ^ 2 := by
  have size {a : ℕ} {u : Bits} (hu : bitDecode u = some a) : a.size ≤ u.length + 1 := by
    simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
      show decodeNat u = a from Option.some.inj hu] using length_normalizeNat_le u
  have hn := decoded_fst_list_length_le hx
  have hcount : i.1.length.size ≤ x.length := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hk := (size (decode_pair_fields hx).2).trans (Nat.succ_le_succ (length_afterFrame_le x))
  have due (j : Task i) : (deadline i j).size ≤ x.length + 1 := by
    let width (a : ℕ × ℕ × ℕ) := a.2.2.size - 1
    have small (u : Bits) (a : ℕ × ℕ × ℕ) (h : bitDecode u = some a) : width a ≤ u.length := by
      have hd := size (decode_pair_fields (decode_pair_fields h).2).2
      exact Nat.sub_le_iff_le_add.mpr (hd.trans (Nat.succ_le_succ
        ((length_afterFrame_le _).trans (length_afterFrame_le u))))
    have sum := sum_le_of_decode width small (decode_pair_fields hx).1
    have hj : width (i.1.get j) ≤ (firstFrame x).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))).trans sum
    have := length_frames x
    unfold deadline
    unfold width at hj
    omega
  have paid (j : Task i) : cost i s j ≤ i.2 :=
    (Finset.single_le_sum (f := cost i s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ht
  have starts (j : Task i) : (s j).size ≤ x.length + 2 := by
    have hpos : 0 < weight i j := (hw.1 _ (List.get_mem _ j)).2.1
    have hlo := (Nat.le_mul_of_pos_right _ hpos).trans (paid j)
    have hd := Nat.size_le.mp (due j)
    have hb := Nat.size_le.mp hk
    rw [Nat.size_le, pow_succ]
    omega
  have table (f : Task i → ℕ) (hf : ∀ j, (f j).size ≤ x.length + 2) :
      (bitEncode (List.ofFn f)).length ≤ i.1.length * (2 * (x.length + 2) + 1) := by
    refine (list_nat_encode_length_le (List.ofFn f) (x.length + 2) ?_).trans (by simp)
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hf j
  have hs := table s starts
  have hc := table (cost i s) fun j => ((Nat.size_le_size (paid j)).trans hk).trans (by omega)
  have hr := bounded_nat_list_encode_length_le (List.range i.1.length) x.length
    (by simpa using hn) (fun _ hj => (List.mem_range.mp hj).trans_le hn)
  change (delimit (bitEncode i.1.length) ++ (delimit (bitEncode (List.range i.1.length)) ++
    (delimit (bitEncode (List.ofFn s)) ++ bitEncode (List.ofFn (cost i s))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right (2 * (x.length + 2) + 1) hn]

private theorem sound {x y : Bits} {i : Input} (hx : bitDecode x = some i)
    (hv : verify (x, y) = true) :
    WellFormed i ∧ SequencingToMinimizeWeightedTardinessFeasible i := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    Option.isSome_iff_exists] at hv
  obtain ⟨⟨⟨n, l, starts, charges⟩, hy⟩, h⟩ := hv
  obtain ⟨hn, hr⟩ := decode_pair_fields hy
  obtain ⟨hs, hb⟩ := decode_pair_fields (decode_pair_fields hr).2
  have lengths := h
  simp only [check, Bool.and_eq_true, frameCountEq_decode (decode_pair_fields hx).1,
    frameCountEq_decode hs, frameCountEq_decode hb, decide_eq_true_eq,
    Option.some.inj hn] at lengths
  obtain ⟨⟨⟨⟨⟨⟨hi, h₁⟩, h₂⟩, -⟩, -⟩, -⟩, -⟩ := lengths
  have tab (a : List ℕ) (ha : a.length = n) : ∃ f : Task i → ℕ, a = List.ofFn f := by
    refine ⟨fun j => a.get (j.cast (hi.trans ha.symm)), ?_⟩
    exact List.ext_getElem (by simp [ha, hi]) fun _ _ _ => by simp
  obtain ⟨s, rfl⟩ := tab starts h₁
  obtain ⟨b, rfl⟩ := tab charges h₂
  obtain ⟨-, -, hw, hsched, hc, ht⟩ := (check_iff hx hy).mp h
  refine ⟨hw, s, hsched, ?_⟩
  apply le_trans _ ht
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
    (Finset.sum_le_sum fun j _ => hc j)

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeWeightedTardiness_mem_NP :
    sequencingToMinimizeWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [sequencingToMinimizeWeightedTardinessDec, hx, verify]
  | some i =>
    simp only [sequencingToMinimizeWeightedTardinessDec, hx, decide_eq_true_eq]
    refine ⟨?_, fun ⟨_, _, hv⟩ => sound hx hv⟩
    rintro ⟨hw, s, hs, ht⟩
    rw [Finset.sum_filter_of_ne (by
      intro j _ hne
      exact lt_of_not_ge fun hle => hne (by rw [Nat.sub_eq_zero_of_le hle, zero_mul]))] at ht
    refine ⟨bitEncode (witness i s), by simpa using witness_bound (s := s) hx hw ht, ?_⟩
    simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
    exact (check_iff hx (bitDecode_bitEncode (witness i s))).mpr
      ⟨rfl, fun _ => List.mem_range, hw, hs, fun _ => le_rfl, ht⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
