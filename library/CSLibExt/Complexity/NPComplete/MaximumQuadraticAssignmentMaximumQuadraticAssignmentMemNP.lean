/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumQuadraticAssignmentDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MAXIMUM QUADRATIC ASSIGNMENT belongs to NP

`maximumQuadraticAssignment_mem_NP` uses the permutation as a certificate. A bounded
loop tabulates binary summands, both for shift-and-add multiplication and for the score.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyFromRaw)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Word := List Bool

private theorem pid : IsPolyTime (fun x : Word => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- A unary counter removes one bit of padding per tick.
private def tick (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have ht : IsPolyTime tick := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := IsPolyTime.iterate ht 3 (fun s => by
    have := length_frames s
    simp only [length_bitEncode_bits, tick]
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega)
  have run (n : ℕ) (a b : Word) (h : a.length ≤ n) :
      afterFrame (tick^[n] (delimit a ++ b)) = b.drop a.length := by
    induction n generalizing a b with
    | zero =>
      have : a = [] := List.length_eq_zero_iff.mp (by omega)
      simp [this]
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      cases a with
      | nil => simpa [tick] using ih [] b (by simp)
      | cons c a =>
        simp only [List.length_cons] at h
        simp only [tick, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ite_false, List.tail_cons, List.length_cons]
        rw [ih a b.tail (by omega), ← List.drop_one, List.drop_drop, Nat.add_comm]
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (run _ (f x) (g x) (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

-- The fields hold the input, a unary countdown, the output so far and spare bits.
-- Prepending a frame costs twice its length because the output itself is delimited.
private def layout (x t a p : Word) := delimit x ++ (delimit t ++ (delimit a ++ p))

private def output (s : Word) := firstFrame (afterFrame (afterFrame s))

private def emit (F : Word → ℕ → ℕ) (s : Word) : Word :=
  let t := (firstFrame (afterFrame s)).tail
  let b := delimit (encodeNat (F (firstFrame s) t.length))
  layout (firstFrame s) t (b ++ output s)
    ((afterFrame (afterFrame (afterFrame s))).drop (b ++ b).length)

private def step (F : Word → ℕ → ℕ) (s : Word) : Word :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if (emit F s).length ≤ s.length then emit F s else s

private def Fast (f : Word → ℕ) : Prop := IsPolyTime fun x => encodeNat (f x)

private theorem polyEmit {F : Word → ℕ → ℕ}
    (h : Fast fun s => F (firstFrame s) (afterFrame s).length) : IsPolyTime (emit F) := by
  have ht := (polyAfterFrame.comp polyFirstFrame).comp polyTail
  have hb : IsPolyTime fun s =>
      delimit (encodeNat (F (firstFrame s) (firstFrame (afterFrame s)).tail.length)) := by
    unfold Fast at h
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      ((polyPack polyFirstFrame ht).comp h).comp polyDelimit
  have ha := polyAfterFrame.comp polyAfterFrame
  exact polyPack polyFirstFrame (polyPack ht (polyPack
    (polyAppend hb (ha.comp polyFirstFrame))
      (polyDrop (polyAppend hb hb) (ha.comp polyAfterFrame))))

private theorem encodeAppend (a b : List ℕ) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  change (((a ++ b).map bitEncode).map delimit).flatten =
    ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
  simp

private theorem runStep (F : Word → ℕ → ℕ) (x : Word) (m k : ℕ) (t a p : Word)
    (hk : t.length ≤ k) (hp : t.length * m ≤ p.length)
    (hm : ∀ i < t.length, 2 * (delimit (encodeNat (F x i))).length ≤ m) :
    output ((step F)^[k] (layout x t a p)) =
      bitEncode ((List.range t.length).map (F x)) ++ a := by
  induction k generalizing t a p with
  | zero =>
    have : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    change output (layout x [] a p) = [] ++ a
    simp [output, layout]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => simpa [step, layout] using ih [] a p (by simp) (by simp) (by simp)
    | cons c t =>
      simp only [List.length_cons] at hk hp hm ⊢
      rw [Nat.succ_mul] at hp
      let b := delimit (encodeNat (F x t.length))
      have hb : 2 * b.length ≤ m := hm t.length (by omega)
      have he : emit F (layout x (c :: t) a p) =
          layout x t (b ++ a) (p.drop (b ++ b).length) := by
        simp [emit, layout, output, b]
      have hl : (emit F (layout x (c :: t) a p)).length ≤
          (layout x (c :: t) a p).length := by
        rw [he]
        simp only [layout, List.length_append, length_delimit, List.length_drop,
          List.length_cons]
        omega
      have hs : step F (layout x (c :: t) a p) = emit F (layout x (c :: t) a p) := by
        have hn : (firstFrame (afterFrame (layout x (c :: t) a p))).isEmpty = false := by
          simp [layout]
        simp only [step, hn, Bool.false_eq_true, ite_false, hl, ite_true]
      rw [hs, he, ih t (b ++ a) (p.drop (b ++ b).length) (by omega)
        (by rw [List.length_drop, List.length_append]; omega)
        (fun i hi => hm i (by omega)), List.range_succ, List.map_append, encodeAppend,
        List.append_assoc]
      have eb : bitEncode (List.map (F x) [t.length]) = b ++ [] := rfl
      rw [eb, List.append_nil]

-- Reserve enough space for all frames using the time bound of the summand machine.
-- The first field of the PARTITION reduction is the binary sum of its input list.
private theorem fastSum {F : Word → ℕ → ℕ} {g : Word → Word} (hg : IsPolyTime g)
    (h : Fast fun s => F (firstFrame s) (afterFrame s).length) :
    Fast fun x => ∑ i ∈ Finset.range (g x).length, F x i := by
  have he := polyEmit h
  have hs : IsPolyTime (step F) := by
    unfold step
    simpa only [step, Function.comp_def, decide_eq_true_eq] using
      polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) pid
        (polyIte ((polyPair pid he).comp polyLengthLe) he pid)
  have hi := IsPolyTime.iterate hs 0 (fun s => by
    simp only [length_bitEncode_bits, step]
    split_ifs <;> omega)
  unfold Fast at h ⊢
  obtain ⟨q, hq⟩ := h.length_bound
  let r := Polynomial.X * (2 * (2 * q + 1))
  let init (x : Word) := layout x (g x) []
    (List.replicate (r.eval (delimit x ++ g x).length) false)
  have hinit : IsPolyTime init := polyPack pid (polyPack hg (polyPack (polyConst [])
    ((polyPack pid hg).comp (polySize r))))
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ht : IsPolyTime fun x => bitEncode ((List.range (g x).length).map (F x)) := by
    convert (hinit.comp hi).comp ho using 2 with x
    let n := (delimit x ++ g x).length
    have hn : (g x).length ≤ n := by simp [n]
    have hr := runStep F x (2 * (2 * q.eval n + 1)) ((bitEncode (init x)).length + 1)
      (g x) [] (List.replicate (r.eval n) false) (by
        simp only [length_bitEncode_bits, init, layout, List.length_append, length_delimit]
        omega) (by
        rw [List.length_replicate]
        simpa [r] using Nat.mul_le_mul_right (2 * (2 * q.eval n + 1)) hn) (by
        intro i hi
        have hle : (delimit x ++ List.replicate i false).length ≤ n := by
          simp [n, hi.le]
        have hb := (hq _).trans (TM2Composition.eval_mono q hle)
        simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at hb
        rw [length_delimit]
        omega)
    rw [List.append_nil] at hr
    exact hr.symm
  convert (ht.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame using 2 with x
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  have e (n : ℕ) : ((List.range n).map (F x)).sum = ∑ i ∈ Finset.range n, F x i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [e]

private theorem fastLen {g : Word → Word} (hg : IsPolyTime g) :
    Fast fun x => (g x).length := by
  simpa using fastSum (F := fun _ _ => 1) hg (polyConst (encodeNat 1))

private theorem fastDec {g : Word → Word} (hg : IsPolyTime g) :
    Fast fun x => decodeNat (g x) := by
  simpa only [Fast, Function.comp_def, normalizeNat_eq_encode_decode] using
    hg.comp NormalizeMachine.isPolyTime_normalizeNat

private theorem fastEq {f g : Word → ℕ} (hf : Fast f) (hg : Fast g) :
    IsPolyTime fun s => decide (f s = g s) := by
  unfold Fast at hf hg
  simpa only [decode_encodeNat] using polyNatEq hf hg

private theorem fastLt {f g : Word → ℕ} (hf : Fast f) (hg : Fast g) :
    IsPolyTime fun s => decide (f s < g s) := by
  unfold Fast at hf hg
  simpa only [decode_encodeNat] using polyNatLt hf hg

private theorem shift (n i : ℕ) (hn : n ≠ 0) :
    encodeNat (2 ^ i * n) = List.replicate i false ++ encodeNat n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, TM2Recursive.encodeNat_eq_cons (by positivity)]
    simp [List.replicate_succ, ih]

private def part (l : Word) (n i : ℕ) :=
  if (l.drop i).headD false then 2 ^ i * n else 0

private theorem parts (l : Word) (n : ℕ) :
    (∑ i ∈ Finset.range l.length, part l n i) = TM2Recursive.bitsVal l * n := by
  induction l with
  | nil => simp [TM2Recursive.bitsVal]
  | cons b l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have e (i : ℕ) : part (b :: l) n (i + 1) = 2 * part l n i := by
      simp [part, pow_succ', mul_assoc, mul_ite]
    simp only [e, ← Finset.mul_sum, ih]
    cases b <;> simp [part, TM2Recursive.bitsVal, add_mul, mul_assoc]

private theorem fastMul {f g : Word → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast fun x => f x * g x := by
  unfold Fast at hf hg
  have h := fastSum (F := fun x i => part (encodeNat (f x)) (g x) i) hf
  simp only [parts, TM2Recursive.bitsVal_encodeNat] at h
  apply h
  unfold Fast
  have hz := polyAfterFrame.comp (polySize Polynomial.X)
  have hb := polyHead (polyDrop polyAfterFrame (polyFirstFrame.comp hf))
  have hy := polyFirstFrame.comp hg
  convert polyIte hb (polyIte (hy.comp polyIsEmpty) (polyConst []) (polyAppend hz hy))
    (polyConst []) using 2 with s
  simp only [Function.comp_apply, Polynomial.eval_X, part]
  split
  · by_cases h0 : g (firstFrame s) = 0
    · rw [h0, mul_zero]
      rfl
    · have hn : encodeNat (g (firstFrame s)) ≠ [] := by
        intro he
        apply h0
        rw [← decode_encodeNat (g (firstFrame s)), he]
        rfl
      simp [shift _ _ h0, hn]
  · rfl

private def every (n : ℕ) (p : ℕ → Bool) : Bool :=
  decide ((∑ i ∈ Finset.range n, if p i then 0 else 1 : ℕ) = 0)

private theorem every_iff (n : ℕ) (p : ℕ → Bool) :
    every n p ↔ ∀ i < n, p i := by
  simp [every, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

private theorem polyEvery {g : Word → Word} (hg : IsPolyTime g) {P : Word → ℕ → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s).length) :
    IsPolyTime fun x => every (g x).length (P x) := by
  apply fastEq (g := fun _ => 0) _ (polyConst (encodeNat 0))
  apply fastSum (F := fun x i => if P x i then 0 else 1) hg
  unfold Fast
  convert polyIte hp (polyConst (encodeNat 0)) (polyConst (encodeNat 1)) using 2 with s
  dsimp only
  split <;> rfl

-- Loop over the actual certificate frames, even when the claimed dimension is huge.
private def indices (w : Word) := marks [false] w

private theorem polyIndices : IsPolyTime indices := polyBlocks _ _ _

private theorem indices_length {w : Word} {p : List ℕ} (hw : bitDecode w = some p) :
    (indices w).length = p.length := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [indices, blocks_decode_sound hb, marks_frames, List.length_map]
  simp

private def containsIndex (w : Word) (i : ℕ) :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) (encodeNat i) w

-- A list of length n containing every index must be a permutation of the range.
private def permOK (n w : Word) :=
  frameCountEq n w && every (indices w).length (containsIndex w)

private theorem polyPerm {n w : Word → Word} (hn : IsPolyTime n) (hw : IsPolyTime w) :
    IsPolyTime fun x => permOK (n x) (w x) := by
  refine combine Bool.and (polyFrameCountEq hn hw)
    (polyEvery (hw.comp polyIndices) (P := fun x => containsIndex (w x)) ?_)
  have hl := fastLen polyAfterFrame
  unfold Fast at hl
  exact polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hl (polyFirstFrame.comp hw)

private theorem perm_iff {w : Word} {p : List ℕ} (hw : bitDecode w = some p) (n : Word) :
    permOK n w ↔ p.Perm (List.range (decodeNat n)) := by
  have he (i : ℕ) : containsIndex w i ↔ i ∈ p := by
    unfold containsIndex
    rw [anyF_decode (Q := fun a => decide (i = a)) hw (by
      intro b a ha
      have : decodeNat b = a := Option.some.inj ha
      simp [this])]
    simp
  simp only [permOK, Bool.and_eq_true, frameCountEq_decode hw, decide_eq_true_eq,
    indices_length hw, every_iff, he]
  constructor
  · rintro ⟨h, hmem⟩
    rw [← h]
    have hsub : List.range p.length ⊆ p := fun i hi => hmem i (List.mem_range.mp hi)
    exact ((List.subperm_of_subset List.nodup_range hsub).perm_of_length_le (by simp)).symm
  · intro h
    have hl := h.length_eq
    rw [List.length_range] at hl
    exact ⟨hl, fun i hi => h.mem_iff.mpr (List.mem_range.mpr (hl ▸ hi))⟩

private def square (n m : Word) := frameCountEq n m && allF frameCountEq n m

private theorem polySquare {n m : Word → Word} (hn : IsPolyTime n) (hm : IsPolyTime m) :
    IsPolyTime fun x => square (n x) (m x) :=
  combine Bool.and (polyFrameCountEq hn hm)
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hm)

private theorem square_iff {m : Word} {M : List (List ℕ)} (hm : bitDecode m = some M)
    (n : Word) : square n m ↔ M.length = decodeNat n ∧ ∀ r ∈ M, r.length = decodeNat n := by
  unfold square
  rw [frameCountEq_decode hm, allF_decode (Q := fun r => decide (r.length = decodeNat n))
    hm (fun _ _ hr => frameCountEq_decode hr n)]
  simp

private def value (w : Word) (i : ℕ) := decodeNat (frameAt (encodeNat i) w)

private def cell (m : Word) (i j : ℕ) := value (frameAt (encodeNat i) m) j

private theorem fastValue {w : Word → Word} {i : Word → ℕ}
    (hw : IsPolyTime w) (hi : Fast i) : Fast fun x => value (w x) (i x) :=
  fastDec (polyFrameAt hi hw)

private theorem fastCell {m : Word → Word} {i j : Word → ℕ}
    (hm : IsPolyTime m) (hi : Fast i) (hj : Fast j) :
    Fast fun x => cell (m x) (i x) (j x) :=
  fastValue (polyFrameAt hi hm) hj

private theorem at_decode {α : Type} [BitstringEncoding α] {x : Word} {l : List α}
    (h : bitDecode x = some l) {i : ℕ} (hi : i < l.length) (d : α) :
    bitDecode (frameAt (encodeNat i) x) = some (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ hi]
  simpa only [decode_encodeNat] using frameAt_decode h (j := encodeNat i) (by simpa)

private theorem value_eq {w : Word} {p : List ℕ} (hw : bitDecode w = some p)
    {i : ℕ} (hi : i < p.length) : value w i = p.getD i 0 :=
  Option.some.inj (at_decode hw hi 0)

private theorem cell_eq {m : Word} {M : List (List ℕ)} {n : ℕ} (hm : bitDecode m = some M)
    (hl : M.length = n) (hr : ∀ r ∈ M, r.length = n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    cell m i j = entry M i j := by
  have h : i < M.length := by omega
  apply value_eq (at_decode hm h [])
  rw [hr _ (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _)]
  exact hj

private def symmetric (w m : Word) :=
  every (indices w).length fun i =>
    every (indices w).length fun j => decide (cell m i j = cell m j i)

private theorem polySymmetric {w m : Word → Word} (hw : IsPolyTime w) (hm : IsPolyTime m) :
    IsPolyTime fun x => symmetric (w x) (m x) := by
  refine polyEvery (hw.comp polyIndices) (P := fun x i =>
    every (indices (w x)).length fun j => decide (cell (m x) i j = cell (m x) j i)) ?_
  refine polyEvery ((polyFirstFrame.comp hw).comp polyIndices) (P := fun x j =>
    decide (cell (m (firstFrame x)) (afterFrame x).length j =
      cell (m (firstFrame x)) j (afterFrame x).length)) ?_
  have h := (polyFirstFrame.comp polyFirstFrame).comp hm
  have hi := fastLen (polyFirstFrame.comp polyAfterFrame)
  have hj := fastLen polyAfterFrame
  exact fastEq (fastCell h hi hj) (fastCell h hj hi)

private theorem symmetric_iff {w m : Word} {M : List (List ℕ)} {n : ℕ}
    (hw : (indices w).length = n) (hm : bitDecode m = some M)
    (hl : M.length = n) (hr : ∀ r ∈ M, r.length = n) :
    symmetric w m ↔ IsSymmetric n M := by
  simp only [symmetric, hw, every_iff, decide_eq_true_eq, IsSymmetric]
  exact forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => by rw [cell_eq hm hl hr hi hj, cell_eq hm hl hr hj hi]

private def term (a b w : Word) (i j : ℕ) :=
  if j = i then 0 else cell a (value w i) (value w j) * cell b i j

private def score (a b w : Word) :=
  ∑ i ∈ Finset.range (indices w).length, ∑ j ∈ Finset.range (indices w).length, term a b w i j

private theorem fastScore {a b w : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hw : IsPolyTime w) : Fast fun x => score (a x) (b x) (w x) := by
  refine fastSum (hw.comp polyIndices) (F := fun x i =>
    ∑ j ∈ Finset.range (indices (w x)).length, term (a x) (b x) (w x) i j) ?_
  refine fastSum ((polyFirstFrame.comp hw).comp polyIndices) (F := fun x =>
    term (a (firstFrame x)) (b (firstFrame x)) (w (firstFrame x)) (afterFrame x).length) ?_
  have h := polyFirstFrame.comp polyFirstFrame
  have hi := fastLen (polyFirstFrame.comp polyAfterFrame)
  have hj := fastLen polyAfterFrame
  have hm := fastMul (fastCell (h.comp ha) (fastValue (h.comp hw) hi)
    (fastValue (h.comp hw) hj)) (fastCell (h.comp hb) hi hj)
  unfold Fast at hm ⊢
  convert polyIte (fastEq hj hi) (polyConst (encodeNat 0)) hm using 2 with s
  simp only [term, decide_eq_true_eq, Function.comp_apply]
  split <;> rfl

private def meets (i : MaximumQuadraticAssignmentInstance) (p : List ℕ) : Prop :=
  i.2.2.2 ≤ ∑ a ∈ Finset.range i.1, ∑ b ∈ (Finset.range i.1).filter (· ≠ a),
    entry i.2.1 (p.getD a 0) (p.getD b 0) * entry i.2.2.1 a b

private theorem score_eq {a b w : Word} {A B : List (List ℕ)} {p : List ℕ} {n : ℕ}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B) (hw : bitDecode w = some p)
    (sa : A.length = n ∧ ∀ r ∈ A, r.length = n) (sb : B.length = n ∧ ∀ r ∈ B, r.length = n)
    (hp : p.Perm (List.range n)) (k : ℕ) :
    k ≤ score a b w ↔ meets (n, A, B, k) p := by
  have hl : p.length = n := by simpa using hp.length_eq
  have hlt (i : ℕ) (hi : i < n) : p.getD i 0 < n := by
    apply List.mem_range.mp
    apply hp.mem_iff.mp
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  simp only [score, indices_length hw, hl, meets]
  apply iff_of_eq
  apply congrArg (fun z : ℕ => k ≤ z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hi hj
  rw [term, value_eq hw (by omega : i < p.length), value_eq hw (by omega : j < p.length),
    cell_eq ha sa.1 sa.2 (hlt i hi) (hlt j hj), cell_eq hb sb.1 sb.2 hi hj]
  by_cases h : j = i <;> simp [h]

private def raw (n a b k w : Word) :=
  (square n a && square n b && permOK n w) &&
    (symmetric w a && symmetric w b && decide (0 < decodeNat k) &&
      !decide (score a b w < decodeNat k))

private def check (x w : Word) :=
  let y := afterFrame x
  let z := afterFrame y
  raw (firstFrame x) (firstFrame y) (firstFrame z) (afterFrame z) w

private def verify (q : Word × Word) :=
  (bitDecode (α := MaximumQuadraticAssignmentInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && check q.1 q.2

private theorem polyCheck {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have hn := hx.comp polyFirstFrame
  have hy := hx.comp polyAfterFrame
  have hz := hy.comp polyAfterFrame
  have ha := hy.comp polyFirstFrame
  have hb := hz.comp polyFirstFrame
  have hk := fastDec (hz.comp polyAfterFrame)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (polySquare hn ha) (polySquare hn hb)) (polyPerm hn hw))
    (combine Bool.and (combine Bool.and
      (combine Bool.and (polySymmetric hw ha) (polySymmetric hw hb))
      (fastLt (f := fun _ => 0) (polyConst (encodeNat 0)) hk))
      (polyNotB (fastLt (fastScore ha hb hw) hk)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_list polyDecodable_nat
  have hm := polyDecodable_list hp
  have hi := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hm (polyDecodable_prod hm polyDecodable_nat))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hp _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

private theorem verify_iff {x w : Word} {i : MaximumQuadraticAssignmentInstance} {p : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some p) :
    verify (x, w) ↔ WellFormed i ∧ p.Perm (List.range i.1) ∧ meets i p := by
  obtain ⟨n, A, B, k⟩ := i
  obtain ⟨hn, hy⟩ := decode_pair_fields hx
  obtain ⟨ha, hz⟩ := decode_pair_fields hy
  obtain ⟨hb, hk⟩ := decode_pair_fields hz
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  have ge (u v : ℕ) : (!decide (u < v)) = true ↔ v ≤ u := by simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, raw,
    Bool.and_eq_true, square_iff ha, square_iff hb, perm_iff hw, en, ek,
    decide_eq_true_eq, ge]
  constructor
  · rintro ⟨⟨⟨sa, sb⟩, hp⟩, ⟨⟨hA, hB⟩, hk'⟩, hs⟩
    have hl : (indices w).length = n := by simpa [indices_length hw] using hp.length_eq
    exact ⟨⟨⟨sa.1, sa.2, sb⟩, (symmetric_iff hl ha sa.1 sa.2).mp hA,
      (symmetric_iff hl hb sb.1 sb.2).mp hB, hk'⟩, hp, (score_eq ha hb hw sa sb hp k).mp hs⟩
  · rintro ⟨⟨⟨hlA, hrA, sb⟩, hA, hB, hk'⟩, hp, hs⟩
    have hl : (indices w).length = n := by rw [indices_length hw, hp.length_eq, List.length_range]
    exact ⟨⟨⟨⟨hlA, hrA⟩, sb⟩, hp⟩, ⟨⟨(symmetric_iff hl ha hlA hrA).mpr hA,
      (symmetric_iff hl hb sb.1 sb.2).mpr hB⟩, hk'⟩, (score_eq ha hb hw ⟨hlA, hrA⟩ sb hp k).mpr hs⟩

private theorem short {x : Word} {i : MaximumQuadraticAssignmentInstance} {p : List ℕ}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hp : p.Perm (List.range i.1)) :
    (bitEncode p).length ≤ x.length * (2 * x.length + 1) := by
  have hn : i.1 ≤ x.length := hi.1.1.symm.le.trans (decoded_middle_list_length_le hx)
  apply bounded_nat_list_encode_length_le
  · rwa [hp.length_eq, List.length_range]
  · exact fun _ ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn

end Helpers

/-- **MAXIMUM QUADRATIC ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumQuadraticAssignment_mem_NP :
    maximumQuadraticAssignmentDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumQuadraticAssignmentInstance) x with
  | none => simp [maximumQuadraticAssignmentDec, hx, verify]
  | some i =>
    simp only [maximumQuadraticAssignmentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, p, hp, hs⟩
      exact ⟨bitEncode p, by simpa using short hx hi hp,
        (verify_iff hx (bitDecode_bitEncode p)).mpr ⟨hi, hp, hs⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some p =>
        obtain ⟨hi, hp, hs⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, p, hp, hs⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment
