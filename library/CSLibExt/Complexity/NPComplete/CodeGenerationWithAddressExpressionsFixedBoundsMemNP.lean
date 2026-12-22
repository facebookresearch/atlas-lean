/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBoundsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Pairwise

/-!
# CODE GENERATION WITH ADDRESS EXPRESSIONS with B = 128 and C = 127 belongs to NP

The certificate lists one binary address per instruction, in instruction order. Comparing two
shifted copies, with sentinels `0` and `M + 1`, checks both order and bounds. A second lockstep
scan pairs each expression with its address and looks up its referenced address in the certificate.
A long instruction must have an unused successor address within memory. No scan enumerates memory.

The polynomial-time proof gets each sum from the target field of the PARTITION reduction on two
numbers. For a subtractive expression it moves the offset to the other side of the comparison, so
negative expression values need only unsigned arithmetic.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open CodeGenerationWithAddressExpressions (IsAddressExpr addressValue)

private abbrev Word := List Bool
private abbrev Expr := ℕ × ℕ × ℕ
private abbrev Input := CodeGenerationWithAddressExpressionsFixedBoundsInstance

/-! ### The verifier on raw bit strings -/

private def addBits (a b : Word) : Word := encodeNat (decodeNat a + decodeNat b)

private def ltBits (a b : Word) : Bool := decide (decodeNat a < decodeNat b)

private def tag (t : Word) (n : ℕ) : Bool := decide (decodeNat t = n)

private def valid (w t j k : Word) : Bool :=
  (frameLt j w && ((tag t 0 && tag k 0) || ((tag t 1 || tag t 2) && !tag k 0))) ||
    (tag t 3 && tag j 0 && !tag k 0)

private def near (a b : Word) : Bool :=
  ltBits b (addBits a (encodeNat 127)) && ltBits a (addBits b (encodeNat 128))

private def short (t k a b : Word) : Bool :=
  if tag t 0 then near a b else if tag t 1 then near a (addBits b k)
  else if tag t 2 then near (addBits a k) b else near a k

private def room (w m a : Word) : Bool :=
  ltBits a m && !anyF (fun u v => decide (decodeNat u = decodeNat v))
    (addBits a (encodeNat 1)) w

/-- The context holds the entire certificate followed by the memory bound. -/
private def row (c e a : Word) : Bool :=
  let w := firstFrame c
  let t := firstFrame e
  let j := firstFrame (afterFrame e)
  let k := afterFrame (afterFrame e)
  let b := if frameLt j w then frameAt j w else []
  valid w t j k && (short t k a b || room w (afterFrame c) a)

private def ordered (w m : Word) : Bool :=
  all2 (fun _ => ltBits) [] (delimit [] ++ w) (w ++ delimit (addBits m (encodeNat 1)))

private def verify (q : Word × Word) : Bool :=
  let x := q.1
  let w := q.2
  let m := afterFrame x
  (bitDecode (α := Input) x).isSome && (bitDecode (α := List ℕ) w).isSome &&
    !tag m 0 && ordered w m && all2 row (delimit w ++ m) (firstFrame x) w

/-! ### Polynomial time, including on malformed inputs -/

open Partition in
private theorem polyAddBits {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addBits (a s) (b s) := by
  have h := ((polyPack ha (hb.comp polyDelimit)).comp
    MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  convert h using 2 with s
  have hd : bitDecode (α := List ℕ) (delimit (a s) ++ delimit (b s)) =
      some [decodeNat (a s), decodeNat (b s)] := by
    have he := undelimitBlocks_flatten_delimit [a s, b s]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at he
    rw [decode_list_nat, he]
    rfl
  simp [Function.comp_apply, reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS, addBits]

private theorem polyTag {t : Word → Word} (ht : IsPolyTime t) (n : ℕ) :
    IsPolyTime fun s => tag (t s) n := by
  simpa only [tag, decode_encodeNat] using polyNatEq ht (polyConst (encodeNat n))

private theorem polyNear {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => near (a s) (b s) :=
  combine Bool.and (polyNatLt hb (polyAddBits ha (polyConst (encodeNat 127))))
    (polyNatLt ha (polyAddBits hb (polyConst (encodeNat 128))))

private theorem polyRow : IsPolyTime fun s => row (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have hw := polyFirstFrame.comp polyFirstFrame
  have hm := polyFirstFrame.comp polyAfterFrame
  have he := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have ht := he.comp polyFirstFrame
  have hj := (he.comp polyAfterFrame).comp polyFirstFrame
  have hk := (he.comp polyAfterFrame).comp polyAfterFrame
  have hjw := polyFrameLt hj hw
  have hb := polyIte hjw (polyFrameAt hj hw) (polyConst [])
  have hz := polyTag hk 0
  have hp := polyNotB hz
  have hv := combine Bool.or (combine Bool.and hjw (combine Bool.or
    (combine Bool.and (polyTag ht 0) hz)
    (combine Bool.and (combine Bool.or (polyTag ht 1) (polyTag ht 2)) hp)))
    (combine Bool.and (combine Bool.and (polyTag ht 3) (polyTag hj 0)) hp)
  have hs := polyIteB (polyTag ht 0) (polyNear ha hb) (polyIteB (polyTag ht 1)
    (polyNear ha (polyAddBits hb hk)) (polyIteB (polyTag ht 2)
    (polyNear (polyAddBits ha hk) hb) (polyNear ha hk)))
  have hr := combine Bool.and (polyNatLt ha hm) (polyNotB (polyAnyF
    (P := fun u v => decide (decodeNat u = decodeNat v)) (polyNatEq polyFirstFrame polyAfterFrame)
    (polyAddBits ha (polyConst (encodeNat 1))) hw))
  exact combine Bool.and hv (combine Bool.or hs hr)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hm := hx.comp polyAfterFrame
  have hd : PolyDecodable Input := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))) polyDecodable_nat
  have hdec := combine Bool.and (hd _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have ho := polyAll2 (P := fun _ => ltBits)
    (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) (polyPack (polyConst []) hw)
    (polyAppend hw ((polyAddBits hm (polyConst (encodeNat 1))).comp polyDelimit))
  have hr := polyAll2 (P := row) polyRow (polyPack hw hm) (hx.comp polyFirstFrame) hw
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and hdec (polyNotB (polyTag hm 0))) ho) hr
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### What the two scans check -/

private theorem shifted (A : List ℕ) (u v : ℕ) :
    (((u :: A).zip (A ++ [v])).all fun p => decide (p.1 < p.2)) = true ↔
      (u :: (A ++ [v])).IsChain (· < ·) := by
  induction A generalizing u with
  | nil => simp
  | cons a A ih => simp [List.isChain_cons_cons, ih]

private theorem ordered_iff {w : Word} {A : List ℕ} (hw : bitDecode w = some A) (m : Word) :
    ordered w m = true ↔ (∀ a ∈ A, 1 ≤ a ∧ a ≤ decodeNat m) ∧ A.Pairwise (· < ·) := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have h₁ : bitDecode (α := List ℕ) (delimit [] ++ (bs.map delimit).flatten) =
      some (0 :: bs.map decodeNat) := by
    have he := undelimitBlocks_flatten_delimit ([] :: bs)
    rw [List.map_cons, List.flatten_cons] at he
    rw [decode_list_nat, he]
    rfl
  have h₂ : bitDecode (α := List ℕ) ((bs.map delimit).flatten ++
      delimit (addBits m (encodeNat 1))) = some (bs.map decodeNat ++ [decodeNat m + 1]) := by
    have he := undelimitBlocks_flatten_delimit (bs ++ [addBits m (encodeNat 1)])
    simp only [List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton] at he
    rw [decode_list_nat, he]
    simp [addBits]
  rw [ordered, all2_decode (Q := fun a b => decide (a < b)) h₁ h₂ (by
    intro x y a b hx hy
    rw [ltBits, show decodeNat x = a from Option.some.inj hx,
      show decodeNat y = b from Option.some.inj hy])]
  rw [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_append,
    List.length_singleton, and_iff_right rfl, shifted, List.isChain_iff_pairwise,
    List.pairwise_cons, List.pairwise_append]
  simp only [List.pairwise_singleton, true_and, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h, hp, ht⟩
    exact ⟨fun a ha => ⟨h a (.inl ha), Nat.le_of_lt_succ (ht a ha _ rfl)⟩, hp⟩
  · rintro ⟨h, hp⟩
    refine ⟨?_, hp, ?_⟩
    · rintro a (ha | rfl)
      · exact (h a ha).1
      · exact Nat.succ_pos _
    · rintro a ha b rfl
      exact Nat.lt_succ_of_le (h a ha).2

private def target (A : List ℕ) (e : Expr) : ℤ :=
  let b : ℤ := A.getD e.2.1 0
  if e.1 = 0 then b else if e.1 = 1 then b + e.2.2 else if e.1 = 2 then b - e.2.2 else e.2.2

private def RowSpec (A : List ℕ) (M : ℕ) (e : Expr) (a : ℕ) : Prop :=
  IsAddressExpr A.length e ∧
    ((-127 < (a : ℤ) - target A e ∧ (a : ℤ) - target A e < 128) ∨ (a + 1 ≤ M ∧ a + 1 ∉ A))

private theorem room_iff {w : Word} {A : List ℕ} (hw : bitDecode w = some A) (m a : Word) :
    room w m a = true ↔ decodeNat a + 1 ≤ decodeNat m ∧ decodeNat a + 1 ∉ A := by
  rw [room, anyF_decode (Q := fun b => decide (decodeNat a + 1 = b)) hw (by
    intro v b hv
    simp only [addBits, decode_encodeNat, show decodeNat v = b from Option.some.inj hv])]
  rw [Bool.and_eq_true, ltBits, decide_eq_true_eq, Nat.lt_iff_add_one_le, Bool.not_eq_true']
  simp only [List.any_eq_false, decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun h ha => h _ ha rfl, fun h b hb he => h (he ▸ hb)⟩

private theorem row_iff {w m p a : Word} {A : List ℕ} {e : Expr}
    (hw : bitDecode w = some A) (he : bitDecode p = some e) :
    row (delimit w ++ m) p a = true ↔ RowSpec A (decodeNat m) e (decodeNat a) := by
  obtain ⟨t, j, k⟩ := e
  obtain ⟨ht, hjk⟩ := decode_pair_fields he
  obtain ⟨hj, hk⟩ := decode_pair_fields hjk
  have ht' : decodeNat (firstFrame p) = t := Option.some.inj ht
  have hj' : decodeNat (firstFrame (afterFrame p)) = j := Option.some.inj hj
  have hk' : decodeNat (afterFrame (afterFrame p)) = k := Option.some.inj hk
  have hb : decodeNat (if frameLt (firstFrame (afterFrame p)) w then
      frameAt (firstFrame (afterFrame p)) w else []) = A.getD j 0 := by
    rw [frameLt_decode hw, ← hj']
    split
    · rename_i h
      rw [List.getD_eq_getElem _ _ (of_decide_eq_true h)]
      exact Option.some.inj (frameAt_decode hw (of_decide_eq_true h))
    · rename_i h
      rw [List.getD_eq_default _ _ (le_of_not_gt (mt decide_eq_true h))]
      rfl
  simp only [row, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, room_iff hw, RowSpec]
  refine and_congr ?_ (or_congr ?_ Iff.rfl)
  · simp only [valid, tag, frameLt_decode hw, hj', ht', hk', Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      IsAddressExpr]
    omega
  · simp only [short, tag, decide_eq_true_eq, ht', near, ltBits, addBits,
      decode_encodeNat, hk', hb, target]
    split_ifs <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

private theorem verify_iff {x w : Word} {g : List Expr} {M : ℕ} {A : List ℕ}
    (hx : bitDecode x = some (g, M)) (hw : bitDecode w = some A) :
    verify (x, w) = true ↔ (0 < M ∧ ((∀ a ∈ A, 1 ≤ a ∧ a ≤ M) ∧ A.Pairwise (· < ·))) ∧
      (g.length = A.length ∧ ∀ p ∈ g.zip A, RowSpec A M p.1 p.2) := by
  classical
  obtain ⟨hg, hm⟩ := decode_pair_fields hx
  have hm' : decodeNat (afterFrame x) = M := Option.some.inj hm
  have hr : all2 row (delimit w ++ afterFrame x) (firstFrame x) w =
      (decide (g.length = A.length) &&
        (g.zip A).all fun p => decide (RowSpec A M p.1 p.2)) := by
    apply all2_decode (Q := fun e a => decide (RowSpec A M e a)) hg hw
    intro p b e a he ha
    rw [Bool.eq_iff_iff, row_iff hw he, hm', show decodeNat b = a from Option.some.inj ha,
      decide_eq_true_eq]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hr, Bool.and_eq_true,
    ordered_iff hw, tag, hm', Bool.not_eq_true', decide_eq_false_iff_not, Nat.pos_iff_ne_zero,
    decide_eq_true_eq, List.all_eq_true]

private theorem target_ofFn {g : List Expr} (f : Fin g.length → ℕ) (i : Fin g.length) :
    target (List.ofFn f) g[i] = addressValue g f i := by
  unfold target addressValue
  by_cases hj : g[i].2.1 < g.length
  · simp only [dite_eq_left hj, List.getD_eq_getElem _ _ (show g[i].2.1 < (List.ofFn f).length by
      simpa using hj), List.getElem_ofFn]
  · simp only [dite_eq_right hj, List.getD_eq_default _ _ (show (List.ofFn f).length ≤ g[i].2.1 by
      simpa using le_of_not_gt hj), Nat.cast_zero]

/-- With one address per instruction the scans recover exactly the conditions on `f`. -/
private theorem verify_ofFn {x w : Word} {g : List Expr} {M : ℕ} (f : Fin g.length → ℕ)
    (hx : bitDecode x = some (g, M)) (hw : bitDecode w = some (List.ofFn f)) :
    verify (x, w) = true ↔ WellFormed (g, M) ∧ (∀ i, 1 ≤ f i ∧ f i ≤ M) ∧ StrictMono f ∧
      ∀ i, (-127 < (f i : ℤ) - addressValue g f i ∧ (f i : ℤ) - addressValue g f i < 128) ∨
        (f i + 1 ≤ M ∧ f i + 1 ∉ Set.range f) := by
  have hz : g.zip (List.ofFn f) = List.ofFn (fun i => (g[i], f i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [List.getElem_zip]
  rw [verify_iff hx hw, hz, List.pairwise_ofFn, List.length_ofFn, and_iff_right rfl]
  rw [List.forall_mem_ofFn_iff, List.forall_mem_ofFn_iff]
  simp only [RowSpec, List.length_ofFn, target_ofFn, List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨⟨hM, hb, hs⟩, hr⟩
    refine ⟨⟨?_, Nat.succ_pos 127, Nat.succ_pos 126, hM⟩, hb, hs, fun i => (hr i).2⟩
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact (hr i).1
  · rintro ⟨⟨hv, -, -, hM⟩, hb, hs, hr⟩
    exact ⟨⟨hM, hb, hs⟩, fun i => ⟨hv _ (List.getElem_mem i.isLt), hr i⟩⟩

/-! ### Certificate size and NP membership -/

private theorem address_length {x : Word} {g : List Expr} {M : ℕ}
    (hx : bitDecode x = some (g, M)) (f : Fin g.length → ℕ) (hb : ∀ i, f i ≤ M) :
    (bitEncode (List.ofFn f)).length ≤ x.length * (2 * x.length + 1) := by
  have hn := decoded_fst_list_length_le hx
  have hM : M.size ≤ x.length := by
    obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le r
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat r = M from Option.some.inj hr, BinaryNatEncoding.length_encodeNat] at h
    rw [List.length_append, length_delimit]
    omega
  change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * x.length + 1) ?_).trans ?_
  · intro n hn'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn'
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rw [length_delimit, BinaryNatEncoding.length_bitEncode]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.size_le_size (hb i)).trans hM)) _
  · simpa using Nat.mul_le_mul_right (2 * x.length + 1) hn

/-- **CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationWithAddressExpressionsFixedBounds_mem_NP :
    codeGenerationWithAddressExpressionsFixedBoundsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [codeGenerationWithAddressExpressionsFixedBoundsDec, hx, verify]
  | some i =>
    obtain ⟨g, M⟩ := i
    simp only [codeGenerationWithAddressExpressionsFixedBoundsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, f, hb, -, hs, hr⟩
      refine ⟨bitEncode (List.ofFn f), ?_, (verify_ofFn f hx (bitDecode_bitEncode _)).2 ?_⟩
      · simpa using! address_length hx f (fun i => (hb i).2)
      · exact ⟨hwf, hb, fun {_ _} => hs _ _, hr⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some A =>
        have hl := ((verify_iff hx hw).1 hv).2.1
        let f : Fin g.length → ℕ := fun i => A.get (i.cast hl)
        have he : List.ofFn f = A := by
          apply List.ext_getElem
          · simpa using hl
          · intro i hi hi'
            rw [List.getElem_ofFn]
            rfl
        rw [← he] at hw
        obtain ⟨hwf, hb, hs, hr⟩ := (verify_ofFn f hx hw).1 hv
        exact ⟨hwf, f, hb, hs.injective, fun _ _ h => hs h, hr⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsFixedBounds
