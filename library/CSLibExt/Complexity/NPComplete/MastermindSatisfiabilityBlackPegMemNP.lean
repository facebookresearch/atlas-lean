/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# Black-peg Mastermind satisfiability belongs to NP

The certificate gives the hidden code and, for each guess, another copy of the code with a
match bit at each position. Two synchronized scans check the copy against the code and the
bits against the guess. A third scan emits one empty frame per match, so a frame count checks
the response. No scan enumerates the alphabet.

Without guesses, even the length of the hidden code may be exponential in the input length.
In that case the verifier only needs to test whether a code exists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MastermindSatisfiability (blackPegs)
open MinimumEquivalentDigraph (list_frames length_encode_list_le size_decodeNat_le)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := List (ℕ × Bool)
private abbrev Certificate := List ℕ × List Row

private def RowOK (k : ℕ) (s : List ℕ) (q : List ℕ × ℕ) (r : Row) : Prop :=
  List.Forall₂ (fun c e => c = e.1) s r ∧
  List.Forall₂ (fun g e => g < k ∧ e.2 = decide (g = e.1)) q.1 r ∧
  r.countP Prod.snd = q.2

private def Pass (i : MastermindSatisfiabilityBlackPegInstance) (c : Certificate) : Prop :=
  (i.2.2 = [] ∧ (i.2.1 = 0 ∨ 0 < i.1)) ∨
  (c.1.length = i.2.1 ∧ (∀ a ∈ c.1, a < i.1) ∧ List.Forall₂ (RowOK i.1 c.1) i.2.2 c.2)

variable {n k : ℕ}

private def code (v : Fin n → Fin k) : List ℕ := List.ofFn fun j => (v j).val

private def marked (v : Fin n → Fin k) (q : List ℕ × ℕ) : Row :=
  List.ofFn fun j => ((v j).val, decide (q.1.getD j 0 = (v j).val))

private theorem row_iff (v : Fin n → Fin k) (q : List ℕ × ℕ) (r : Row) :
    RowOK k (code v) q r ↔ q.1.length = n ∧ (∀ a ∈ q.1, a < k) ∧
      r = marked v q ∧ blackPegs q.1 v = q.2 := by
  have hcount : (marked v q).countP Prod.snd = blackPegs q.1 v := by
    simp [marked, List.countP_ofFn, blackPegs]
  rw [RowOK, List.forall₂_and_left]
  constructor
  · rintro ⟨hc, ⟨hb, hg⟩, he⟩
    have hr : r.length = n := by simpa [code] using hc.length_eq.symm
    have hq := hg.length_eq.trans hr
    have hm : r = marked v q := by
      refine List.ext_getElem (by simp [marked, hr]) fun j hj _ => ?_
      have hgj : j < q.1.length := by omega
      have ha := hc.get (i := j) (by simp [code]; omega) hj
      have hd := hg.get hgj hj
      simp only [code, List.get_eq_getElem, List.getElem_ofFn] at ha hd
      simp only [marked, List.getElem_ofFn, List.getD_eq_getElem _ _ hgj]
      exact Prod.ext ha.symm (by rw [hd, ha])
    exact ⟨hq, hb, hm, by rw [← hcount, ← hm, he]⟩
  · rintro ⟨hq, hb, rfl, he⟩
    refine ⟨?_, ⟨hb, ?_⟩, hcount.trans he⟩
    · refine List.forall₂_of_length_eq_of_get (by simp [code, marked]) fun j _ _ => ?_
      simp only [code, marked, List.get_eq_getElem, List.getElem_ofFn]
    · refine List.forall₂_of_length_eq_of_get (by simp [marked, hq]) fun j hj _ => ?_
      simp only [marked, List.get_eq_getElem, List.getElem_ofFn, List.getD_eq_getElem _ _ hj]

private theorem sound {i : MastermindSatisfiabilityBlackPegInstance} {c : Certificate}
    (h : Pass i c) : WellFormed i ∧ MastermindSatisfiabilityBlackPegFeasible i := by
  obtain ⟨k, n, qs⟩ := i
  obtain ⟨s, rs⟩ := c
  rcases h with ⟨he, hn⟩ | ⟨hs, hb, hr⟩
  · change qs = [] at he
    subst qs
    refine ⟨by simp [WellFormed], ?_, by simp⟩
    change n = 0 ∨ 0 < k at hn
    exact fun j => ⟨0, hn.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))⟩
  · change s.length = n at hs
    subst n
    let v : Fin s.length → Fin k := fun j => ⟨s.get j, hb _ (s.get_mem j)⟩
    have hv : code v = s := List.ofFn_get s
    change List.Forall₂ (RowOK k s) qs rs at hr
    rw [← hv] at hr
    have good (q) (hq : q ∈ qs) : q.1.length = s.length ∧ (∀ a ∈ q.1, a < k) ∧
        blackPegs q.1 v = q.2 := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      have hrow := hr.get hj (by rw [← hr.length_eq]; exact hj)
      obtain ⟨hl, ha, -, he⟩ := (row_iff _ _ _).mp hrow
      exact ⟨hl, ha, he⟩
    exact ⟨fun q hq => ⟨(good q hq).1, (good q hq).2.1⟩, v, fun q hq => (good q hq).2.2⟩

/-! ### Counting matches on the raw encoding -/

private def matchFrames : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun b => if b = some true then delimit [] else [])

private theorem matchFrames_eq {x : List Bool} {r : Row} (hx : bitDecode x = some r) :
    matchFrames x = bitEncode (List.replicate (r.countP Prod.snd) (0 : ℕ)) := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hx
  clear hx
  induction hf with
  | nil => simp [matchFrames]; rfl
  | @cons p e ps es hp _ ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨u, t, rfl, -, ht⟩ := decoded_pair_parts hp
    obtain rfl := bool_eq_of_decode ht
    have hz (y : List Bool) : y.flatMap (fun _ => ([] : List Bool)) = [] := by
      induction y <;> simp_all only [List.flatMap_nil, List.flatMap_cons, List.nil_append]
    unfold matchFrames at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, hz, ih, List.countP_cons]
    cases b <;> simp [List.getLast?_append, List.replicate_succ]
    rfl

/-! ### Checks on bit strings -/

private def copyTest (_c s e : List Bool) : Bool := decide (decodeNat s = decodeNat (firstFrame e))

private def guessTest (a g e : List Bool) : Bool :=
  decide (decodeNat g < decodeNat a) &&
    ((afterFrame e).headD false == decide (decodeNat g = decodeNat (firstFrame e)))

private def rowTest (c q r : List Bool) : Bool :=
  all2 copyTest [] (afterFrame c) r &&
    (all2 guessTest (firstFrame c) (firstFrame q) r &&
      frameCountEq (afterFrame q) (matchFrames r))

private def colorTest (a b : List Bool) : Bool := decide (decodeNat b < decodeNat a)

private def raw (x w : List Bool) : Bool :=
  let a := firstFrame x
  let d := firstFrame (afterFrame x)
  let qs := afterFrame (afterFrame x)
  let s := firstFrame w
  (frameCountEq [] qs && (decide (decodeNat d = decodeNat []) ||
    decide (decodeNat [] < decodeNat a))) ||
    (frameCountEq d s && (allF colorTest a s &&
      all2 rowTest (delimit a ++ s) qs (afterFrame w)))

private def verify (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := MastermindSatisfiabilityBlackPegInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && raw p.1 p.2

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : List Bool → List Bool → List Bool → Bool} {c x y : List Bool}
    {as : List α} {bs : List β} (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (R : α → β → Prop) (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b →
      (P c u v = true ↔ R a b)) : all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun u v a b hu hv => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h u v a b hu hv])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

private theorem rowTest_iff {a s q r : List Bool} {S : List ℕ} {Q : List ℕ × ℕ} {R : Row}
    (hs : bitDecode s = some S) (hq : bitDecode q = some Q) (hr : bitDecode r = some R) :
    rowTest (delimit a ++ s) q r = true ↔ RowOK (decodeNat a) S Q R := by
  obtain ⟨hg, hb⟩ := decode_pair_fields hq
  have he : decodeNat (afterFrame q) = Q.2 := Option.some.inj hb
  rw [rowTest, afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true, Bool.and_eq_true,
    matchFrames_eq hr, frameCountEq_decode (bitDecode_bitEncode _), List.length_replicate,
    he, decide_eq_true_eq, RowOK]
  refine and_congr (all2_iff hs hr _ ?_) (and_congr_left' (all2_iff hg hr _ ?_))
  · intro u v b e hu hv
    have hu' : decodeNat u = b := Option.some.inj hu
    have hv' : decodeNat (firstFrame v) = e.1 := Option.some.inj (decode_pair_fields hv).1
    simp [copyTest, hu', hv']
  · intro u v b e hu hv
    obtain ⟨hc, hf⟩ := decode_pair_fields hv
    have hu' : decodeNat u = b := Option.some.inj hu
    have hc' : decodeNat (firstFrame v) = e.1 := Option.some.inj hc
    simp [guessTest, hu', hc', bool_eq_of_decode hf]

private theorem verify_iff {x w : List Bool} {i : MastermindSatisfiabilityBlackPegInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Pass i c := by
  obtain ⟨k, n, qs⟩ := i
  obtain ⟨s, rs⟩ := c
  obtain ⟨ha, ht⟩ := decode_pair_fields hx
  obtain ⟨hd, hq⟩ := decode_pair_fields ht
  obtain ⟨hs, hr⟩ := decode_pair_fields hw
  have hk : decodeNat (firstFrame x) = k := Option.some.inj ha
  have hn : decodeNat (firstFrame (afterFrame x)) = n := Option.some.inj hd
  have hz : decodeNat [] = 0 := rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, Bool.or_eq_true,
    Bool.and_eq_true, frameCountEq_decode hq, frameCountEq_decode hs, hz, hk, hn,
    decide_eq_true_eq, List.length_eq_zero_iff, Pass]
  rw [allF_decode (Q := fun b => decide (b < k)) hs (fun u b hu => by
    have hu' : decodeNat u = b := Option.some.inj hu
    rw [colorTest, hu', hk]), List.all_eq_true]
  simp only [decide_eq_true_eq]
  have hrows := all2_iff (P := rowTest) (c := delimit (firstFrame x) ++ firstFrame w)
    hq hr (RowOK (decodeNat (firstFrame x)) s) (fun _ _ _ _ h₁ h₂ => rowTest_iff hs h₁ h₂)
  rw [hk] at hrows
  rw [hrows]

/-! ### Polynomial time -/

private theorem polyRaw {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => raw (x z) (w z) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have nil := polyConst []
  have mid := t.comp f
  have last := t.comp t
  have hcopy : IsPolyTime fun z => copyTest (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := polyNatEq mid (last.comp f)
  have hguess : IsPolyTime fun z => guessTest (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and (polyNatLt mid f)
      (combine (· == ·) (polyHead (last.comp t)) (polyNatEq mid (last.comp f)))
  have hmarks : IsPolyTime matchFrames := polyBlocks _ _ _
  have hrow : IsPolyTime fun z => rowTest (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and (polyAll2 hcopy nil (f.comp t) last)
      (combine Bool.and (polyAll2 hguess (f.comp f) (mid.comp f) last)
        (polyFrameCountEq (mid.comp t) (last.comp hmarks)))
  have hcolor : IsPolyTime fun z => colorTest (firstFrame z) (afterFrame z) := polyNatLt t f
  have ha := hx.comp f
  have hd := hx.comp mid
  have hqs := hx.comp last
  have hs := hw.comp f
  exact combine Bool.or (combine Bool.and (polyFrameCountEq nil hqs)
    (combine Bool.or (polyNatEq hd nil) (polyNatLt nil ha)))
    (combine Bool.and (polyFrameCountEq hd hs) (combine Bool.and (polyAllF hcolor ha hs)
      (polyAll2 hrow (polyPack ha hs) hqs (hw.comp t))))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable MastermindSatisfiabilityBlackPegInstance :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hl hn)))
  have hc : PolyDecodable Certificate := polyDecodable_prod hl
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hn polyDecodable_bool)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyRaw hx hw)) ?_
  rintro ⟨x, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ### Short witnesses -/

private def witness (v : Fin n → Fin k) (qs : List (List ℕ × ℕ)) : Certificate :=
  (code v, qs.map (marked v))

private theorem witness_bound (v : Fin n → Fin k) (qs : List (List ℕ × ℕ)) (m : ℕ)
    (hk : k.size ≤ m + 1) (hn : n ≤ m) (hq : qs.length ≤ m) :
    (bitEncode (witness v qs)).length ≤ 20 * (m + 1) ^ 3 := by
  have hc : (bitEncode (code v)).length ≤ m * (2 * (m + 1) + 1) := by
    refine (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact List.forall_mem_ofFn_iff.mpr fun j => (Nat.size_le_size (v j).isLt.le).trans hk
    · simpa [code] using hn
  have hrow (q : List ℕ × ℕ) :
      (bitEncode (marked v q)).length ≤ m * (2 * (2 * (m + 1) + 2) + 1) := by
    refine (length_encode_list_le _ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [marked, List.forall_mem_ofFn_iff]
      intro j
      have hj := (Nat.size_le_size (v j).isLt.le).trans hk
      change (delimit (bitEncode (v j).val) ++ [decide (q.1.getD j 0 = (v j).val)]).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        List.length_cons, List.length_nil]
      omega
    · simpa [marked] using hn
  have hr := length_encode_list_le (qs.map (marked v)) (m * (2 * (2 * (m + 1) + 2) + 1))
    (by simpa only [List.forall_mem_map] using fun q _ => hrow q)
  rw [List.length_map] at hr
  have hrows := hr.trans (Nat.mul_le_mul_right _ hq)
  change (delimit (bitEncode (code v)) ++ bitEncode (qs.map (marked v))).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (m ^ 3)]

private theorem complete {x : List Bool} {i : MastermindSatisfiabilityBlackPegInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i)
    (hv : MastermindSatisfiabilityBlackPegFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 20 * (x.length + 1) ^ 3 ∧ Pass i c := by
  obtain ⟨k, n, qs⟩ := i
  obtain ⟨v, hv⟩ := hv
  change Fin n → Fin k at v
  by_cases he : qs = []
  · refine ⟨([], []), ?_, Or.inl ⟨he, ?_⟩⟩
    · change 0 < 20 * (x.length + 1) ^ 3
      positivity
    · change n = 0 ∨ 0 < k
      exact or_iff_not_imp_left.mpr fun hn => Nat.zero_lt_of_lt (v ⟨0, Nat.pos_of_ne_zero hn⟩).isLt
  refine ⟨witness v qs, ?_, Or.inr ?_⟩
  · obtain ⟨a, t, rfl, ha, ht⟩ := decoded_pair_parts hx
    obtain ⟨d, y, rfl, -, hy⟩ := decoded_pair_parts ht
    have hk : decodeNat a = k := Option.some.inj ha
    have hs := size_decodeNat_le a
    rw [hk] at hs
    have hl := decoded_list_length_le hy
    have hsum := sum_le_of_decode (fun q : List ℕ × ℕ => q.1.length)
      (fun _ _ h => decoded_fst_list_length_le h) hy
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ he
    have hn := List.le_sum_of_mem (List.mem_map_of_mem (f := fun q : List ℕ × ℕ => q.1.length) hq)
    have hlen : q.1.length = n := (hf q hq).1
    apply witness_bound <;> simp only [List.length_append, length_delimit] <;> omega
  · refine ⟨by simp [witness, code], ?_, ?_⟩
    · exact List.forall_mem_ofFn_iff.mpr fun j => (v j).isLt
    · rw [witness, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun q hq => (row_iff v q _).mpr ⟨(hf q hq).1, (hf q hq).2, rfl, hv q hq⟩

/-- **MASTERMIND SATISFIABILITY with black-peg results belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem mastermindSatisfiabilityBlackPeg_mem_NP :
    mastermindSatisfiabilityBlackPegDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MastermindSatisfiabilityBlackPegInstance) x with
  | none => simp [mastermindSatisfiabilityBlackPegDec, hx, verify]
  | some i =>
    simp only [mastermindSatisfiabilityBlackPegDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, hv⟩
      obtain ⟨c, hl, hc⟩ := complete hx hf hv
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at hw
      | some c => exact sound ((verify_iff hx hd).mp hw)

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
