/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UniformSparsestCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# UNIFORM SPARSEST CUT belongs to NP

The certificate lists vertices of one side. Counting only last occurrences gives its set
cardinality and also lets us check that the input has no repeated edges. A third count gives
the number of crossing edges. The verifier never enumerates the vertex range: its upper bound
is binary. If a feasible side has more vertices than there are edge endpoints, it contains
an isolated vertex whose singleton is also feasible.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

open BitstringEncoding Computability ComplexityTheory
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open ClosureCertificatesRaw (natMemRaw polyNatMemRaw natMemRaw_eq)
open IsPolyTime (combine)

private abbrev Bits := List Bool

-- The counter holds a fixed context, the unprocessed frames and a binary accumulator.
private def pack (c xs a : Bits) := delimit c ++ (delimit xs ++ a)

private def tick (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame s)
  pack c (afterFrame xs) (if !xs.isEmpty && P c xs then encodeNat (decodeNat a + 1) else a)

private def tally (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  let s := pack c xs (encodeNat 0)
  afterFrame (afterFrame ((tick P)^[(bitEncode s).length + 1] s))

private theorem size_payload (a : Bits) : (decodeNat a).size ≤ a.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le a

private theorem polyTally {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s)))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => tally P (c s) (xs s) := by
  have hxs := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have inc : IsPolyTime fun s => encodeNat (decodeNat (afterFrame (afterFrame s)) + 1) := by
    simpa only [decode_encodeNat, Function.comp_def] using
      polyEncodeAdd ha (polyConst (encodeNat 1))
  have ht : IsPolyTime (tick P) :=
    polyPack polyFirstFrame (polyPack (hxs.comp polyAfterFrame)
      (polyIte (combine Bool.and (polyNotB (hxs.comp polyIsEmpty)) hP) inc ha))
  have loop := ht.iterate 12 fun s => by
    have h₁ := length_frames s
    have h₂ := length_frames (afterFrame s)
    have h₃ := length_afterFrame_le (firstFrame (afterFrame s))
    have h₄ := size_payload (afterFrame (afterFrame s))
    have h₅ : ∀ n : ℕ, (n + 1).size ≤ n.size + 1 := by
      intro n
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self n
      omega
    simp only [length_bitEncode_bits, tick, pack, List.length_append, length_delimit]
    have := h₅ (decodeNat (afterFrame (afterFrame s)))
    split
    · rw [BinaryNatEncoding.length_encodeNat]
      omega
    · omega
  exact ((polyPack hc (polyPack hx (polyConst (encodeNat 0)))).comp loop).comp ha

-- The increment test can inspect the remaining tail as well as the current element.
private theorem tally_eq {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c xs : Bits} {l : List α} (hx : bitDecode xs = some l) (f : List α → ℕ)
    (h0 : f [] = 0) (hs : ∀ (p r : Bits) (a : α) (as : List α),
      bitDecode p = some a → bitDecode r = some as →
      f (a :: as) = f as + if P c (delimit p ++ r) then 1 else 0) :
    decodeNat (tally P c xs) = f l := by
  have run : ∀ (k : ℕ) (x b : Bits) (ys : List α), bitDecode x = some ys → x.length ≤ k →
      decodeNat (afterFrame (afterFrame ((tick P)^[k] (pack c x b)))) = decodeNat b + f ys := by
    intro k
    induction k with
    | zero =>
      intro x b ys h hk
      obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : ys = [] := (Option.some.inj h).symm
      simp [pack, h0]
    | succ k ih =>
      intro x b ys h hk
      rw [Function.iterate_succ_apply]
      by_cases he : x = []
      · subst x
        rw [show tick P (pack c [] b) = pack c [] b by simp [tick, pack]]
        exact ih [] b ys h (by simp)
      cases hu : undelimit x with
      | none => rw [decode_list_none_of_undelimit_none he hu] at h; contradiction
      | some pr =>
        obtain ⟨p, r⟩ := pr
        obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [decode_list_delimit] at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.length_append, length_delimit] at hk
        have hne : (delimit p ++ r).isEmpty = false := by cases p <;> rfl
        simp only [tick, pack, firstFrame_delimit, afterFrame_delimit, hne, Bool.not_false,
          Bool.true_and]
        rw [hs p r a as ha has]
        unfold pack at ih
        split
        · rw [ih r _ as has (by omega), decode_encodeNat]
          omega
        · rw [ih r _ as has (by omega), Nat.add_zero]
  unfold tally
  rw [run _ _ _ l hx (by simp [pack, length_bitEncode_bits, length_delimit]; omega)]
  simp [decode_encodeNat]

private def distinctCount (mem : Bits → Bits → Bool) (xs : Bits) :=
  tally (fun _ l => !mem (afterFrame l) (firstFrame l)) [] xs

private theorem distinctCount_eq {α : Type} [BitstringEncoding α] [DecidableEq α]
    {mem : Bits → Bits → Bool} {xs : Bits} {l : List α} (hx : bitDecode xs = some l)
    (hm : ∀ (r p : Bits) (as : List α) (a : α), bitDecode r = some as → bitDecode p = some a →
      (mem r p = true ↔ a ∈ as)) : decodeNat (distinctCount mem xs) = l.toFinset.card := by
  refine tally_eq hx (fun ys => ys.toFinset.card) (by simp) ?_
  intro p r a as ha has
  simp only [List.toFinset_cons, firstFrame_delimit, afterFrame_delimit]
  by_cases h : a ∈ as
  · rw [Finset.card_insert_of_mem (List.mem_toFinset.mpr h)]
    simp [(hm r p as a has ha).mpr h]
  · rw [Finset.card_insert_of_notMem (by simpa using h)]
    simp [hm r p as a has ha, h]

private def edge (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem edge_eq {p : Bits} {e : ℕ × ℕ} (h : bitDecode p = some e) : edge p = e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private def hasEdge (es p : Bits) := anyF (fun q b =>
  decide ((edge q).1 = (edge b).1) && decide ((edge q).2 = (edge b).2)) p es

private theorem polyHasEdge {es p : Bits → Bits} (he : IsPolyTime es) (hp : IsPolyTime p) :
    IsPolyTime fun s => hasEdge (es s) (p s) := by
  unfold hasEdge
  apply polyAnyF _ hp he
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem hasEdge_iff {es : Bits} {E : List (ℕ × ℕ)} (he : bitDecode es = some E)
    (p : Bits) : hasEdge es p = true ↔ edge p ∈ E := by
  rw [hasEdge, anyF_decode he (Q := fun e => decide (edge p = e))]
  · simp
  · intro b e hb
    simp [edge_eq hb, Prod.ext_iff]

private def crosses (w l : Bits) : Bool :=
  let p := firstFrame l
  let u := natMemRaw w (firstFrame p)
  let v := natMemRaw w (afterFrame p)
  (u && !v) || (!u && v)

private theorem crossing_count {i : UniformSparsestCutInstance} {es w : Bits} {vs : List ℕ}
    (he : bitDecode es = some i.2.1) (hw : bitDecode w = some vs) :
    decodeNat (tally crosses w es) = cutSize i vs.toFinset := by
  let test := fun e : ℕ × ℕ => decide ((e.1 ∈ vs.toFinset ∧ e.2 ∉ vs.toFinset) ∨
    (e.1 ∉ vs.toFinset ∧ e.2 ∈ vs.toFinset))
  refine tally_eq he (fun l => (l.filter test).length) rfl ?_
  intro p r e as ha _
  have eq : crosses w (delimit p ++ r) = test e := by
    rw [Bool.eq_iff_iff, ← edge_eq ha]
    simp [crosses, test, edge, natMemRaw_eq hw]
  rw [eq, List.filter_cons]
  split <;> simp only [List.length_cons, Nat.add_zero]

private def goodEdge (x p : Bits) : Bool :=
  let n := decodeNat (firstFrame x)
  decide ((edge p).1 < n) && decide ((edge p).2 < n) &&
    !decide ((edge p).1 = (edge p).2) &&
    !hasEdge (firstFrame (afterFrame x)) (delimit (afterFrame p) ++ firstFrame p)

private def checkGraph (x : Bits) : Bool :=
  let es := firstFrame (afterFrame x)
  let bound := afterFrame (afterFrame x)
  frameCountEq (distinctCount hasEdge es) es && allF goodEdge x es &&
    !(afterFrame bound).isEmpty && !(firstFrame bound).isEmpty

private theorem checkGraph_iff {x : Bits} {i : UniformSparsestCutInstance}
    (h : bitDecode x = some i) : checkGraph x = true ↔ WellFormed i := by
  obtain ⟨n, E, a, b⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields h
  obtain ⟨he, hd⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields hd
  have hc := distinctCount_eq (mem := hasEdge) he fun _ _ _ _ hes hp => by
    rw [hasEdge_iff hes, edge_eq hp]
  have nd : E.toFinset.card = E.length ↔ E.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup (m := (E : Multiset (ℕ × ℕ)))
  have pos : ∀ (p : Bits) (v : ℕ), bitDecode p = some v → ((!p.isEmpty) = true ↔ 0 < v) := by
    intro p v hp
    rw [← (Option.some.inj hp : decodeNat p = v), Nat.pos_iff_ne_zero, ne_eq,
      decodeNat_eq_zero_iff]
    simp
  rw [checkGraph]
  dsimp only
  rw [frameCountEq_decode he, hc, allF_decode he (Q := fun e =>
    decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E))]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, pos _ _ ha, pos _ _ hb,
      WellFormed, ← nd, eq_comm (a := E.length), and_assoc]
  · intro p e hp
    have sw : edge (delimit (afterFrame p) ++ firstFrame p) = (e.2, e.1) := by
      rw [← edge_eq hp]
      simp [edge]
    rw [Bool.eq_iff_iff]
    simp only [goodEdge, edge_eq hp, (Option.some.inj hn : decodeNat (firstFrame x) = n),
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq,
      hasEdge_iff he, sw, and_assoc, ne_eq]

private theorem polyCheckGraph {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => checkGraph (x s) := by
  have e := (hx.comp polyAfterFrame).comp polyFirstFrame
  have d := (hx.comp polyAfterFrame).comp polyAfterFrame
  have z := polyAfterFrame.comp polyFirstFrame
  have g : IsPolyTime fun s => goodEdge (firstFrame s) (afterFrame s) := by
    have u := polyAfterFrame.comp polyFirstFrame
    have v := polyAfterFrame.comp polyAfterFrame
    have n := polyFirstFrame.comp polyFirstFrame
    exact combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt u n) (polyNatLt v n)) (polyNotB (polyNatEq u v)))
      (polyNotB (polyHasEdge (polyFirstFrame.comp z) (polyPack v u)))
  have nd := polyTally (P := fun _ l => !hasEdge (afterFrame l) (firstFrame l))
    (polyNotB (polyHasEdge (z.comp polyAfterFrame) (z.comp polyFirstFrame))) (polyConst []) e
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq nd e) (polyAllF g hx e))
    (polyNotB ((d.comp polyAfterFrame).comp polyIsEmpty)))
    (polyNotB ((d.comp polyFirstFrame).comp polyIsEmpty))

-- Move the subtracted term to the left so that all arithmetic uses addition and multiplication.
private def boundOK (n a b k t : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && !decide (a * (k * n) < t * b + a * (k * k))

private theorem boundOK_iff (n a b k t : ℕ) : boundOK n a b k t = true ↔
    0 < k ∧ k < n ∧ t * b ≤ a * (k * (n - k)) := by
  simp only [boundOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  have eq : a * (k * (n - k)) + a * (k * k) = a * (k * n) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel h.le]
  rw [← eq, Nat.add_le_add_iff_right]

private theorem polyBound {n a b k t : Bits → Bits} (hn : IsPolyTime n) (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hk : IsPolyTime k) (ht : IsPolyTime t) :
    IsPolyTime fun s => boundOK (decodeNat (n s)) (decodeNat (a s)) (decodeNat (b s))
      (decodeNat (k s)) (decodeNat (t s)) := by
  have left := polyEncodeAdd (polyEncodeMul ht hb) (polyEncodeMul ha (polyEncodeMul hk hk))
  have right := polyEncodeMul ha (polyEncodeMul hk hn)
  simpa only [boundOK, decode_encodeNat] using combine Bool.and
    (combine Bool.and (polyNatLt (polyConst (encodeNat 0)) hk) (polyNatLt hk hn))
    (polyNotB (polyNatLt right left))

private def verify (x w : Bits) : Bool :=
  let n := firstFrame x
  let es := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  (bitDecode (α := UniformSparsestCutInstance) x).isSome &&
    (bitDecode (α := List ℕ) w).isSome && checkGraph x &&
    allF (fun m v => decide (decodeNat v < decodeNat m)) n w &&
    boundOK (decodeNat n) (decodeNat (firstFrame d)) (decodeNat (afterFrame d))
      (decodeNat (distinctCount natMemRaw w)) (decodeNat (tally crosses w es))

private theorem polyVerify : IsPolyTime fun q : Bits × Bits => verify q.1 q.2 := by
  have un : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  have n := x.comp polyFirstFrame
  have e := (x.comp polyAfterFrame).comp polyFirstFrame
  have d := (x.comp polyAfterFrame).comp polyAfterFrame
  have pp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dec := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pp) pp)
  have l := polyAfterFrame.comp polyFirstFrame
  have k := polyTally (P := fun _ r => !natMemRaw (afterFrame r) (firstFrame r))
    (polyNotB (polyNatMemRaw (l.comp polyAfterFrame) (l.comp polyFirstFrame))) (polyConst []) w
  have p := l.comp polyFirstFrame
  have u := polyNatMemRaw polyFirstFrame (p.comp polyFirstFrame)
  have v := polyNatMemRaw polyFirstFrame (p.comp polyAfterFrame)
  have t := polyTally (P := crosses) (combine Bool.or (combine Bool.and u (polyNotB v))
    (combine Bool.and (polyNotB u) v)) w e
  have valid := combine Bool.and (dec _ x) (polyDecodable_list polyDecodable_nat _ w)
  have small := polyAllF (P := fun m a => decide (decodeNat a < decodeNat m))
    (polyNatLt polyAfterFrame polyFirstFrame) n w
  have test : IsPolyTime fun s => verify (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and valid (polyCheckGraph x)) small)
      (polyBound n (d.comp polyFirstFrame) (d.comp polyAfterFrame) k t)
  refine polyFromRaw test ?_
  rintro ⟨a, b⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)))
    (unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = verify a b
  simp [unframeBits_encode]

private def validCut (i : UniformSparsestCutInstance) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v < i.1) ∧ 0 < S.card ∧ S.card < i.1 ∧
    cutSize i S * i.2.2.2 ≤ i.2.2.1 * (S.card * (i.1 - S.card))

private theorem verify_iff {x w : Bits} {i : UniformSparsestCutInstance} {vs : List ℕ}
    (h : bitDecode x = some i) (hw : bitDecode w = some vs) :
    verify x w = true ↔ WellFormed i ∧ validCut i vs.toFinset := by
  obtain ⟨n, E, a, b⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields h
  obtain ⟨he, hd⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields hd
  have hc := distinctCount_eq (mem := natMemRaw) hw fun _ _ _ _ hvs hv => by
    rw [natMemRaw_eq hvs, List.contains_iff_mem, (Option.some.inj hv : decodeNat _ = _)]
  have hv := crossing_count (i := (n, E, a, b)) he hw
  rw [verify]
  dsimp only
  rw [allF_decode hw (Q := fun v => decide (v < n))]
  · simp only [h, hw, Option.isSome_some, Bool.and_eq_true, true_and, checkGraph_iff h,
      List.all_eq_true, decide_eq_true_eq, hc, hv, boundOK_iff, validCut, List.mem_toFinset,
      (Option.some.inj hn : decodeNat _ = n), (Option.some.inj ha : decodeNat _ = a),
      (Option.some.inj hb : decodeNat _ = b), and_assoc]
  · intro p v hp
    rw [(Option.some.inj hp : decodeNat p = v), (Option.some.inj hn : decodeNat _ = n)]

-- A large side contains a vertex missed by both endpoint projections. Keeping only that
-- vertex gives a nontrivial cut of size zero, even when the vertex range is exponentially big.
private theorem smallCut {i : UniformSparsestCutInstance} (h : UniformSparsestCutFeasible i) :
    ∃ S, validCut i S ∧ S.card ≤ 2 * i.2.1.length + 1 := by
  obtain ⟨S, hS⟩ := h
  by_cases hc : S.card ≤ 2 * i.2.1.length + 1
  · exact ⟨S, hS, hc⟩
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have he : ends.toFinset.card < S.card := by
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    simp only [ends, List.length_append, List.length_map]
    omega
  obtain ⟨v, hv, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  have hz : cutSize i {v} = 0 := by
    unfold cutSize
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro e hem
    have h₁ : e.1 ≠ v := fun heq => hn (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, hem, heq⟩)))
    have h₂ : e.2 ≠ v := fun heq => hn (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map.mpr ⟨e, hem, heq⟩)))
    simp [h₁, h₂]
  have hvn := hS.1 v hv
  have hn' : 1 < i.1 := by have := hS.2.2.1; omega
  exact ⟨{v}, by simp [validCut, hvn, hn', hz], by simp⟩

open Polynomial in
private noncomputable def budget : Polynomial ℕ := (2 * X + 1) * (2 * (X + 1) + 1)

private theorem fits {x : Bits} {i : UniformSparsestCutInstance} (hx : bitDecode x = some i)
    {S : Finset ℕ} (h : validCut i S) (hc : S.card ≤ 2 * i.2.1.length + 1) :
    (bitEncode S.toList).length ≤ budget.eval x.length := by
  obtain ⟨n, E, d⟩ := i
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have hsize : n.size ≤ x.length + 1 := by
    rw [← hn]
    have := length_frames x
    exact (size_payload _).trans (by omega)
  have hlen := decoded_middle_list_length_le hx
  have hbits := list_nat_encode_length_le S.toList (x.length + 1) fun v hv =>
    (Nat.size_le_size (h.1 v (Finset.mem_toList.mp hv)).le).trans hsize
  apply hbits.trans
  simp only [budget, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one, Finset.length_toList]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 1))

/-- **UNIFORM SPARSEST CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem uniformSparsestCut_mem_NP :
    uniformSparsestCutDec ∈ Cslib.Complexity.NP := by
  refine ⟨budget, _, polyVerify, ?_⟩
  intro x
  cases hx : bitDecode (α := UniformSparsestCutInstance) x with
  | none => simp [uniformSparsestCutDec, hx, verify]
  | some i =>
    simp only [uniformSparsestCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨S, hs, hc⟩ := smallCut hf
      refine ⟨bitEncode S.toList, fits hx hs hc, (verify_iff hx (bitDecode_bitEncode _)).mpr ?_⟩
      exact ⟨hi, by simpa using hs⟩
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := List ℕ) w with
      | none => simp [verify, hd] at hw
      | some vs =>
        obtain ⟨hi, hc⟩ := (verify_iff hx hd).mp hw
        exact ⟨hi, vs.toFinset, hc⟩

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
