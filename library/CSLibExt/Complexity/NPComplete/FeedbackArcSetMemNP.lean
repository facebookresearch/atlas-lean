/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Sort

/-!
# FEEDBACK ARC SET belongs to NP

The vertex count is binary, so even writing down a full permutation can take exponential
space. A certificate lists only the incident vertices in order. In fact the verifier can
use *any* list as a ranking by first occurrence, charging for ties (two absent endpoints).
Sorting all vertices by rank therefore proves soundness without checking the certificate
for duplicates or coverage. Only the proof, never the verifier, performs that sort.

Two bounded iterations on raw frames find the first endpoint of an arc and tally the
charged arcs. The outer iteration also detects duplicate arcs by decoded value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def charged (w : List ℕ) (e : ℕ × ℕ) : Bool := decide (w.idxOf e.2 ≤ w.idxOf e.1)

private theorem feasible_of_cost {i : FeedbackArcSetInstance} (hi : WellFormed i)
    (w : List ℕ) (h : (i.2.1.filter (charged w)).length ≤ i.2.2) : FeedbackArcSetFeasible i := by
  let cmp (a b : ℕ) := decide (w.idxOf a ≤ w.idxOf b)
  let ord := (List.range i.1).mergeSort cmp
  have hp : ord.Perm (List.range i.1) := List.mergeSort_perm _ _
  have hs := List.pairwise_mergeSort (le := cmp)
    (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp [cmp, le_total]) (List.range i.1)
  refine ⟨ord, hp, le_trans ((hi.1.filter _).length_le_of_subset ?_) h⟩
  intro e he
  obtain ⟨he, hb⟩ := List.mem_filter.mp he
  obtain ⟨hu, hv, -⟩ := hi.2 e he
  have hm (a : ℕ) (ha : a < i.1) : ord.idxOf a < ord.length :=
    List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
  have ht := List.pairwise_iff_getElem.mp hs _ _ (hm _ hv) (hm _ hu) (of_decide_eq_true hb)
  rw [List.getElem_idxOf, List.getElem_idxOf] at ht
  exact List.mem_filter.mpr ⟨he, ht⟩

private theorem filter_ranks (p : ℕ → Bool) {u v : ℕ} (hu : p u) (hv : p v) (l : List ℕ) :
    (l.filter p).idxOf v ≤ (l.filter p).idxOf u ↔ l.idxOf v ≤ l.idxOf u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a
    · simp only [List.filter_cons_of_pos ha, List.idxOf_cons]
      split_ifs <;> simp [ih]
    · have au : a ≠ u := by rintro rfl; contradiction
      have av : a ≠ v := by rintro rfl; contradiction
      simp [ha, au, av, ih]

private theorem short_order {x : Bits} {i : FeedbackArcSetInstance} (hx : bitDecode x = some i)
    (hi : WellFormed i) (hf : FeedbackArcSetFeasible i) :
    ∃ w : List ℕ, (bitEncode w).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) ∧
      (i.2.1.filter (charged w)).length ≤ i.2.2 := by
  obtain ⟨ord, hp, hk⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let p (a : ℕ) := decide (a ∈ ends)
  refine ⟨ord.filter p, ?_, ?_⟩
  · have hn : i.1.size ≤ x.length + 1 := by
      obtain ⟨b, r, he, hb, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
      have hd : decodeNat b = i.1 := Option.some.inj hb
      rw [← hd, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he]
      apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le b).trans
      simp only [List.length_append, length_delimit]
      omega
    have hs : ord.filter p ⊆ ends := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
    have hl := ((hp.nodup_iff.mpr List.nodup_range).filter p).length_le_of_subset hs
    have hm := decoded_middle_list_length_le (a := i.1) (bs := i.2.1) (c := i.2.2) hx
    simp only [ends, List.length_append, List.length_map] at hl
    refine (list_nat_encode_length_le _ (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro a ha
    have ha' := List.mem_range.mp (hp.mem_iff.mp (List.mem_filter.mp ha).1)
    exact (Nat.size_le_size ha'.le).trans hn
  · refine le_trans (le_of_eq (congrArg List.length (List.filter_congr ?_))) hk
    intro e he
    have hu : p e.1 := by simp [p, ends, List.mem_map_of_mem he]
    have hv : p e.2 := by simp [p, ends, List.mem_map_of_mem he]
    have hm := hp.mem_iff.mpr (List.mem_range.mpr (hi.2 e he).2.1)
    have hne : ord.idxOf e.2 ≠ ord.idxOf e.1 := mt (List.idxOf_inj hm).mp (hi.2 e he).2.2.symm
    simp only [charged, filter_ranks p hu hv, le_iff_lt_or_eq, hne, or_false]

/-! ### Finding the first endpoint -/

-- State: a framed arc followed by the unexamined part of the certificate. Freeze at a hit.
private def seek (s : Bits) : Bits :=
  let a := firstFrame s
  let r := afterFrame s
  let z := decodeNat (firstFrame r)
  delimit a ++ (if decide (z = decodeNat (firstFrame a)) || decide (z = decodeNat (afterFrame a))
    then r else afterFrame r)

private def bill (s : Bits) : Bool :=
  (afterFrame s).isEmpty ||
    decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (firstFrame s)))

private def run (step : Bits → Bits) (s : Bits) : Bits := step^[(bitEncode s).length + 1] s

private theorem seek_spec (a : Bits) (bs : List Bits) (k : ℕ) (hk : bs.length ≤ k) :
    bill (seek^[k] (delimit a ++ (bs.map delimit).flatten)) =
      charged (bs.map decodeNat) (decodeNat (firstFrame a), decodeNat (afterFrame a)) := by
  induction bs generalizing k with
  | nil =>
    have h : seek (delimit a ++ []) = delimit a ++ [] := by
      simp only [seek, firstFrame_delimit, afterFrame_delimit, afterFrame_nil, ite_self]
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed h]
    simp only [bill, afterFrame_delimit, List.isEmpty_nil, Bool.true_or, charged, List.map_nil,
      List.idxOf_nil, Nat.le_refl, decide_true]
  | cons b bs ih =>
    obtain _ | k := k
    · simp at hk
    simp only [List.map_cons, List.flatten_cons]
    by_cases hit : decodeNat b = decodeNat (firstFrame a) ∨ decodeNat b = decodeNat (afterFrame a)
    · have h : seek (delimit a ++ (delimit b ++ (bs.map delimit).flatten)) =
          delimit a ++ (delimit b ++ (bs.map delimit).flatten) := by
        simp [seek, hit]
      rw [Function.iterate_fixed h]
      have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> rfl
      simp only [bill, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_or, charged,
        List.idxOf_cons, beq_iff_eq]
      split_ifs <;> simp_all
    · push Not at hit
      rw [Function.iterate_succ_apply]
      simpa only [seek, firstFrame_delimit, afterFrame_delimit, charged, List.idxOf_cons,
        beq_iff_eq, hit.1, hit.2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Nat.add_le_add_iff_right] using ih k (by simpa using hk)

private theorem polySeek : IsPolyTime (run seek) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hz := r.comp f
  have hs : IsPolyTime seek := polyPack f (polyIte
    (combine Bool.or (polyNatEq hz (f.comp f)) (polyNatEq hz (f.comp r))) r (r.comp r))
  apply hs.iterate 3
  intro s
  have := length_frames s
  have := length_afterFrame_le (afterFrame s)
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [seek, List.length_append, length_delimit]
  split <;> omega

private def arc (a : Bits) : ℕ × ℕ := (decodeNat (firstFrame a), decodeNat (afterFrame a))

private theorem arc_eq {a : Bits} {e : ℕ × ℕ} (h : bitDecode a = some e) : arc a = e :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem bill_eq {W : Bits} {w : List ℕ} (hw : bitDecode W = some w) (a : Bits) :
    bill (run seek (delimit a ++ W)) = charged w (arc a) := by
  rw [decode_list_nat] at hw
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hb, run]
  apply seek_spec
  rw [length_bitEncode_bits, List.length_append]
  have := length_le_length_flatten_delimit bs
  omega

/-! ### Counting charges and checking distinctness -/

private def matchesArc (a b : Bits) : Bool :=
  decide ((arc a).1 = (arc b).1) && decide ((arc a).2 = (arc b).2)

-- A frozen nonempty suffix witnesses a duplicate. Each charge adds one empty frame.
private def state (W c E : Bits) : Bits := delimit W ++ (delimit c ++ E)

private def tally (s : Bits) : Bits :=
  let W := firstFrame s
  let c := firstFrame (afterFrame s)
  let E := afterFrame (afterFrame s)
  let a := firstFrame E
  if E.isEmpty || anyF matchesArc a (afterFrame E) then state W c E
  else state W (if bill (run seek (delimit a ++ W)) then delimit [] ++ c else c) (afterFrame E)

private def finish (K s : Bits) : Bool :=
  (afterFrame (afterFrame s)).isEmpty && !frameLt K (firstFrame (afterFrame s))

private theorem duplicate_iff {a : Bits} {e : ℕ × ℕ} (ha : bitDecode a = some e)
    {bs : List Bits} {es : List (ℕ × ℕ)}
    (hs : List.Forall₂ (fun b d => bitDecode b = some d) bs es) :
    anyF matchesArc a (bs.map delimit).flatten = true ↔ e ∈ es := by
  have hd : bitDecode (bs.map delimit).flatten = some es := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hs
  rw [anyF_decode (Q := fun d => decide (e = d)) hd]
  · simp
  · intro b d hb
    simp [matchesArc, arc_eq ha, arc_eq hb, Prod.ext_iff]

private theorem tally_spec {W : Bits} {w : List ℕ} (hw : bitDecode W = some w) (K : Bits)
    {bs : List Bits} {es : List (ℕ × ℕ)}
    (hs : List.Forall₂ (fun b d => bitDecode b = some d) bs es)
    (k n : ℕ) (hk : es.length ≤ k) :
    finish K (tally^[k] (state W (bitEncode (List.replicate n (0 : ℕ)))
      (bs.map delimit).flatten)) = true ↔
      es.Nodup ∧ n + (es.filter (charged w)).length ≤ decodeNat K := by
  induction hs generalizing k n with
  | nil =>
    have h (c : Bits) : tally (state W c []) = state W c [] := by
      simp only [tally, state, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.true_or, ↓reduceIte]
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed (h _)]
    simp only [finish, state, firstFrame_delimit, afterFrame_delimit,
      frameLt_decode (bitDecode_bitEncode _) K]
    simp
  | @cons b e bs es hb hs ih =>
    obtain _ | k := k
    · simp at hk
    simp only [List.map_cons, List.flatten_cons]
    have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by cases b <;> rfl
    by_cases he : e ∈ es
    · have hd := (duplicate_iff hb hs).mpr he
      have h (c : Bits) : tally (state W c (delimit b ++ (bs.map delimit).flatten)) =
          state W c (delimit b ++ (bs.map delimit).flatten) := by
        simp only [tally, state, firstFrame_delimit, afterFrame_delimit, hd, Bool.or_true,
          ↓reduceIte]
      rw [Function.iterate_fixed (h _)]
      simp only [finish, state, afterFrame_delimit, hn, Bool.false_and, Bool.false_eq_true,
        List.nodup_cons, he, not_true_eq_false, false_and]
    · have hd := mt (duplicate_iff hb hs).mp he
      rw [Function.iterate_succ_apply]
      have step (c : Bits) : tally (state W c (delimit b ++ (bs.map delimit).flatten)) =
          state W (if charged w e then delimit [] ++ c else c) (bs.map delimit).flatten := by
        simp only [tally, state, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_or,
          hd, Bool.false_eq_true, ↓reduceIte, bill_eq hw, arc_eq hb]
      rw [step, List.nodup_cons, List.filter_cons]
      have hk' : es.length ≤ k := Nat.le_of_succ_le_succ hk
      split
      · have hc : delimit [] ++ bitEncode (List.replicate n (0 : ℕ)) =
            bitEncode (List.replicate (n + 1) (0 : ℕ)) := by rw [List.replicate_succ]; rfl
        rw [hc, ih k (n + 1) hk', List.length_cons]
        simp [he, Nat.add_assoc, Nat.add_comm 1]
      · rw [ih k n hk']
        simp [he]

private theorem polyTally : IsPolyTime (run tally) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have c := r.comp f
  have es := r.comp r
  have hm : IsPolyTime fun s => matchesArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) c) (polyNatEq (f.comp r) es)
  have hb : IsPolyTime bill :=
    combine Bool.or (r.comp polyIsEmpty) (polyNatEq c (f.comp r))
  have hit := ((polyPack (es.comp f) f).comp polySeek).comp hb
  have stop := combine Bool.or (es.comp polyIsEmpty) (polyAnyF hm (es.comp f) (es.comp r))
  have ht : IsPolyTime tally := polyIte stop (polyPack f (polyPack c es))
    (polyPack f (polyPack (polyIte hit (polyPack (polyConst []) c) c) (es.comp r)))
  apply ht.iterate 12
  intro s
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_afterFrame_le (afterFrame (afterFrame s))
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [tally]
  split_ifs <;> simp only [state, List.length_append, length_delimit, List.length_nil] <;> omega

private theorem finish_iff {W E : Bits} {w : List ℕ} {es : List (ℕ × ℕ)}
    (hw : bitDecode W = some w) (he : bitDecode E = some es) (K : Bits) :
    finish K (run tally (state W [] E)) = true ↔
      es.Nodup ∧ (es.filter (charged w)).length ≤ decodeNat K := by
  have hlen : es.length ≤ (bitEncode (state W [] E)).length + 1 := by
    have := decoded_list_length_le he
    rw [length_bitEncode_bits]
    simp only [state, List.length_append]
    omega
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some es at he
  obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp he
  have h := tally_spec hw K (List.mapM_eq_some_iff_forall₂.mp hbs) _ 0 hlen
  rw [← blocks_decode_sound hb, Nat.zero_add] at h
  exact h

/-! ### Verification on arbitrary bitstrings -/

private def validArc (N a : Bits) : Bool :=
  decide ((arc a).1 < decodeNat N) && decide ((arc a).2 < decodeNat N) &&
    !decide ((arc a).1 = (arc a).2)

private def verify (q : Bits × Bits) : Bool :=
  let E := firstFrame (afterFrame q.1)
  (bitDecode (α := FeedbackArcSetInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome && allF validArc (firstFrame q.1) E &&
    finish (afterFrame (afterFrame q.1)) (run tally (state q.2 [] E))

private theorem verify_iff {x W : Bits} {i : FeedbackArcSetInstance} {w : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode W = some w) :
    verify (x, W) = true ↔ WellFormed i ∧ (i.2.1.filter (charged w)).length ≤ i.2.2 := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true, finish_iff hw he,
    hk', WellFormed]
  rw [allF_decode (Q := fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)) he]
  · simp [and_assoc, and_left_comm]
  · intro a e ha
    simp [validArc, arc_eq ha, hn', Bool.and_assoc]

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp bits
  have w := r.comp bits
  have e := (x.comp r).comp f
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable FeedbackArcSetInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat)
  have hv : IsPolyTime fun s => validArc (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (r.comp f) f) (polyNatLt (r.comp r) f))
      (polyNotB (polyNatEq (r.comp f) (r.comp r)))
  have ht := (polyPack w (polyPack (polyConst []) e)).comp polyTally
  have hfinish := combine Bool.and (((ht.comp r).comp r).comp polyIsEmpty)
    (polyNotB (polyFrameLt ((x.comp r).comp r) ((ht.comp r).comp f)))
  have hdecode := combine Bool.and (hi _ x) (polyDecodable_list polyDecodable_nat _ w)
  apply polyFromRaw (combine Bool.and (combine Bool.and hdecode (polyAllF hv (x.comp f) e)) hfinish)
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-- **FEEDBACK ARC SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem feedbackArcSet_mem_NP :
    feedbackArcSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨2 * Polynomial.X * (2 * (Polynomial.X + 1) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := FeedbackArcSetInstance) x with
  | none => simp [feedbackArcSetDec, hx, verify]
  | some i =>
    simp only [feedbackArcSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨w, hlen, hc⟩ := short_order hx hi hf
      exact ⟨bitEncode w, by simpa using hlen, (verify_iff hx (bitDecode_bitEncode w)).mpr ⟨hi, hc⟩⟩
    · rintro ⟨W, -, hv⟩
      cases hw : bitDecode (α := List ℕ) W with
      | none => simp [verify, hw] at hv
      | some w =>
        obtain ⟨hi, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, feasible_of_cost hi w hc⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
