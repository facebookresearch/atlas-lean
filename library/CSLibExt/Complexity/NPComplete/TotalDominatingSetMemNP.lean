/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TOTAL DOMINATING SET belongs to NP

The certificate lists the chosen vertices. Every vertex must occur on an edge, so the verifier
first compares the binary vertex count with twice the number of edges. Even for the remaining
inputs it need not construct a vertex list: it checks domination at zero and at the successor
of each endpoint, whenever in range. A dominated vertex is itself an endpoint, so induction
covers the entire vertex set. This includes the chosen vertices themselves.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

/-! ### The verifier on framed bit strings -/

private def occurs (es a b : Bits) : Bool :=
  anyF (fun p e => decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))) (delimit a ++ b) es

private def probe (n es w v : Bits) : Bool :=
  !decide (decodeNat v < decodeNat n) ||
    anyF (fun p u => occurs (afterFrame p) u (firstFrame p) ||
      occurs (afterFrame p) (firstFrame p) u) (delimit v ++ es) w

private def nextLabel (a : Bits) : Bits := encodeNat (decodeNat a + decodeNat (encodeNat 1))

private def sweep (n es w : Bits) : Bool :=
  probe n es w [] && allF (fun p e =>
    probe (firstFrame p) (firstFrame (afterFrame p)) (afterFrame (afterFrame p))
      (nextLabel (firstFrame e)) &&
    probe (firstFrame p) (firstFrame (afterFrame p)) (afterFrame (afterFrame p))
      (nextLabel (afterFrame e))) (delimit n ++ (delimit es ++ w)) es

private def verify (q : Bits × Bits) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := TotalDominatingSetInstance) q.1).isSome &&
    (frameLt n (es ++ es) || frameCountEq n (es ++ es)) &&
    GraphColoring.Verification.gcCheck (delimit n ++ (delimit es ++ n)) es &&
    (bitDecode (α := List ℕ) q.2).isSome && !frameLt k q.2 && sweep n es q.2

private theorem polyOccurs {es a b : Bits → Bits} (he : IsPolyTime es) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => occurs (es s) (a s) (b s) := by
  unfold occurs
  apply polyAnyF _ (polyPack ha hb) he
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyProbe {n es w v : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es)
    (hw : IsPolyTime w) (hv : IsPolyTime v) :
    IsPolyTime fun s => probe (n s) (es s) (w s) (v s) := by
  unfold probe
  refine combine Bool.or (polyNotB (polyNatLt hv hn)) ?_
  apply polyAnyF _ (polyPack hv he) hw
  have hp := polyFirstFrame.comp polyAfterFrame
  have hq := polyFirstFrame.comp polyFirstFrame
  exact combine Bool.or (polyOccurs hp polyAfterFrame hq) (polyOccurs hp hq polyAfterFrame)

private theorem polySweep {n es w : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es)
    (hw : IsPolyTime w) : IsPolyTime fun s => sweep (n s) (es s) (w s) := by
  unfold sweep
  refine combine Bool.and (polyProbe hn he hw (polyConst [])) ?_
  apply polyAllF _ (polyPack hn (polyPack he hw)) he
  have a := polyFirstFrame.comp polyFirstFrame
  have b := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have c := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have one := polyConst (encodeNat 1)
  exact combine Bool.and
    (polyProbe a b c (polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) one))
    (polyProbe a b c (polyEncodeAdd (polyAfterFrame.comp polyAfterFrame) one))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hp : PolyDecodable Edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hd := polyAppend he he
  have count := combine Bool.or (polyFrameLt hn hd) (polyFrameCountEq hn hd)
  have graph := (polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have valid := combine Bool.and (combine Bool.and (hi _ hx) count) graph
  have cert := combine Bool.and valid (polyDecodable_list polyDecodable_nat _ hw)
  refine polyFromRaw (combine Bool.and (combine Bool.and cert (polyNotB (polyFrameLt hk hw)))
    (polySweep hn he hw)) ?_
  rintro ⟨x, w⟩
  simp only [verify, Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++
    bitEncode w from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Correctness of the endpoint sweep -/

private theorem occurs_eq {es : Bits} {E : Edges} (he : bitDecode es = some E) (a b : Bits) :
    occurs es a b = decide ((decodeNat a, decodeNat b) ∈ E) := by
  unfold occurs
  rw [anyF_decode he (Q := fun e => decide ((decodeNat a, decodeNat b) = e))]
  · rw [Bool.eq_iff_iff, List.any_eq_true]
    simp
  rintro e ⟨u, v⟩ h
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  simp [(Option.some.inj hu : decodeNat (firstFrame e) = u),
    (Option.some.inj hv : decodeNat (afterFrame e) = v)]

private def dominated (E : Edges) (D : List ℕ) (v : ℕ) : Bool :=
  D.any fun u => decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

private theorem dominated_iff {E : Edges} {D : List ℕ} {v : ℕ} :
    dominated E D v = true ↔ ∃ u ∈ D, (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [dominated, List.any_eq_true]

private def testAt (n : ℕ) (E : Edges) (D : List ℕ) (v : ℕ) : Bool :=
  !decide (v < n) || dominated E D v

private theorem probe_eq {es w : Bits} {E : Edges} {D : List ℕ} (he : bitDecode es = some E)
    (hw : bitDecode w = some D) (n v : Bits) :
    probe n es w v = testAt (decodeNat n) E D (decodeNat v) := by
  unfold probe testAt dominated
  congr 1
  apply anyF_decode hw
  intro a u h
  simp only [afterFrame_delimit, firstFrame_delimit, occurs_eq he,
    (Option.some.inj h : decodeNat a = u)]

private theorem sweep_iff {es w : Bits} {E : Edges} {D : List ℕ} (he : bitDecode es = some E)
    (hw : bitDecode w = some D) (n : Bits) :
    sweep n es w = true ↔ ∀ v < decodeNat n, dominated E D v = true := by
  unfold sweep
  rw [probe_eq he hw, allF_decode he (Q := fun e => testAt (decodeNat n) E D (e.1 + 1) &&
    testAt (decodeNat n) E D (e.2 + 1))]
  · have ht (v : ℕ) : testAt (decodeNat n) E D v = true ↔
        (v < decodeNat n → dominated E D v = true) := by
      by_cases h : v < decodeNat n <;> simp [testAt, h]
    simp only [Bool.and_eq_true, List.all_eq_true, ht, (decodeNat_eq_zero_iff []).mpr rfl]
    constructor
    · rintro ⟨hz, hs⟩ v hv
      induction v with
      | zero => exact hz hv
      | succ v ih =>
        obtain ⟨u, _, h | h⟩ := dominated_iff.mp (ih (by omega))
        · exact (hs _ h).2 hv
        · exact (hs _ h).1 hv
    · exact fun h => ⟨h 0, fun _ _ => ⟨h _, h _⟩⟩
  rintro e ⟨u, v⟩ h
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  simp only [afterFrame_delimit, firstFrame_delimit, probe_eq he hw, nextLabel, decode_encodeNat,
    (Option.some.inj hu : decodeNat (firstFrame e) = u),
    (Option.some.inj hv : decodeNat (afterFrame e) = v)]

/-! ### The vertex bound and graph validity -/

private theorem count_iff {es : Bits} {E : Edges} (he : bitDecode es = some E) (n : Bits) :
    (frameLt n (es ++ es) || frameCountEq n (es ++ es)) = true ↔ decodeNat n ≤ 2 * E.length := by
  change (undelimitBlocks es).bind (List.mapM bitDecode) = some E at he
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp he
  have hlen := length_eq_of_mapM_eq_some _ hm
  have h : undelimitBlocks (es ++ es) = some (bs ++ bs) := by
    rw [blocks_decode_sound hb, ← List.flatten_append, ← List.map_append,
      undelimitBlocks_flatten_delimit]
  simp only [frameLt, frameCountEq, h, List.length_append, Bool.or_eq_true, decide_eq_true_eq]
  omega

-- With the endpoint labels themselves as colours, the graph-colouring check imposes exactly
-- the conditions on the edge list: the colouring constraints hold automatically.
open GraphColoring.Verification in
private theorem graph_iff (i : TotalDominatingSetInstance) :
    ok i.1 i.1 i.2.1 i.2.1 = true ↔ WellFormed i := by
  refine ⟨fun h => (sound h).1, fun ⟨hnd, he⟩ => ?_⟩
  have recEq := recs_map i.2.1 id
  rw [List.map_id] at recEq
  simp only [ok, recEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map, true_and, id_eq]
  refine ⟨⟨eq_or_ne _ _, fun e hm => (single_iff ..).mpr ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hne, -⟩ := he e hm
    exact ⟨ha, hb, ha, hb, hne, hne⟩
  · apply hnd.imp_of_mem
    intro a b ha hb hab
    refine (pairOk_iff ..).mpr ⟨fun h => hab (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    apply (he a ha).2.2.2
    exact (show b = (a.2, a.1) from Prod.ext h₂.symm h₁.symm) ▸ hb

private theorem verify_iff {x w : Bits} {i : TotalDominatingSetInstance} {D : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    verify (x, w) = true ↔ i.1 ≤ 2 * i.2.1.length ∧ WellFormed i ∧ D.length ≤ i.2.2 ∧
      ∀ v < i.1, dominated i.2.1 D v = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (i.1, i.2.1, i.1) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, and_true,
    count_iff he, GraphColoring.Verification.gcCheck, hg, he, graph_iff i, frameLt_decode hw,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, sweep_iff he hw, and_assoc,
    (Option.some.inj hn : decodeNat (firstFrame x) = i.1),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2)]

/-! ### Passing between certificates and finite sets -/

private theorem soundness {i : TotalDominatingSetInstance} {D : List ℕ} (hw : WellFormed i)
    (hk : D.length ≤ i.2.2) (hd : ∀ v < i.1, dominated i.2.1 D v = true) :
    TotalDominatingSetFeasible i := by
  let S := Finset.univ.filter fun u : Fin i.1 => u.val ∈ D
  have mem (u : Fin i.1) : u ∈ S ↔ u.val ∈ D := by simp [S]
  refine ⟨S, ?_, fun v => ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le D).trans hk)
    exact Finset.card_le_card_of_injOn Fin.val
      (fun u hu => List.mem_toFinset.mpr ((mem u).mp hu)) Fin.val_injective.injOn
  · obtain ⟨u, hu, h | h⟩ := dominated_iff.mp (hd v v.isLt)
    · exact ⟨⟨u, (hw.2 _ h).1⟩, (mem _).mpr hu,
        fun e => (hw.2 _ h).2.2.1 (congrArg Fin.val e), Or.inl h⟩
    · exact ⟨⟨u, (hw.2 _ h).2.1⟩, (mem _).mpr hu,
        fun e => (hw.2 _ h).2.2.1 (congrArg Fin.val e.symm), Or.inr h⟩

private theorem vertex_bound {i : TotalDominatingSetInstance} (hf : TotalDominatingSetFeasible i) :
    i.1 ≤ 2 * i.2.1.length := by
  obtain ⟨S, _, hd⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hs : Finset.range i.1 ⊆ ends.toFinset := by
    intro v hv
    obtain ⟨u, _, _, h | h⟩ := hd ⟨v, Finset.mem_range.mp hv⟩
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem h))
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  simpa [ends, two_mul] using (Finset.card_le_card hs).trans (List.toFinset_card_le ends)

/-- **TOTAL DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalDominatingSet_mem_NP :
    totalDominatingSetDec ∈ Cslib.Complexity.NP := by
  let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  refine ⟨p * (Polynomial.C 2 * p + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TotalDominatingSetInstance) x with
  | none => simp [totalDominatingSetDec, hx, verify]
  | some i =>
    simp only [totalDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hn := vertex_bound hf
      obtain ⟨S, hk, hd⟩ := hf
      let D := (S.image Fin.val).toList
      have hl : D.length ≤ S.card := by simpa [D] using Finset.card_image_le (f := Fin.val) (s := S)
      refine ⟨bitEncode D, ?_, (verify_iff hx (bitDecode_bitEncode D)).mpr
        ⟨hn, hw, hl.trans hk, fun v hv => dominated_iff.mpr ?_⟩⟩
      · have hn' : i.1 ≤ 2 * x.length := hn.trans
          (Nat.mul_le_mul_left _ (decoded_middle_list_length_le hx))
        have hs : S.card ≤ i.1 := by simpa using Finset.card_le_univ S
        simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one]
        apply bounded_nat_list_encode_length_le _ _ ((hl.trans hs).trans hn')
        intro a ha
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
        exact u.isLt.trans_le hn'
      · obtain ⟨u, hu, huv⟩ := hd ⟨v, hv⟩
        exact ⟨u.val, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hu), huv.2⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at hv
      | some D =>
        obtain ⟨_, hi, hk, hd⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, soundness hi hk hd⟩

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
