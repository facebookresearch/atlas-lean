/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Induced matching on bipartite graphs belongs to NP

A certificate lists the selected edges and two sparse colorings, one for the input graph and
one for the selection. The GRAPH COLORING verifier also checks simplicity, so the second check
prevents counting a selected edge twice. Neither coloring needs entries for isolated vertices.

For each input edge `(u, v)`, any selected edges incident to `u` and `v` respectively must be
equal. Taking the input edge itself to be a selected edge rules out shared endpoints. Testing
both orders of the selected edges rules out connections in either direction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification
open MaximumInducedMatching (MaximumInducedMatchingInstance MaximumInducedMatchingFeasible)
open MaximumLeafSpanningTree (touches length_encode_list_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Certificate := Edges × Edges × Edges

private def compatible (e p q : ℕ × ℕ) : Bool :=
  decide (p = q) || !(touches e.1 p && touches e.2 q)

private theorem compatible_iff (e p q : ℕ × ℕ) : compatible e p q = true ↔
    (e.1 = p.1 ∨ e.1 = p.2) → (e.2 = q.1 ∨ e.2 = q.2) → p = q := by
  simp only [compatible, touches, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  grind

private def check (n K : ℕ) (E C D M : Edges) : Bool :=
  ok n 2 E C && ok n 2 M D && decide (0 < K) &&
    (decide (K < M.length) || decide (M.length = K)) &&
    (M.all fun p => E.any fun e => decide (p = e)) &&
    E.all fun e => M.all fun p => M.all (compatible e p)

private theorem sound_check {n K : ℕ} {E C D M : Edges} (h : check n K E C D M = true) :
    WellFormed (n, E, K) ∧ MaximumInducedMatchingFeasible (n, E, K) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, compatible_iff] at h
  obtain ⟨⟨⟨⟨⟨hE, hM⟩, hpos⟩, hlen⟩, hsub⟩, hc⟩ := h
  obtain ⟨hw, hb⟩ := sound hE
  have hME : M ⊆ E := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := hsub p hp
    exact he
  -- Put the duplicate-free selection in input order.
  obtain ⟨L, hperm, hL⟩ := (sound hM).1.1.subperm hME
  refine ⟨⟨hw, hb, hpos⟩, L, hL, hperm.length_eq ▸ (show K ≤ M.length by omega), ?_, ?_⟩
  · intro p hp q hq hne
    have hp' := hperm.mem_iff.mp hp
    have hq' := hperm.mem_iff.mp hq
    have h₁ := hc p (hME hp') q hq' p hp'
    have h₂ := hc p (hME hp') p hp' q hq'
    exact ⟨fun h => hne (h₁ (.inl h) (.inr rfl)).symm,
      fun h => hne (h₁ (.inr h) (.inr rfl)).symm,
      fun h => hne (h₂ (.inl rfl) (.inl h)), fun h => hne (h₂ (.inl rfl) (.inr h))⟩
  · intro e he p hp q hq hne
    have hp' := hperm.mem_iff.mp hp
    have hq' := hperm.mem_iff.mp hq
    rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact hne (hc e he p hp' q hq' hu hv)
    · exact hne (hc e he q hq' p hp' hu hv).symm

/-! ## The check on framed bit strings -/

private def readEdge (b : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem readEdge_eq {b : List Bool} {e : ℕ × ℕ} (h : bitDecode b = some e) :
    readEdge b = e := by
  obtain ⟨hu, hv⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

/-- For an input edge `e`, test the two selected edges in order. Each nested loop receives
its fixed arguments in its first frame. -/
private def row (m e : List Bool) : Bool :=
  allF (fun z p => allF (fun y q =>
    compatible (readEdge (firstFrame y)) (readEdge (afterFrame y)) (readEdge q))
      (delimit (firstFrame z) ++ p) (afterFrame z)) (delimit e ++ m) m

private theorem row_eq {m b : List Bool} {M : Edges} {e : ℕ × ℕ}
    (hm : bitDecode m = some M) (hb : bitDecode b = some e) :
    row m b = M.all fun p => M.all (compatible e p) := by
  apply allF_decode hm
  intro a p ha
  simp only [firstFrame_delimit, afterFrame_delimit]
  apply allF_decode hm
  intro d q hd
  rw [firstFrame_delimit, afterFrame_delimit, readEdge_eq hb, readEdge_eq ha, readEdge_eq hd]

private def twoColors (n es cs : List Bool) : Bool :=
  gcCheck (delimit n ++ (delimit es ++ bitEncode (2 : ℕ))) cs

private theorem twoColors_eq {a es cs : List Bool} {n : ℕ} {E C : Edges}
    (hn : bitDecode a = some n) (he : bitDecode es = some E) (hc : bitDecode cs = some C) :
    twoColors a es cs = ok n 2 E C := by
  simp only [twoColors, gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some, hc]

private def fields (n es k c d m : List Bool) : Bool :=
  twoColors n es c && twoColors n m d && decide (decodeNat [] < decodeNat k) &&
    (frameLt k m || frameCountEq k m) &&
    allF (fun xs p => anyF (fun a b => decide (readEdge a = readEdge b)) p xs) es m &&
    allF row m es

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumInducedMatchingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem verify_eq {x w : List Bool} {n K : ℕ} {E C D M : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, D, M)) :
    verify (x, w) = check n K E C D M := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hs⟩ := decode_pair_fields hw
  obtain ⟨hd, hm⟩ := decode_pair_fields hs
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [fields, twoColors_eq hn he hc, twoColors_eq hn hm hd, frameLt_decode hm,
    frameCountEq_decode hm, Option.some.inj hk, allF_decode he (fun _ _ h => row_eq hm h),
    allF_decode hm (Q := fun p => E.any fun e => decide (p = e)) fun a p ha => by
      apply anyF_decode he
      intro b e hb
      rw [readEdge_eq ha, readEdge_eq hb]]
  rfl

/-! ## Polynomial time -/

private theorem polyEdgeEq {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => decide (readEdge (a s) = readEdge (b s)) := by
  simp only [readEdge, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

private theorem polyTouches {v p : List Bool → List Bool} (hv : IsPolyTime v)
    (hp : IsPolyTime p) : IsPolyTime fun s => touches (decodeNat (v s)) (readEdge (p s)) :=
  combine Bool.or (polyNatEq (hp.comp polyFirstFrame) hv) (polyNatEq (hp.comp polyAfterFrame) hv)

private theorem polyRow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  unfold row
  refine polyAllF ?_ (polyPack ha hf) hf
  refine polyAllF ?_ (polyPack (hf.comp hf) ha) (hf.comp ha)
  have he := hf.comp hf
  have hp := hf.comp ha
  exact combine Bool.or (polyEdgeEq hp ha) (polyNotB (combine Bool.and
    (polyTouches (he.comp hf) hp) (polyTouches (he.comp ha) ha)))

private theorem polyTwoColors {n es cs : List Bool → List Bool}
    (hn : IsPolyTime n) (he : IsPolyTime es) (hc : IsPolyTime cs) :
    IsPolyTime fun s => twoColors (n s) (es s) (cs s) :=
  (StreamScan.polyPair (polyPack hn (polyPack he (polyConst (bitEncode (2 : ℕ))))) hc).comp
    isPolyTime_gcCheck

private theorem polyFields {n es k c d m : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime es) (hk : IsPolyTime k) (hc : IsPolyTime c) (hd : IsPolyTime d)
    (hm : IsPolyTime m) : IsPolyTime fun s => fields (n s) (es s) (k s) (c s) (d s) (m s) := by
  unfold fields
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyTwoColors hn he hc) (polyTwoColors hn hm hd))
      (polyNatLt (polyConst []) hk)) (combine Bool.or (polyFrameLt hk hm) (polyFrameCountEq hk hm)))
    (polyAllF ?_ he hm)) (polyAllF polyRow hm he)
  exact polyAnyF (polyEdgeEq polyFirstFrame polyAfterFrame) polyAfterFrame polyFirstFrame

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have he := (hx.comp ha).comp hf
  have hk := (hx.comp ha).comp ha
  have hm := (hw.comp ha).comp ha
  have edges : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have cert := polyDecodable_prod edges (polyDecodable_prod edges edges)
  have hfields := polyFields hn he hk (hw.comp hf) ((hw.comp ha).comp hf) hm
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) hfields) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ## Short certificates -/

/-- A coloring certificate can be bounded in terms of the number of listed edges alone. -/
private theorem shortColors {n L : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 2))
    (hb : GraphColoring.GraphColoringFeasible (n, E, 2)) (hlen : E.length ≤ L) :
    ∃ C : Edges, ok n 2 E C = true ∧ (bitEncode C).length ≤ 15 * (L + 1) ^ 2 := by
  obtain ⟨C, hc, hl, hsmall⟩ := complete hw hb
  refine ⟨C, hc, (witness_length_le C _ hsmall).trans ?_⟩
  rw [hl]
  nlinarith

/-- A selected sublist has a quadratic encoding bound: even for noncanonical input encodings,
the binary length of every selected endpoint is at most the input length plus one. -/
private theorem shortSelection {x : List Bool} {n K : ℕ} {E M : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : MaximumInducedMatching.WellFormed (n, E, K))
    (hM : M.Sublist E) : (bitEncode M).length ≤ 9 * (x.length + 1) ^ 2 := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
    BinaryNatEncoding.length_encodeNat] at hsize
  have hframes := length_frames x
  have hlen : M.length ≤ x.length := hM.length_le.trans (decoded_middle_list_length_le hx)
  apply (length_encode_list_le M (B := 3 * (x.length + 1) + 1) ?_).trans
  · nlinarith
  · intro p hp
    obtain ⟨hu, hv, -⟩ := hw.2 p (hM.subset hp)
    have h₁ : p.1.size ≤ n.size := Nat.size_le_size hu.le
    have h₂ : p.2.size ≤ n.size := Nat.size_le_size hv.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega

private theorem complete_check {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : MaximumInducedMatchingFeasible (n, E, K)) :
    ∃ w : List Bool, w.length ≤ 71 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hw, hb, hpos⟩ := hw
  obtain ⟨M, hM, hK, -, hind⟩ := hf
  have hlen : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hsub : M ⊆ E := hM.subset
  have hwM : GraphColoring.WellFormed (n, M, 2) := by
    refine ⟨hw.1.sublist hM, fun p hp => ?_⟩
    obtain ⟨hu, hv, hne, hrev⟩ := hw.2 p (hsub hp)
    exact ⟨hu, hv, hne, fun h => hrev (hsub h)⟩
  have hbM : GraphColoring.GraphColoringFeasible (n, M, 2) := by
    refine SimpleGraph.Colorable.mono_left ?_ hb
    rintro u v ⟨hne, hed⟩
    exact ⟨hne, hed.imp (fun h => hsub h) (fun h => hsub h)⟩
  obtain ⟨C, hc, lc⟩ := shortColors (n := n) hw hb hlen
  obtain ⟨D, hd, ld⟩ := shortColors hwM hbM (hM.length_le.trans hlen)
  refine ⟨bitEncode (C, D, M), ?_, ?_⟩
  · have lm := shortSelection hx hw hM
    change (delimit (bitEncode C) ++ (delimit (bitEncode D) ++ bitEncode M)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  · rw [verify_eq hx (bitDecode_bitEncode (C, D, M))]
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, compatible_iff]
    refine ⟨⟨⟨⟨⟨hc, hd⟩, hpos⟩, ?_⟩, fun p hp => ⟨p, hsub hp, rfl⟩⟩, ?_⟩
    · exact lt_or_eq_of_le hK |>.imp_right Eq.symm
    · intro e he p hp q hq hu hv
      exact by_contra fun h => hind e he p hp q hq h (.inl ⟨hu, hv⟩)

/-- **INDUCED MATCHING belongs to NP on bipartite graphs.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumInducedMatchingBipartite_mem_NP :
    maximumInducedMatchingBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 71 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumInducedMatchingInstance) x with
  | none => simp [maximumInducedMatchingBipartiteDec, verify, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [maximumInducedMatchingBipartiteDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    constructor
    · exact fun h => complete_check hx h.1 h.2
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, D, M⟩ := c
        rw [verify_eq hx hw] at hv
        exact sound_check hv

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatchingBipartite
