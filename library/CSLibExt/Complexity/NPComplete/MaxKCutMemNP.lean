/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten
import Mathlib.Tactic.Linarith

/-!
# MAXIMUM k-CUT belongs to NP

For `(n, E, k, K)` the certificate selects exactly `K` edge frames from `E` and supplies two
sparse GRAPH COLORING certificates. The first, for `(n, E, n)`, checks well-formedness: every
graph on `n` vertices is `n`-colorable. The second, for `(n, C, k)` with the selected edges `C`,
checks both that the selected edges are distinct and that a single `k`-coloring cuts them all.
The verifier checks containment, not order: distinct edges can be put back in input order.

Copying the original frames works even for noncanonical encodings and bounds the length of the
selected list by the input length. Neither coloring certificate needs to list isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxKCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring.Verification (gcCheck graphColoringDec_iff eval_witnessBound)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### A cut is a colorable selection of edges -/

private theorem select_cut {n k K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k, K))
    (hf : MaxKCutFeasible (n, E, k, K)) :
    ∃ C : List (ℕ × ℕ), C.Sublist E ∧ C.length = K ∧ GraphColoring.WellFormed (n, C, k) ∧
      GraphColoring.GraphColoringFeasible (n, C, k) := by
  obtain ⟨a, -, ha, L, hL, hK, hcut⟩ := hf
  let C := L.take K
  have hC : C.Sublist E := (List.take_sublist K L).trans hL
  refine ⟨C, hC, (List.length_take.trans (min_eq_left hK)), ⟨hw.1.sublist hC, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hne, hrev⟩ := hw.2 e (hC.subset he)
    exact ⟨hu, hv, hne, fun h => hrev (hC.subset h)⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨a.getD v.val 0, ha v.val v.isLt⟩) ?_⟩
    intro u v huv heq
    change u ≠ v ∧ ((u.val, v.val) ∈ C ∨ (v.val, u.val) ∈ C) at huv
    have he : a.getD u.val 0 = a.getD v.val 0 := congrArg Fin.val heq
    rcases huv.2 with h | h
    · exact hcut _ (List.mem_of_mem_take h) he
    · exact hcut _ (List.mem_of_mem_take h) he.symm

private theorem feasible_of_selection {n k K : ℕ} {E C : List (ℕ × ℕ)} (hsub : C ⊆ E)
    (hlen : C.length = K) (hw : GraphColoring.WellFormed (n, C, k))
    (hf : GraphColoring.GraphColoringFeasible (n, C, k)) : MaxKCutFeasible (n, E, k, K) := by
  obtain ⟨c⟩ := hf
  obtain ⟨L, hperm, hL⟩ := hw.1.subperm hsub
  let a := List.ofFn fun u : Fin n => (c u).val
  have ha (u : ℕ) (hu : u < n) : a.getD u 0 = (c ⟨u, hu⟩).val := by
    simp [a, List.getD_eq_getElem?_getD, hu]
  refine ⟨a, List.length_ofFn, fun u hu => ?_, L, hL, (hperm.length_eq.trans hlen).ge, ?_⟩
  · rw [ha u hu]
    exact (c ⟨u, hu⟩).isLt
  · intro e he
    have hc := hperm.mem_iff.mp he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e hc
    rw [ha _ hu, ha _ hv]
    intro h
    apply c.valid (v := ⟨e.1, hu⟩) (w := ⟨e.2, hv⟩) _ (Fin.ext h)
    exact ⟨fun h' => hne (congrArg Fin.val h'), Or.inl hc⟩

/-! ### Selecting raw frames without re-encoding the input -/

/-- Every frame of `c` occurs verbatim in `e`, when both are lists of frames. -/
private def framesIn (e c : List Bool) : Bool :=
  allF (fun es p => anyF (fun a b => decide (a = b)) p es) e c

private theorem framesIn_iff {e c : List Bool} {es cs : List (List Bool)}
    (he : undelimitBlocks e = some es) (hc : undelimitBlocks c = some cs) :
    framesIn e c = true ↔ cs ⊆ es := by
  simp [framesIn, allF, anyF, he, hc, List.subset_def]

private theorem decode_frames_iff {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} : bitDecode x = some as ↔
      ∃ bs, undelimitBlocks x = some bs ∧ bs.map bitDecode = as.map some := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as ↔ _
  rw [Option.bind_eq_some_iff]
  apply exists_congr
  intro bs
  rw [List.mapM_eq_some_iff_forall₂]
  conv_rhs => rhs; rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff]

private theorem frames_of_sublist {α : Type} [BitstringEncoding α] {e : List Bool}
    {E C : List α} (he : bitDecode e = some E) (hs : C.Sublist E) :
    ∃ c : List Bool, bitDecode c = some C ∧ framesIn e c = true ∧ c.length ≤ e.length := by
  obtain ⟨es, hb, he'⟩ := decode_frames_iff.mp he
  have hm := hs.map some
  rw [← he'] at hm
  obtain ⟨cs, hsub, hmap⟩ := List.sublist_map_iff.mp hm
  have hc := undelimitBlocks_flatten_delimit cs
  refine ⟨(cs.map delimit).flatten, decode_frames_iff.mpr ⟨cs, hc, hmap.symm⟩,
    (framesIn_iff hb hc).mpr hsub.subset, ?_⟩
  rw [blocks_decode_sound hb]
  exact (hsub.map delimit).flatten.length_le

private theorem subset_of_framesIn {α : Type} [BitstringEncoding α] {e c : List Bool}
    {E C : List α} (he : bitDecode e = some E) (hc : bitDecode c = some C)
    (hs : framesIn e c = true) : C ⊆ E := by
  obtain ⟨es, hb, he'⟩ := decode_frames_iff.mp he
  obtain ⟨cs, hd, hc'⟩ := decode_frames_iff.mp hc
  apply (List.map_subset_iff some (Option.some_injective α)).mp
  rw [← he', ← hc']
  exact List.map_subset _ ((framesIn_iff hb hd).mp hs)

/-- Appending a high one makes the binary payload canonical, so the comparison is exact even
for two distinct payloads that decode to the same natural number. -/
private theorem polyFramesIn {e c : List Bool → List Bool} (he : IsPolyTime e)
    (hc : IsPolyTime c) : IsPolyTime fun s => framesIn (e s) (c s) := by
  have eq (p q : List Bool) : decodeNat (p ++ [true]) = decodeNat (q ++ [true]) ↔ p = q := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hh := congrArg encodeNat h
    simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat, List.getLast?_concat, Bool.true_eq_false,
      Option.some.injEq, ↓reduceIte] at hh
    exact List.append_cancel_right hh
  have hp : IsPolyTime fun s => decide (firstFrame s = afterFrame s) := by
    simpa only [eq] using polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
      (polyAppend polyAfterFrame (polyConst [true]))
  have hm : IsPolyTime fun s => anyF (fun a b => decide (a = b)) (afterFrame s) (firstFrame s) :=
    polyAnyF (P := fun a b => decide (a = b)) hp polyAfterFrame polyFirstFrame
  exact polyAllF (P := fun es p => anyF (fun a b => decide (a = b)) p es) hm he hc

/-! ### The bit-string verifier -/

/-- A GRAPH COLORING input assembled from the original vertex, edge and color fields. -/
private def coloringInput (N e d : List Bool) : List Bool := delimit N ++ (delimit e ++ d)

private theorem decode_coloringInput {N e d : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode e = some E) (hk : bitDecode d = some k) :
    bitDecode (coloringInput N e d) = some (n, E, k) := by
  simp only [coloringInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, hk, Option.map_some]

private theorem coloring_sound {y w : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hy : bitDecode y = some (n, E, k)) (h : gcCheck y w = true) :
    GraphColoring.WellFormed (n, E, k) ∧ GraphColoring.GraphColoringFeasible (n, E, k) := by
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp [gcCheck, hy, hw] at h
  | some cs =>
    apply GraphColoring.Verification.sound (cs := cs)
    simpa only [gcCheck, hy, hw] using h

private theorem coloring_complete {y : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hy : bitDecode y = some (n, E, k)) (hw : GraphColoring.WellFormed (n, E, k))
    (hf : GraphColoring.GraphColoringFeasible (n, E, k)) :
    ∃ w : List Bool, w.length ≤ 15 * (y.length + 1) ^ 2 ∧ gcCheck y w = true := by
  have h : GraphColoring.graphColoringDec y = true := by
    simp only [GraphColoring.graphColoringDec, hy, decide_eq_true_eq]
    exact ⟨hw, hf⟩
  simpa only [eval_witnessBound] using (graphColoringDec_iff y).mp h

/-- The certificate has a framed edge list `c`, a framed certificate for the whole graph,
and a certificate for the selected edges. -/
private def verify (q : List Bool × List Bool) : Bool :=
  let N := firstFrame q.1
  let e := firstFrame (afterFrame q.1)
  let d := firstFrame (afterFrame (afterFrame q.1))
  let B := afterFrame (afterFrame (afterFrame q.1))
  let c := firstFrame q.2
  (bitDecode (α := MaxKCutInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) c).isSome && framesIn e c && frameCountEq B c &&
    gcCheck (coloringInput N e N) (firstFrame (afterFrame q.2)) &&
    gcCheck (coloringInput N c d) (afterFrame (afterFrame q.2))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hr := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hc := hw.comp polyFirstFrame
  have ht := hw.comp polyAfterFrame
  have hEdges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable MaxKCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod hEdges (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h₁ := (polyPair (polyPack hn (polyPack he hn)) (ht.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have h₂ := (polyPair (polyPack hn (polyPack hc (hr.comp polyFirstFrame)))
    (ht.comp polyAfterFrame)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hsel := combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx) (hEdges _ hc))
    (polyFramesIn he hc)) (polyFrameCountEq (hr.comp polyAfterFrame) hc)
  refine polyFromRaw (combine Bool.and (combine Bool.and hsel h₁) h₂) ?_
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, coloringInput]

private theorem verify_sound {x w : List Bool} {n k K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k, K)) (hv : verify (x, w) = true) :
    WellFormed (n, E, k, K) ∧ MaxKCutFeasible (n, E, k, K) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, ht⟩ := decode_pair_fields hr
  obtain ⟨hk, hK⟩ := decode_pair_fields ht
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and] at hv
  obtain ⟨⟨⟨⟨hc, hs⟩, hl⟩, h₁⟩, h₂⟩ := hv
  obtain ⟨C, hd⟩ := Option.isSome_iff_exists.mp hc
  have hlen : C.length = K := by
    rw [frameCountEq_decode hd, decide_eq_true_eq] at hl
    exact hl.trans (Option.some.inj hK)
  have hw := (coloring_sound (decode_coloringInput hn he hn) h₁).1
  obtain ⟨hwC, hfC⟩ := coloring_sound (decode_coloringInput hn hd hk) h₂
  exact ⟨hw, feasible_of_selection (subset_of_framesIn he hd hs) hlen hwC hfC⟩

private theorem verify_complete {x : List Bool} {n k K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k, K)) (hw : WellFormed (n, E, k, K))
    (hf : MaxKCutFeasible (n, E, k, K)) :
    ∃ w : List Bool, w.length ≤ 150 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨C, hs, hl, hwC, hfC⟩ := select_cut hw hf
  obtain ⟨N, r, rfl, hn, hr⟩ := decoded_pair_parts hx
  obtain ⟨e, t, rfl, he, ht⟩ := decoded_pair_parts hr
  obtain ⟨d, B, rfl, hk, hK⟩ := decoded_pair_parts ht
  obtain ⟨c, hd, hsub, hlen⟩ := frames_of_sublist he hs
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨a, ha, h₁⟩ := coloring_complete (decode_coloringInput hn he hn) hw hcol
  obtain ⟨b, hb, h₂⟩ := coloring_complete (decode_coloringInput hn hd hk) hwC hfC
  refine ⟨delimit c ++ (delimit a ++ b), ?_, ?_⟩
  · let X := (delimit N ++ (delimit e ++ (delimit d ++ B))).length
    have hy : (coloringInput N e N).length + 1 ≤ 2 * (X + 1) := by
      simp only [X, coloringInput, List.length_append, length_delimit]
      omega
    have hz : (coloringInput N c d).length + 1 ≤ X + 1 := by
      simp only [X, coloringInput, List.length_append, length_delimit]
      omega
    have hc : c.length ≤ X := by
      simp only [X, List.length_append, length_delimit]
      omega
    change (delimit c ++ (delimit a ++ b)).length ≤ 150 * (X + 1) ^ 2
    rw [List.length_append, List.length_append, length_delimit, length_delimit]
    have ha' := ha.trans (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hy 2))
    have hb' := hb.trans (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hz 2))
    nlinarith only [ha', hb', hc, Nat.zero_le X]
  · have hcount : frameCountEq B c = true := by
      rw [frameCountEq_decode hd, decide_eq_true_eq, hl]
      exact (Option.some.inj hK).symm
    simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hd, Option.isSome_some,
      hsub, hcount, h₁, h₂, Bool.true_and]

/-- **MAXIMUM k-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maxKCut_mem_NP :
    maxKCutDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxKCutInstance) x with
  | none => simp [maxKCutDec, verify, hx]
  | some i =>
    obtain ⟨n, E, k, K⟩ := i
    simp only [maxKCutDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact ⟨fun ⟨hw, hf⟩ => verify_complete hx hw hf, fun ⟨_, _, hv⟩ => verify_sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.MaxKCut
