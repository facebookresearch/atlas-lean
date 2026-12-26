/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Flatten

/-!
# COVERING BY COMPLETE BIPARTITE SUBGRAPHS belongs to NP

The certificate lists the two sides of each biclique. Intersecting every side with the
endpoints of the listed edges preserves the cover. Each side then costs at most the two
endpoint lists together, even when the binary vertex count is much larger than the edge list.
The verifier checks all cross pairs and searches for a biclique covering each listed edge,
allowing either orientation. It checks the graph by using vertex labels as their own colours.

The reduction from SAT is proved in
`CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)

private abbrev Sides := List ℕ × List ℕ
private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

private def check (E : Edges) (C : List Sides) : Bool :=
  (C.all fun p => p.1.all fun a => p.2.all fun b =>
    E.contains (a, b) || E.contains (b, a)) &&
  (E.all fun e => C.any fun p =>
    (p.1.contains e.1 && p.2.contains e.2) || (p.1.contains e.2 && p.2.contains e.1))

private theorem check_iff {E : Edges} {C : List Sides} : check E C = true ↔
    (∀ p ∈ C, ∀ a ∈ p.1, ∀ b ∈ p.2, (a, b) ∈ E ∨ (b, a) ∈ E) ∧
    ∀ e ∈ E, ∃ p ∈ C, (e.1 ∈ p.1 ∧ e.2 ∈ p.2) ∨ (e.2 ∈ p.1 ∧ e.1 ∈ p.2) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    List.contains_iff_mem]

-- A list describes just the vertices in range that occur in it. No additional range
-- check is needed for certificate entries, even opposite an empty side.
private theorem sound {n K : ℕ} {E : Edges} {C : List Sides} (hw : WellFormed (n, E, K))
    (hk : C.length ≤ K) (hc : check E C = true) :
    CoveringByCompleteBipartiteSubgraphsFeasible (n, E, K) := by
  obtain ⟨cross, cover⟩ := check_iff.mp hc
  refine ⟨C.length, hk, fun j => {u | u.val ∈ (C.get j).1},
    fun j => {v | v.val ∈ (C.get j).2}, ?_, ?_⟩
  · intro j u hu v hv
    have h := cross _ (C.get_mem j) u.val hu v.val hv
    refine ⟨?_, h⟩
    rintro rfl
    exact (hw.1.2 _ (h.elim id id)).2.2.1 rfl
  · intro u v h
    rcases h.2 with he | he
    · obtain ⟨p, hp, hcov⟩ := cover _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j, hcov⟩
    · obtain ⟨p, hp, hcov⟩ := cover _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j, hcov.symm⟩

private def endpoints (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private theorem complete {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : CoveringByCompleteBipartiteSubgraphsFeasible (n, E, K)) :
    ∃ C : List Sides, C.length ≤ K ∧ check E C = true ∧
      ∀ p ∈ C, p.1.Sublist (endpoints E) ∧ p.2.Sublist (endpoints E) := by
  classical
  obtain ⟨k, hk, A, B, cross, cover⟩ := hf
  let side (S : Set (Fin n)) := (endpoints E).filter fun a => decide (a ∈ Fin.val '' S)
  let pair (j : Fin k) := (side (A j), side (B j))
  have mem (S : Set (Fin n)) (a : ℕ) : a ∈ side S ↔ a ∈ endpoints E ∧ a ∈ Fin.val '' S := by
    simp only [side, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.ofFn pair, by simpa using hk, check_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro p hp a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    obtain ⟨u, hu, rfl⟩ := ((mem (A j) a).mp ha).2
    obtain ⟨v, hv, rfl⟩ := ((mem (B j) b).mp hb).2
    exact (cross j hu hv).2
  · intro e he
    obtain ⟨ha, hb, hne, -⟩ := hw.1.2 e he
    let u : Fin n := ⟨e.1, ha⟩
    let v : Fin n := ⟨e.2, hb⟩
    have hu : e.1 ∈ endpoints E := List.mem_append.mpr (.inl (List.mem_map_of_mem he))
    have hv : e.2 ∈ endpoints E := List.mem_append.mpr (.inr (List.mem_map_of_mem he))
    obtain ⟨j, hj⟩ := cover u v ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    refine ⟨pair j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
    exact hj.imp (fun h => ⟨(mem _ _).mpr ⟨hu, u, h.1, rfl⟩, (mem _ _).mpr ⟨hv, v, h.2, rfl⟩⟩)
      (fun h => ⟨(mem _ _).mpr ⟨hv, v, h.1, rfl⟩, (mem _ _).mpr ⟨hu, u, h.2, rfl⟩⟩)
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨List.filter_sublist, List.filter_sublist⟩

private theorem short {x : Bits} {n K : ℕ} {E : Edges} {C : List Sides}
    (hx : bitDecode x = some (n, E, K)) (hlen : C.length ≤ E.length)
    (hs : ∀ p ∈ C, p.1.Sublist (endpoints E) ∧ p.2.Sublist (endpoints E)) :
    (bitEncode C).length ≤ x.length * (24 * x.length + 3) := by
  have hc := hlen.trans (decoded_middle_list_length_le hx)
  have side {l : List ℕ} (h : l.Sublist (endpoints E)) : (bitEncode l).length ≤ 4 * x.length := by
    have hsub : (bitEncode l).Sublist (bitEncode (endpoints E)) :=
      ((h.map encodeNat).map delimit).flatten
    refine hsub.length_le.trans ?_
    obtain ⟨N, r, rfl, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨L, t, rfl, hL, -⟩ := decoded_pair_parts hr
    have hp := ListNatPair.projection_length_le hL
    change ((((E.map Prod.fst ++ E.map Prod.snd).map encodeNat).map delimit).flatten).length ≤ _
    simp only [List.map_append, List.flatten_append, List.length_append, length_delimit]
    exact hp.trans (by omega)
  change (((C.map bitEncode).map delimit).flatten).length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (24 * x.length + 3) ?_).trans ?_
  · intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ := hm
    have ha := side (hs p hp).1
    have hb := side (hs p hp).2
    change (delimit (delimit (bitEncode p.1) ++ bitEncode p.2)).length ≤ _
    rw [length_delimit, List.length_append, length_delimit]
    omega
  · simp only [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc

/-! ### Checking the certificate on raw frames -/

-- Compare decoded values: an endpoint need not have its canonical spelling.
private def sameEdge (p e : Bits) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  let u := decodeNat (firstFrame e)
  let v := decodeNat (afterFrame e)
  (decide (u = a) && decide (v = b)) || (decide (u = b) && decide (v = a))

private def row (c a : Bits) : Bool :=
  allF (fun t b => anyF sameEdge (delimit (afterFrame t) ++ b) (firstFrame t))
    (delimit (firstFrame c) ++ a) (afterFrame c)

private def biclique (L p : Bits) : Bool :=
  allF row (delimit L ++ afterFrame p) (firstFrame p)

private def spans (e p : Bits) : Bool :=
  (natMemRaw (firstFrame p) (firstFrame e) && natMemRaw (afterFrame p) (afterFrame e)) ||
    (natMemRaw (firstFrame p) (afterFrame e) && natMemRaw (afterFrame p) (firstFrame e))

private def rawCheck (L w : Bits) : Bool :=
  allF biclique L w && allF (fun c e => anyF spans e c) w L

private theorem rawCheck_eq {L w : Bits} {E : Edges} {C : List Sides}
    (hL : bitDecode L = some E) (hw : bitDecode w = some C) : rawCheck L w = check E C := by
  unfold rawCheck check
  congr 1
  · refine allF_decode hw fun p d hp => ?_
    obtain ⟨hA, hB⟩ := decode_pair_fields hp
    unfold biclique
    refine allF_decode hA fun a u ha => ?_
    rw [row, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hB fun b v hb => ?_
    rw [firstFrame_delimit, afterFrame_delimit, anyF_decode hL
      (Q := fun e => decide (e = (u, v)) || decide (e = (v, u)))]
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        and_or_left, exists_or, exists_eq_right]
    · intro r e hr
      obtain ⟨hx, hy⟩ := decode_pair_fields hr
      simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
        Option.some.inj hb, Option.some.inj hx, Option.some.inj hy, Prod.ext_iff, Bool.decide_and]
  · refine allF_decode hL fun e q he => anyF_decode hw fun p d hp => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields he
    obtain ⟨hA, hB⟩ := decode_pair_fields hp
    simp only [spans, natMemRaw_eq hA, natMemRaw_eq hB, Option.some.inj hu, Option.some.inj hv]

private theorem polyRawCheck {L w : Bits → Bits} (hL : IsPolyTime L) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawCheck (L s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := f.comp f
  have b := f.comp g
  have u := g.comp f
  have v := g.comp g
  have he : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq u a) (polyNatEq v b))
      (combine Bool.and (polyNatEq u b) (polyNatEq v a))
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun t y => anyF sameEdge (delimit (afterFrame t) ++ y) (firstFrame t))
      (polyAnyF he (polyPack b g) a) (polyPack a g) b
  have hb : IsPolyTime fun s => biclique (firstFrame s) (afterFrame s) :=
    polyAllF hr (polyPack f v) u
  have hs : IsPolyTime fun s => spans (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatMemRaw u a) (polyNatMemRaw v b))
      (combine Bool.and (polyNatMemRaw u b) (polyNatMemRaw v a))
  exact combine Bool.and (polyAllF hb hL hw)
    (polyAllF (P := fun c e => anyF spans e c) (polyAnyF hs g f) hw hL)

/-! ### Validating the instance and binding the number of bicliques -/

private def valid (N L t : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit L ++ N)) L &&
    decide (0 < decodeNat t) && (frameLt t L || frameCountEq t L)

open GraphColoring.Verification in
private theorem valid_iff {N L t : Bits} {n K : ℕ} {E : Edges} (hn : bitDecode N = some n)
    (hL : bitDecode L = some E) (ht : bitDecode t = some K) :
    valid N L t = true ↔ WellFormed (n, E, K) := by
  have hx : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit L ++ N)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, hL, Option.map_some]
  simp only [valid, gcCheck, hx, hL, Bool.and_eq_true, Bool.or_eq_true, frameLt_decode hL,
    frameCountEq_decode hL, show decodeNat t = K from Option.some.inj ht, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hpos⟩, hbound⟩
    exact ⟨(GraphColoring.Verification.sound h).1, hpos, hbound.elim le_of_lt ge_of_eq⟩
  · rintro ⟨⟨hnd, hedges⟩, hpos, hbound⟩
    refine ⟨⟨?_, hpos⟩, (lt_or_eq_of_le hbound).imp_right Eq.symm⟩
    have hr := recs_map E id
    rw [List.map_id] at hr
    simp only [ok, hr, id_eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
      List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, em _⟩, fun e he => ?_⟩, hnd.imp_of_mem fun {e d} he hd hne => ?_⟩
    · obtain ⟨hu, hv, huv, -⟩ := hedges e he
      exact ⟨hu, hv, hu, hv, huv, huv⟩
    · apply (pairOk_iff _ _).mpr
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
      exact (hedges d hd).2.2.2 ((show e = (d.2, d.1) from Prod.ext h.1 h.2) ▸ he)

private def verify (q : Bits × Bits) : Bool :=
  let L := firstFrame (afterFrame q.1)
  let t := afterFrame (afterFrame q.1)
  (bitDecode (α := CoveringByCompleteBipartiteSubgraphsInstance) q.1).isSome &&
    (bitDecode (α := List Sides) q.2).isSome && valid (firstFrame q.1) L t &&
    !frameLt t q.2 && rawCheck L q.2

private theorem verify_iff {x w : Bits} {n K : ℕ} {E : Edges} {C : List Sides}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some C) :
    verify (x, w) = true ↔ WellFormed (n, E, K) ∧ C.length ≤ K ∧ check E C = true := by
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hL, ht⟩ := decode_pair_fields hr
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    valid_iff hN hL ht, frameLt_decode hw, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, show decodeNat (afterFrame (afterFrame x)) = K from Option.some.inj ht,
    rawCheck_eq hL hw, and_assoc]

open StreamScan in
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have n := x.comp polyFirstFrame
  have l := (x.comp polyAfterFrame).comp polyFirstFrame
  have t := (x.comp polyAfterFrame).comp polyAfterFrame
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ds := polyDecodable_list polyDecodable_nat
  have dx := polyDecodable_prod polyDecodable_nat (polyDecodable_prod de polyDecodable_nat)
  have dw := polyDecodable_list (polyDecodable_prod ds ds)
  have graph := (polyPair (polyPack n (polyPack l n)) l).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have bounds := combine Bool.and (combine Bool.and graph (polyNatLt (polyConst []) t))
    (combine Bool.or (polyFrameLt t l) (polyFrameCountEq t l))
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (dx _ x) (dw _ w)) bounds) (polyNotB (polyFrameLt t w))) (polyRawCheck l w)
  refine polyFromRaw h fun ⟨s, c⟩ => ?_
  simp only [show bitEncode (s, c) = delimit (bitEncode s) ++ bitEncode c from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, valid]
  rfl

/-- **COVERING BY COMPLETE BIPARTITE SUBGRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem coveringByCompleteBipartiteSubgraphs_mem_NP :
    coveringByCompleteBipartiteSubgraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 24 * Polynomial.X + Polynomial.C 3), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CoveringByCompleteBipartiteSubgraphsInstance) x with
  | none => simp [coveringByCompleteBipartiteSubgraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [coveringByCompleteBipartiteSubgraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hk, hc, hs⟩ := complete hw hf
      refine ⟨bitEncode C, ?_, (verify_iff hx (bitDecode_bitEncode C)).mpr ⟨hw, hk, hc⟩⟩
      simpa using short hx (hk.trans hw.2.2) hs
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Sides) w with
      | none => simp [verify, hw] at hv
      | some C =>
        obtain ⟨hi, hk, hc⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, sound hi hk hc⟩

end MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs
