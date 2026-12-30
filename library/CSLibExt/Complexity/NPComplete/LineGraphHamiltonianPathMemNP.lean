/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm

/-!
# Hamiltonian path in line graphs belongs to NP

A certificate reorders the edge frames of the input, so it is no longer than the input itself.
The verifier checks coverage and the number of frames, then compares consecutive edges by
scanning two shifted copies of the certificate. It never enumerates the vertices of the root
graph, whose count is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

open HamiltonianPathUndirected

/-! ### Replacing an order of edge positions by an order of edges -/

-- `line_adj_iff` and `feasible_iff` are public, without pages, for reuse in
-- `BipartiteLineGraphHamiltonianPathHardness`.

-- Two edge positions are adjacent when they are distinct and their edges share an endpoint.
public theorem line_adj_iff (i : HamiltonianPathUndirectedInstance) (a b : Fin i.2.length) :
    (Graph (toLineGraphInstance i)).Adj a b ↔
      a ≠ b ∧ ShareEndpoint (i.2.get a) (i.2.get b) := by
  have mem (u v : Fin i.2.length) : (u.val, v.val) ∈ lineEdges i ↔
      u < v ∧ ShareEndpoint (i.2.get u) (i.2.get v) := by
    simp [lineEdges, u.isLt, v.isLt]
  change a ≠ b ∧ ((a.val, b.val) ∈ lineEdges i ∨ (b.val, a.val) ∈ lineEdges i) ↔ _
  rw [mem, mem]
  have flip (e f : ℕ × ℕ) : ShareEndpoint e f ↔ ShareEndpoint f e := by
    unfold ShareEndpoint
    grind
  rw [flip (i.2.get b), ← or_and_right]
  exact and_congr_right fun h => and_iff_right (lt_or_gt_of_ne h)

-- The line graph has a Hamiltonian path when the edges can be ordered so that consecutive ones
-- share an endpoint.
public theorem feasible_iff (i : HamiltonianPathUndirectedInstance) :
    HamiltonianPathUndirectedFeasible (toLineGraphInstance i) ↔
      ∃ es : List (ℕ × ℕ), es.Perm i.2 ∧ es.IsChain ShareEndpoint := by
  simp only [HamiltonianPathUndirectedFeasible, toLineGraphInstance]
  constructor
  · rintro ⟨p, hd, -, hall, ha⟩
    have hp : p.Perm (List.finRange i.2.length) :=
      (List.perm_ext_iff_of_nodup hd (List.nodup_finRange _)).mpr fun v =>
        iff_of_true (hall v) (List.mem_finRange v)
    refine ⟨p.map i.2.get, by simpa only [List.map_get_finRange] using hp.map i.2.get, ?_⟩
    rw [List.isChain_map, List.isChain_iff_getElem]
    exact fun j hj => ((line_adj_iff i _ _).mp (ha j hj)).2
  · rintro ⟨es, hp, hc⟩
    have hm : es.Perm ((List.finRange i.2.length).map i.2.get) := by
      rwa [List.map_get_finRange]
    obtain ⟨p, rfl, hp'⟩ := (congrFun (congrFun (List.eq_map_comp_perm i.2.get) es)
      (List.finRange i.2.length)).mpr hm
    have hd := hp'.nodup_iff.mpr (List.nodup_finRange _)
    refine ⟨p, hd, by simpa using hp'.length_eq, fun v => hp'.mem_iff.mpr (List.mem_finRange v), ?_⟩
    rw [List.isChain_map, List.isChain_iff_getElem] at hc
    intro j hj
    exact (line_adj_iff i _ _).mpr ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self j)
      (hd.getElem_inj_iff.mp h), hc j hj⟩

/-! ### The verifier -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring.Verification

private abbrev Bits := List Bool

-- Give each vertex its own colour. The edge list itself is then a colour certificate.
private def checkGraph (x : Bits) : Bool :=
  let n := firstFrame x
  let es := afterFrame x
  !n.isEmpty && gcCheck (delimit n ++ (delimit es ++ n)) es

private theorem checkGraph_iff {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) : checkGraph x = true ↔ WellFormed (n, es) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have h : bitDecode (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  have pos : (! (firstFrame x).isEmpty) = true ↔ 0 < n := by
    rw [← show decodeNat (firstFrame x) = n from Option.some.inj hn]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  simp only [checkGraph, gcCheck, h, he, Bool.and_eq_true, pos, WellFormed]
  refine and_congr_right fun _ => ⟨fun hv => (sound hv).1, ?_⟩
  rintro ⟨hd, hw⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, true_and, allPairs_iff, List.pairwise_map]
  refine ⟨⟨eq_or_ne n 0, ?_⟩, hd.imp_of_mem ?_⟩
  · intro r hr'
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨hu, hv, hne, -⟩ := hw e hm
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · intro a b ha hb hab
    refine (pairOk_iff ..).mpr ⟨fun heq => hab (Prod.ext heq.1 heq.2), fun rev => ?_,
      id, id, id, id⟩
    apply (hw b hb).2.2.2
    rwa [show (b.2, b.1) = a from Prod.ext rev.1.symm rev.2.symm]

-- Read endpoints by value. A witness need only supply frames: coverage and length force
-- their values to be exactly the input edges, even if the payloads are noncanonical.
private def edge (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem edgeFrames {x : Bits} {es : List (ℕ × ℕ)} (h : bitDecode x = some es) :
    ∃ ps, undelimitBlocks x = some ps ∧ ps.map edge = es := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some es at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, hp, ?_⟩
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
  apply (List.mapM_eq_some_iff_forall₂.mp hm).imp
  intro p a ha
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private def sameEdge (p q : Bits) : Bool :=
  decide ((edge p).1 = (edge q).1) && decide ((edge p).2 = (edge q).2)

-- Pad the shifted scans with a loop at each end. No input edge is a loop.
private abbrev Padded (e f : ℕ × ℕ) : Prop :=
  e.1 = e.2 ∨ f.1 = f.2 ∨ ShareEndpoint e f

private def consecutive (_ p q : Bits) : Bool := decide (Padded (edge p) (edge q))

private def checkOrder (xs w : Bits) : Bool :=
  all2 (fun _ _ _ => true) [] xs w &&
    allF (fun t p => anyF sameEdge p t) w xs &&
    all2 consecutive [] (delimit [] ++ w) (w ++ delimit [])

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) z.1).isSome &&
    checkGraph z.1 && checkOrder (afterFrame z.1) z.2

private theorem consecutive_iff {w : Bits} {qs : List Bits} (hq : undelimitBlocks w = some qs) :
    all2 consecutive [] (delimit [] ++ w) (w ++ delimit []) = true ↔
      (qs.map edge).IsChain Padded := by
  rw [blocks_decode_sound hq]
  have right : (qs.map delimit).flatten ++ delimit [] = ((qs ++ [[]]).map delimit).flatten := by
    simp
  have left : delimit [] ++ (qs.map delimit).flatten = (([] :: qs).map delimit).flatten := rfl
  rw [left, right, all2_frames, Bool.and_eq_true,
    decide_eq_true_iff, List.all_eq_true]
  have shift : (([] :: qs) ++ [[]]).IsChain (fun p q => Padded (edge p) (edge q)) ↔
      (qs.map edge).IsChain Padded := by
    rw [← List.isChain_map, List.map_append, List.map_cons, List.map_singleton,
      List.cons_append, List.isChain_cons, List.isChain_append]
    simp [Padded, edge]
  rw [← shift, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [consecutive, decide_eq_true_eq, Prod.forall]

private theorem checkOrder_iff {i : HamiltonianPathUndirectedInstance} (hw : WellFormed i)
    {xs w : Bits} (hx : bitDecode xs = some i.2) :
    checkOrder xs w = true ↔ ∃ qs, undelimitBlocks w = some qs ∧
      (qs.map edge).Perm i.2 ∧ (qs.map edge).IsChain ShareEndpoint := by
  obtain ⟨ps, hp, he⟩ := edgeFrames hx
  cases hq : undelimitBlocks w with
  | none => simp [checkOrder, all2, hp, hq]
  | some qs =>
    have len : all2 (fun _ _ _ => true) [] xs w = true ↔ i.2.length = (qs.map edge).length := by
      rw [← he]
      simp [all2, hp, hq]
    have cover : allF (fun t p => anyF sameEdge p t) w xs = true ↔ i.2 ⊆ qs.map edge := by
      rw [← he]
      simp only [allF, anyF, hp, hq, List.all_eq_true, List.any_eq_true, sameEdge,
        Bool.and_eq_true, decide_eq_true_eq, ← Prod.ext_iff]
      constructor
      · intro h a ha
        obtain ⟨p, hm, rfl⟩ := List.mem_map.mp ha
        obtain ⟨q, hq', heq⟩ := h p hm
        exact List.mem_map.mpr ⟨q, hq', heq.symm⟩
      · intro h p hm
        obtain ⟨q, hq', heq⟩ := List.mem_map.mp (h (List.mem_map_of_mem hm))
        exact ⟨q, hq', heq.symm⟩
    simp only [checkOrder, Bool.and_eq_true, len, cover, consecutive_iff hq, Option.some.injEq]
    constructor
    · rintro ⟨⟨hl, hs⟩, hc⟩
      have hperm := (hw.2.1.subperm hs).perm_of_length_le hl.ge
      have ne (e) (h : e ∈ qs.map edge) := (hw.2.2 e (hperm.mem_iff.mpr h)).2.2.1
      exact ⟨qs, rfl, hperm.symm, hc.imp_of_mem_imp fun a b ha hb h =>
        (h.resolve_left (ne a ha)).resolve_left (ne b hb)⟩
    · rintro ⟨_, rfl, hperm, hc⟩
      exact ⟨⟨hperm.symm.length_eq, hperm.symm.subset⟩, hc.imp fun _ _ h => .inr (.inr h)⟩

/-! ### Polynomial running time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open StreamScan

private theorem polyCheckOrder {xs w : Bits → Bits} (hx : IsPolyTime xs) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkOrder (xs s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have eq : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have len := polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty)
    (polyConst []) hx hw
  have cover := polyAllF (P := fun t p => anyF sameEdge p t) (polyAnyF eq A F) hw hx
  have link : IsPolyTime fun s => consecutive (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have a := (A.comp F).comp F
    have b := (A.comp F).comp A
    have c := (A.comp A).comp F
    have d := (A.comp A).comp A
    simp only [consecutive, Padded, ShareEndpoint, Bool.decide_or]
    exact combine Bool.or (polyNatEq a b) (combine Bool.or (polyNatEq c d)
      (combine Bool.or (polyNatEq a c) (combine Bool.or (polyNatEq a d)
        (combine Bool.or (polyNatEq b c) (polyNatEq b d)))))
  exact combine Bool.and (combine Bool.and len cover) (polyAll2 link (polyConst [])
    (polyPack (polyConst []) hw) (polyAppend hw (polyConst (delimit []))))

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have n := x.comp polyFirstFrame
  have es := x.comp polyAfterFrame
  have dec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have graph := (polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck
  have valid := combine Bool.and (polyNotB (n.comp polyIsEmpty)) graph
  refine polyFromRaw (combine Bool.and (combine Bool.and (dec _ x) valid)
    (polyCheckOrder es w)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkGraph]

/-- **HAMILTONIAN PATH IN LINE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem lineGraphHamiltonianPath_mem_NP :
    lineGraphHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [lineGraphHamiltonianPathDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    have hs := (decode_pair_fields hx).2
    simp only [lineGraphHamiltonianPathDec, hx, decide_eq_true_eq, feasible_iff, Polynomial.eval_X,
      verify, Option.isSome_some, Bool.true_and, Bool.and_eq_true, checkGraph_iff hx]
    constructor
    · rintro ⟨hw, order, hp, hc⟩
      obtain ⟨ps, hps, he⟩ := edgeFrames hs
      have h : order.Perm (ps.map edge) := he.symm ▸ hp
      obtain ⟨qs, rfl, hq⟩ := (congrFun (congrFun (List.eq_map_comp_perm edge) order) ps).mpr h
      refine ⟨(qs.map delimit).flatten, ?_, hw, (checkOrder_iff hw hs).mpr
        ⟨qs, undelimitBlocks_flatten_delimit _, hp, hc⟩⟩
      rw [(hq.map delimit).flatten.length_eq, ← blocks_decode_sound hps]
      exact length_afterFrame_le x
    · rintro ⟨w, -, hw, ho⟩
      obtain ⟨qs, -, hp, hc⟩ := (checkOrder_iff hw hs).mp ho
      exact ⟨hw, qs.map edge, hp, hc⟩

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
