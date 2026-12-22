/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedPathBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INDUCED PATH for bipartite graphs belongs to NP

The certificate pairs the sparse GRAPH COLORING certificate for two colors with a list of
(position, vertex) records. The verifier requires a record at position `K - 1` and a predecessor
for every positive position. It compares every two records at different positions: their vertices
must differ, and must be adjacent exactly when the positions are consecutive. Thus even if a
position has several records, choosing any one at each position gives an induced path.

The vertex count is binary. The verifier never enumerates all vertices: apart from the first
vertex, every vertex on a path occurs in the edge list. This bounds the number of records needed
even in the presence of many isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open InducedPath (InducedPathInstance InducedPathFeasible)
open GraphColoring.Verification (ok gcCheck)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := Pairs × Pairs

private def pathPair (E : Pairs) (r s : ℕ × ℕ) : Bool :=
  decide (r.1 = s.1) || (!decide (r.2 = s.2) &&
    ((E.any fun e => decide (e = (r.2, s.2)) || decide (e = (s.2, r.2))) ==
      (decide (r.1 + 1 = s.1) || decide (s.1 + 1 = r.1))))

private def check (i : InducedPathInstance) (c : Certificate) : Bool :=
  ok i.1 2 i.2.1 c.1 && (c.2.any fun r => decide (r.1 + 1 = i.2.2)) &&
    c.2.all fun r => decide (r.2 < i.1) &&
      (decide (r.1 = 0) || c.2.any fun s => decide (s.1 + 1 = r.1)) &&
      c.2.all (pathPair i.2.1 r)

private theorem pathPair_iff {n m : ℕ} {E : Pairs} {a b : Fin m} {u v : Fin n} :
    pathPair E (a.val, u.val) (b.val, v.val) = true ↔
      a = b ∨ u ≠ v ∧ ((edgeGraph n E).Adj u v ↔ (SimpleGraph.pathGraph m).Adj a b) := by
  have he : (E.any fun e => decide (e = (u.val, v.val)) || decide (e = (v.val, u.val))) = true ↔
      (u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E := by
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    grind
  simp only [pathPair, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq, edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.pathGraph_adj, ne_eq, Fin.ext_iff]
  rw [Bool.eq_iff_iff, he, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  tauto

private theorem check_sound {n K : ℕ} {E C R : Pairs} (h : check (n, E, K) (C, R) = true) :
    WellFormed (n, E, K) ∧ InducedPathFeasible (n, E, K) := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨hc, r, hr, hk⟩, hall⟩ := h
  obtain ⟨hw, hb⟩ := GraphColoring.Verification.sound hc
  have cover (j : ℕ) (hj : j ≤ r.1) : ∃ v, (j, v) ∈ R := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨r.2, hr⟩
    | of_succ k _ ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨⟨-, hp⟩, -⟩ := hall _ hv
      rcases hp with h0 | ⟨⟨l, w⟩, hw', hl⟩
      · exact absurd h0 (Nat.succ_ne_zero _)
      · obtain rfl : l = k := Nat.succ.inj hl
        exact ⟨w, hw'⟩
  have chooseVertex (j : Fin K) : ∃ v : Fin n, (j.val, v.val) ∈ R := by
    obtain ⟨v, hv⟩ := cover j.val (by omega)
    exact ⟨⟨v, (hall _ hv).1.1⟩, hv⟩
  choose f hf using chooseVertex
  have hp (a b : Fin K) (hab : a ≠ b) : f a ≠ f b ∧
      ((edgeGraph n E).Adj (f a) (f b) ↔ (SimpleGraph.pathGraph K).Adj a b) :=
    (pathPair_iff.mp ((hall _ (hf a)).2 _ (hf b))).resolve_left hab
  have hi : Function.Injective f := fun a b he => by
    by_contra hab
    exact (hp a b hab).1 he
  have hkn : K ≤ n := by simpa using Fintype.card_le_of_injective f hi
  refine ⟨⟨⟨hw, show 0 < K by omega, hkn⟩, hb⟩, K, le_rfl,
    ⟨{ toFun := f, inj' := hi, map_rel_iff' := ?_ }⟩⟩
  intro a b
  by_cases hab : a = b
  · subst b; simp
  exact (hp a b hab).2

-- Each position except the last has an edge to its successor, so its image is an endpoint.
private theorem path_order_le {n m : ℕ} {E : Pairs}
    (f : SimpleGraph.Embedding (SimpleGraph.pathGraph m) (edgeGraph n E)) :
    m ≤ 2 * E.length + 1 := by
  let g (a : Fin (m - 1)) : Fin m := ⟨a.val, by omega⟩
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let p (a : Fin (m - 1)) := (f (g a)).val
  have hi : Function.Injective p := fun a b h =>
    Fin.ext (congrArg (@Fin.val m) (f.injective (Fin.ext h)))
  have hs : Finset.univ.image p ⊆ ends.toFinset := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    let b : Fin m := ⟨a.val + 1, by omega⟩
    have ha := f.map_rel_iff.mpr (show (SimpleGraph.pathGraph m).Adj (g a) b from
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    rw [List.mem_toFinset, List.mem_append]
    rcases ha.2 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
  have h := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  simp only [ends, List.length_append, List.length_map] at h
  omega

private theorem check_complete {x : List Bool} {n K : ℕ} {E : Pairs}
    (hx : bitDecode x = some ((n, E, K) : InducedPathInstance)) (hw : WellFormed (n, E, K))
    (hf : InducedPathFeasible (n, E, K)) :
    ∃ c : Certificate, check (n, E, K) c = true ∧
      (bitEncode c).length ≤ 60 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨he, hk, -⟩, hb⟩ := hw
  obtain ⟨m, hkm, ⟨f⟩⟩ := hf
  change 0 < K at hk
  change K ≤ m at hkm
  obtain ⟨C, hc, hlen, hcol⟩ :=
    GraphColoring.Verification.complete (n := n) (es := E) (K := 2) he hb
  let recOf (a : Fin m) := (a.val, (f a).val)
  let R := List.ofFn recOf
  have mem (a : Fin m) : recOf a ∈ R := List.mem_ofFn.mpr ⟨a, rfl⟩
  refine ⟨(C, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨hc, _, mem ⟨K - 1, by omega⟩, Nat.sub_add_cancel hk⟩, ?_⟩
    intro r hr
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨⟨(f a).isLt, ?_⟩, ?_⟩
    · by_cases h0 : a.val = 0
      · exact Or.inl h0
      exact Or.inr ⟨_, mem ⟨a.val - 1, by omega⟩, Nat.sub_add_cancel (by omega : 1 ≤ a.val)⟩
    · intro s hs
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hs
      apply pathPair_iff.mpr
      by_cases hab : a = b
      · exact Or.inl hab
      exact Or.inr ⟨fun h => hab (f.injective h), f.map_rel_iff⟩
  · have hE : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hm := path_order_le (E := E) (n := n) f
    have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
    have hn : n.size ≤ x.length + 1 := by
      have h : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
      rw [← h]
      have := length_frames x
      exact (size_decodeNat_le _).trans (by omega)
    have hC := GraphColoring.Verification.witness_length_le C _ hcol
    rw [hlen] at hC
    have hR := length_encode_list_le (3 * (x.length + 1) + 1) R fun r hr => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ := (Nat.size_le_size (a.isLt.le.trans hmn)).trans hn
      have h₂ := (Nat.size_le_size (f a).isLt.le).trans hn
      simp only [recOf]
      omega
    rw [List.length_ofFn] at hR
    change (delimit (bitEncode C) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have hm' : m ≤ 2 * x.length + 1 := by omega
    nlinarith [Nat.mul_le_mul hm' (le_refl (2 * (3 * (x.length + 1) + 1) + 1)),
      Nat.mul_le_mul hE (show 6 * (2 * E.length) + 3 ≤ 6 * (2 * x.length) + 3 by omega)]

/-! ### The verifier on framed bit strings -/

-- In both uses the context is the index immediately after the sought position.
private def predecessor (d r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) + 1 = decodeNat d)

private def joins (uv e : List Bool) : Bool :=
  let u := decodeNat (firstFrame uv)
  let v := decodeNat (afterFrame uv)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

-- The context packs the edge list and the first record.
private def pathPairRaw (c s : List Bool) : Bool :=
  let r := afterFrame c
  let i := decodeNat (firstFrame r)
  let j := decodeNat (firstFrame s)
  decide (i = j) || (!decide (decodeNat (afterFrame r) = decodeNat (afterFrame s)) &&
    (anyF joins (delimit (afterFrame r) ++ afterFrame s) (firstFrame c) ==
      (decide (i + 1 = j) || decide (j + 1 = i))))

-- The context packs the instance and the path records.
private def row (c r : List Bool) : Bool :=
  let x := firstFrame c
  let R := afterFrame c
  decide (decodeNat (afterFrame r) < decodeNat (firstFrame x)) &&
    (decide (decodeNat (firstFrame r) = 0) || anyF predecessor (firstFrame r) R) &&
    allF pathPairRaw (delimit (firstFrame (afterFrame x)) ++ r) R

private def checkRaw (x w : List Bool) : Bool :=
  let y := delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (2 : ℕ))
  gcCheck y (firstFrame w) && anyF predecessor (afterFrame (afterFrame x)) (afterFrame w) &&
    allF row (delimit x ++ afterFrame w) (afterFrame w)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := InducedPathInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem predecessor_eq {d R : List Bool} {k : ℕ} {rs : Pairs}
    (hd : bitDecode (α := ℕ) d = some k) (hr : bitDecode R = some rs) :
    anyF predecessor d R = rs.any fun r => decide (r.1 + 1 = k) := by
  refine anyF_decode hr fun b r hb => ?_
  simp only [predecessor, Option.some.inj (decode_pair_fields hb).1, Option.some.inj hd]

private theorem pathPairRaw_eq {E r s : List Bool} {es : Pairs} {a b : ℕ × ℕ}
    (he : bitDecode E = some es) (hr : bitDecode r = some a) (hs : bitDecode s = some b) :
    pathPairRaw (delimit E ++ r) s = pathPair es a b := by
  obtain ⟨hi, hu⟩ := decode_pair_fields hr
  obtain ⟨hj, hv⟩ := decode_pair_fields hs
  have h : anyF joins (delimit (afterFrame r) ++ afterFrame s) E =
      es.any fun e => decide (e = (a.2, b.2)) || decide (e = (b.2, a.2)) := by
    refine anyF_decode he fun p e hp => ?_
    obtain ⟨hm, hn⟩ := decode_pair_fields hp
    simp only [joins, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Option.some.inj hm, Option.some.inj hn, Prod.ext_iff, Bool.decide_and]
  simp only [pathPairRaw, pathPair, firstFrame_delimit, afterFrame_delimit, h, Option.some.inj hi,
    Option.some.inj hj, Option.some.inj hu, Option.some.inj hv]

private theorem verify_eq {x w : List Bool} {i : InducedPathInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, rs⟩ := c
  obtain ⟨hn, htail⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields htail
  obtain ⟨hc, hr⟩ := decode_pair_fields hw
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ bitEncode (2 : ℕ))) =
        some (n, es, 2) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]
  simp only [verify, checkRaw, check, hx, hw, Option.isSome_some, Bool.true_and, gcCheck, hg, hc,
    predecessor_eq hk hr]
  congr 1
  refine allF_decode hr fun r a ha => ?_
  obtain ⟨hi, hu⟩ := decode_pair_fields ha
  simp only [row, firstFrame_delimit, afterFrame_delimit, Option.some.inj hn, Option.some.inj hi,
    Option.some.inj hu, predecessor_eq hi hr]
  congr 1
  exact allF_decode hr fun _ _ hb => pathPairRaw_eq he ha hb

/-! ### Polynomial time -/

private theorem polySuccessor {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) :=
  polyNatAdd ha (polyConst [true]) hb

private theorem polyCheckRaw {X W : List Bool → List Bool} (hx : IsPolyTime X)
    (hw : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hp : IsPolyTime fun s => predecessor (firstFrame s) (afterFrame s) :=
    polySuccessor (A.comp F) F
  have hj : IsPolyTime fun s => joins (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have hpair : IsPolyTime fun s => pathPairRaw (firstFrame s) (afterFrame s) := by
    have i := (F.comp A).comp F
    have j := A.comp F
    have u := (F.comp A).comp A
    have v := A.comp A
    exact combine Bool.or (polyNatEq i j) (combine Bool.and (polyNotB (polyNatEq u v))
      (combine (· == ·) (polyAnyF hj (polyPack u v) (F.comp F))
        (combine Bool.or (polySuccessor i j) (polySuccessor j i))))
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (A.comp A) ((F.comp F).comp F))
      (combine Bool.or (polyNatEq (A.comp F) (polyConst [])) (polyAnyF hp (A.comp F) (F.comp A))))
      (polyAllF hpair (polyPack (((F.comp F).comp A).comp F) A) (F.comp A))
  have hy := polyPack (hx.comp F) (polyPack ((hx.comp A).comp F) (polyConst (bitEncode (2 : ℕ))))
  have hg := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hy (hw.comp F)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and hg (polyAnyF hp ((hx.comp A).comp A) (hw.comp A)))
    (polyAllF hrow (polyPack hx (hw.comp A)) (hw.comp A))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp : PolyDecodable Pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hi : PolyDecodable InducedPathInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hc : PolyDecodable Certificate := polyDecodable_prod hp hp
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheckRaw hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **INDUCED PATH for bipartite graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem inducedPathBipartite_mem_NP :
    inducedPathBipartiteDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := InducedPathInstance) x with
  | none => simp [inducedPathBipartiteDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [inducedPathBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
