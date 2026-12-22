/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.FinCases

/-!
# DOMINATING SET for grid graphs belongs to NP

Translate both coordinates by the same offset so that the sites lie in `ℕ²`. The certificate
lists these translated points in input order, the selected points, and auxiliary sums. For each
coordinate `a - b` translated to `v`, the verifier checks `a + r = s` and `v + b = s` for a
supplied sum `s`. This avoids iterating over the potentially exponential coordinate values.
Only the translated vertex list in the certificate must have canonical payloads: the input
may encode the same number in several ways.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)
open GridGraphHamiltonianCircuit (site gridEdges)
open PlanarInterconnectionGrid (EncodedPoint)
open StatMech.Lattice (Site hypercubicLattice)

private abbrev NatPair := ℕ × ℕ
private abbrev Cert := List NatPair × List NatPair × ℕ × List NatPair

private def back (r : ℕ) (v : NatPair) : Site 2 := ![(v.1 : ℤ) - r, (v.2 : ℤ) - r]

private theorem back_injective (r : ℕ) : Function.Injective (back r) := by
  intro v w h
  have hx := congrFun h 0
  have hy := congrFun h 1
  exact Prod.ext (by simpa [back] using hx) (by simpa [back] using hy)

private def near (u v : NatPair) : Bool :=
  (decide (u.1 = v.1) && (decide (u.2 = v.2) || decide (u.2 + 1 = v.2) ||
    decide (v.2 + 1 = u.2))) ||
  (decide (u.2 = v.2) && (decide (u.1 + 1 = v.1) || decide (v.1 + 1 = u.1)))

private theorem near_iff (r : ℕ) (u v : NatPair) : near u v = true ↔
    back r u = back r v ∨ (hypercubicLattice 2).Adj (back r u) (back r v) := by
  rw [(back_injective r).eq_iff, Prod.ext_iff]
  change _ ↔ _ ∨ (∑ j, (back r u j - back r v j).natAbs) = 1
  simp [near, Fin.sum_univ_two, back]
  omega

private theorem grid_mem (P : List EncodedPoint) (u v : Fin P.length) :
    (u.val, v.val) ∈ gridEdges P ↔ u < v ∧
      (hypercubicLattice 2).Adj (site (P.get u)) (site (P.get v)) := by
  simp [gridEdges, List.mem_flatMap, List.mem_filter, List.mem_map, u.isLt, v.isLt]

private theorem graph_adj (P : List EncodedPoint) (k : ℕ) (u v : Fin P.length) :
    (DominatingSet.Graph (toDominatingSetInstance (P, k))).Adj u v ↔
      (hypercubicLattice 2).Adj (site (P.get u)) (site (P.get v)) := by
  change (Cslib.Complexity.Karp.edgeGraph P.length (gridEdges P)).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, grid_mem, grid_mem]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := fun he => h.ne (by rw [he])
    exact ⟨hne, (lt_or_gt_of_ne hne).imp (fun hl => ⟨hl, h⟩) (fun hl => ⟨hl, h.symm⟩)⟩

private def sumsOk (r : ℕ) (p : EncodedPoint) (v s : NatPair) : Bool :=
  decide (p.1.1 + r = s.1) && decide (v.1 + p.1.2 = s.1) &&
    decide (p.2.1 + r = s.2) && decide (v.2 + p.2.2 = s.2)

private def aligned (r : ℕ) (D : List NatPair) (P : List EncodedPoint) (V : List NatPair) : Bool :=
  decide (P.length = V.length) && (P.zip V).all fun q => D.any (sumsOk r q.1 q.2)

private theorem aligned_sites (r : ℕ) (D : List NatPair) {P : List EncodedPoint} {V : List NatPair}
    (h : aligned r D P V = true) : P.map site = V.map (back r) := by
  induction P generalizing V with
  | nil => cases V <;> simp_all [aligned]
  | cons p P ih =>
    cases V with
    | nil => simp [aligned] at h
    | cons v V =>
      simp only [aligned, List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨hl, ⟨s, -, hs⟩, ht⟩ := h
      have he : site p = back r v := by
        simp only [sumsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
        funext j
        fin_cases j <;> simp [site, back] <;> omega
      refine congrArg₂ List.cons he (ih (V := V) ?_)
      simp only [aligned, Bool.and_eq_true]
      exact ⟨hl, ht⟩

private def covers (V C : List NatPair) : Bool :=
  (C.all fun u => V.any fun v => decide (u.1 = v.1) && decide (u.2 = v.2)) &&
    V.all fun v => C.any fun u => near u v

private theorem covers_iff (V C : List NatPair) : covers V C = true ↔
    C ⊆ V ∧ ∀ v ∈ V, ∃ u ∈ C, near u v = true := by
  simp [covers, ← Prod.ext_iff, List.subset_def]

private theorem sites_mem {P : List EncodedPoint} {r : ℕ} {V : List NatPair}
    (he : P.map site = V.map (back r)) (u : NatPair) :
    u ∈ V ↔ ∃ i : Fin P.length, site (P.get i) = back r u := by
  have h : back r u ∈ V.map (back r) ↔ u ∈ V := by simp [(back_injective r).eq_iff]
  rw [← h, ← he, List.mem_map]
  constructor
  · rintro ⟨p, hp, hpu⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i, hpu⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, P.get_mem i, hi⟩

private theorem translated_mem {P : List EncodedPoint} {r : ℕ} {V : List NatPair}
    (he : P.map site = V.map (back r)) (i : Fin P.length) :
    ∃ v ∈ V, back r v = site (P.get i) := by
  apply List.mem_map.mp
  rw [← he]
  exact List.mem_map_of_mem (P.get_mem i)

private theorem feasible_of_covers {P : List EncodedPoint} {k r : ℕ} {V C : List NatPair}
    (he : P.map site = V.map (back r)) (hn : V.Nodup) (hl : C.length ≤ k)
    (hc : covers V C = true) :
    DominatingSet.DominatingSetFeasible (toDominatingSetInstance (P, k)) := by
  obtain ⟨hsub, hdom⟩ := (covers_iff V C).mp hc
  let f (i : Fin P.length) := site (P.get i)
  have hinj : Function.Injective f := by
    have h : (P.map site).Nodup := he.symm ▸ hn.map (back_injective r)
    intro i j hij
    apply Fin.ext
    exact (h.getElem_inj_iff (i := i.val) (j := j.val) (hi := by simp) (hj := by simp)).mp
      (by simpa [f] using hij)
  let S := Finset.univ.filter fun i => f i ∈ C.map (back r)
  refine ⟨S, ?_, fun i => ?_⟩
  · change S.card ≤ k
    have hcard : S.card ≤ (C.map (back r)).toFinset.card :=
      Finset.card_le_card_of_injOn f (fun _ hi => List.mem_toFinset.mpr
        (Finset.mem_filter.mp hi).2) hinj.injOn
    exact hcard.trans ((List.toFinset_card_le _).trans (by simpa using hl))
  · obtain ⟨v, hv, hvi⟩ := translated_mem he i
    obtain ⟨u, hu, huv⟩ := hdom v hv
    obtain ⟨j, hj⟩ := (sites_mem he u).mp (hsub hu)
    have hjs : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_map.mpr ⟨u, hu, hj.symm⟩⟩
    rw [near_iff r, ← hj, hvi] at huv
    rcases huv with h | h
    · have hji : j = i := hinj h
      exact Or.inl (hji ▸ hjs)
    · exact Or.inr ⟨j, hjs, (graph_adj P k j i).mpr h⟩

private theorem covers_of_feasible {P : List EncodedPoint} {k r : ℕ} {V : List NatPair}
    (he : P.map site = V.map (back r))
    (hf : DominatingSet.DominatingSetFeasible (toDominatingSetInstance (P, k))) :
    ∃ C : List NatPair, C.length ≤ k ∧ covers V C = true := by
  change ∃ S : Finset (Fin P.length), S.card ≤ k ∧ ∀ i : Fin P.length,
    i ∈ S ∨ ∃ j ∈ S, (DominatingSet.Graph (toDominatingSetInstance (P, k))).Adj j i at hf
  obtain ⟨S, hsize, hdom⟩ := hf
  choose f hmem hf using translated_mem he
  refine ⟨S.toList.map f, by simpa using hsize, (covers_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    exact hmem i
  · intro v hv
    obtain ⟨i, hi⟩ := (sites_mem he v).mp hv
    rcases hdom i with his | ⟨j, hjs, hadj⟩
    · exact ⟨f i, List.mem_map_of_mem (Finset.mem_toList.mpr his),
        (near_iff r _ _).mpr (Or.inl ((hf i).trans hi))⟩
    · refine ⟨f j, List.mem_map_of_mem (Finset.mem_toList.mpr hjs), (near_iff r _ _).mpr ?_⟩
      rw [hf j, ← hi]
      exact Or.inr ((graph_adj P k j i).mp hadj)

/-! ### Checking the raw certificate -/

private def pointOf (x : Bits) : NatPair := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private theorem pointOf_eq {x : Bits} {v : NatPair} (hx : bitDecode x = some v) : pointOf x = v :=
  Prod.ext (Option.some.inj (decode_pair_fields hx).1) (Option.some.inj (decode_pair_fields hx).2)

-- Check that the last bit is one, with the empty string allowed for zero.
private def canonical (x : Bits) : Bool := x.getLast?.getD true

private theorem canonical_iff (x : Bits) : canonical x = true ↔ x = encodeNat (decodeNat x) := by
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  unfold canonical Cslib.Complexity.FramedCNF.normalizeNat
  cases x.getLast? with
  | none => simp
  | some b => cases b <;> simp

private def cleanPair (_c x : Bits) : Bool := canonical (firstFrame x) && canonical (afterFrame x)

private theorem cleanPair_iff {x : Bits} {v : NatPair} (hx : bitDecode x = some v) :
    cleanPair [] x = true ↔ x = bitEncode v := by
  obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hx
  simp only [cleanPair, Bool.and_eq_true, firstFrame_delimit, afterFrame_delimit, canonical_iff,
    Option.some.inj hp, Option.some.inj hq]
  change p = bitEncode v.1 ∧ q = bitEncode v.2 ↔
    delimit p ++ q = delimit (bitEncode v.1) ++ bitEncode v.2
  constructor
  · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    exact ⟨by simpa using congrArg firstFrame h, by simpa using congrArg afterFrame h⟩

private def distinctVertices (x : Bits) : Bool :=
  allF cleanPair [] x && FrameCount.countCheck false x [true, true]

-- Distinct raw frames suffice only because the certificate uses canonical point codes.
private theorem distinctVertices_iff {x : Bits} {V : List NatPair} (hx : bitDecode x = some V) :
    distinctVertices x = true ↔ x = bitEncode V ∧ V.Nodup := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some V at hx
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hclean : ps.all (cleanPair []) = true ↔ ps = V.map bitEncode := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hx hm hps
    induction hf with
    | nil => simp
    | cons hp _ ih => simp only [List.all_cons, Bool.and_eq_true, cleanPair_iff hp, ih,
        List.map_cons, List.cons.injEq]
  have hcount : (ps.all fun p => decide (2 ≤ ps.count p) == false) = true ↔ ps.Nodup := by
    simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
    exact forall_congr' fun p => forall_congr' fun hp => by
      have := List.count_pos_iff.mpr hp
      omega
  simp only [distinctVertices, Bool.and_eq_true, allF, FrameCount.countCheck, hps, hclean,
    List.length_cons, List.length_nil]
  rw [hcount]
  have hinj : Function.Injective (bitEncode (α := NatPair)) :=
    Function.LeftInverse.injective (g := fun x => (bitDecode (α := NatPair) x).getD (0, 0))
      (by intro v; simp [bitDecode_bitEncode])
  constructor
  · rintro ⟨rfl, hn⟩
    exact ⟨blocks_decode_sound hps, hn.of_map _⟩
  · rintro ⟨rfl, hn⟩
    change undelimitBlocks ((V.map bitEncode).map delimit).flatten = some ps at hps
    rw [undelimitBlocks_flatten_delimit] at hps
    cases hps
    exact ⟨rfl, hn.map hinj⟩

private def sumTest (c s : Bits) : Bool :=
  let p := firstFrame c
  let v := firstFrame (afterFrame c)
  let r := afterFrame (afterFrame c)
  sumsOk (decodeNat r) (pointOf (firstFrame p), pointOf (afterFrame p)) (pointOf v) (pointOf s)

private def alignedEntry (c p v : Bits) : Bool :=
  anyF sumTest (delimit p ++ (delimit v ++ firstFrame c)) (afterFrame c)

private def memberTest (u v : Bits) : Bool :=
  decide ((pointOf u).1 = (pointOf v).1) && decide ((pointOf u).2 = (pointOf v).2)

private def nearTest (v u : Bits) : Bool := near (pointOf u) (pointOf v)

private def gridCheck (x w : Bits) : Bool :=
  let P := firstFrame x
  let k := afterFrame x
  let V := firstFrame w
  let C := firstFrame (afterFrame w)
  let aux := afterFrame (afterFrame w)
  !k.isEmpty && (frameLt k P || frameCountEq k P) && !frameLt k C &&
    distinctVertices V && all2 alignedEntry aux P V &&
    allF (fun vs u => anyF memberTest u vs) V C && allF (fun cs v => anyF nearTest v cs) C V

private def gridVerifier (q : Bits × Bits) : Bool :=
  (bitDecode (α := DominatingSetGridGraphsInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && gridCheck q.1 q.2

private theorem align_decode {aux x y : Bits} {r : ℕ} {D V : List NatPair} {P : List EncodedPoint}
    (ha : bitDecode aux = some (r, D)) (hx : bitDecode x = some P) (hy : bitDecode y = some V) :
    all2 alignedEntry aux x y = aligned r D P V := by
  obtain ⟨hr, hd⟩ := decode_pair_fields ha
  refine all2_decode (Q := fun p v => D.any (sumsOk r p v)) hx hy ?_
  intro p v a b hp hv
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  refine anyF_decode hd ?_
  intro s d hs
  simp only [sumTest, firstFrame_delimit, afterFrame_delimit, pointOf_eq hp₁, pointOf_eq hp₂,
    pointOf_eq hv, pointOf_eq hs, Option.some.inj hr]

private theorem gridVerifier_iff {x w : Bits} {P : List EncodedPoint} {k r : ℕ}
    {V C D : List NatPair}
    (hx : bitDecode x = some (P, k)) (hw : bitDecode w = some (V, C, r, D)) :
    gridVerifier (x, w) = true ↔ 0 < k ∧ k ≤ P.length ∧ C.length ≤ k ∧ firstFrame w = bitEncode V ∧
      V.Nodup ∧ aligned r D P V = true ∧ covers V C = true := by
  obtain ⟨hp, hk⟩ := decode_pair_fields hx
  obtain ⟨hv, hrest⟩ := decode_pair_fields hw
  obtain ⟨hc, haux⟩ := decode_pair_fields hrest
  have hm : allF (fun vs u => anyF memberTest u vs) (firstFrame w)
      (firstFrame (afterFrame w)) = (C.all fun u => V.any fun v =>
        decide (u.1 = v.1) && decide (u.2 = v.2)) := by
    refine allF_decode hc fun u a hu => anyF_decode hv fun v b hb => ?_
    rw [memberTest, pointOf_eq hu, pointOf_eq hb]
  have hn : allF (fun cs v => anyF nearTest v cs) (firstFrame (afterFrame w))
      (firstFrame w) = (V.all fun v => C.any fun u => near u v) := by
    refine allF_decode hv fun v b hb => anyF_decode hc fun u a hu => ?_
    rw [nearTest, pointOf_eq hu, pointOf_eq hb]
  have hk' : (afterFrame x).isEmpty = false ↔ 0 < k := by
    rw [← Option.some.inj hk, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  simp only [gridVerifier, hx, hw, Option.isSome_some, Bool.true_and, gridCheck, Bool.and_eq_true,
    Bool.not_eq_true', hk', frameLt_decode hp, frameCountEq_decode hp, frameLt_decode hc,
    Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Option.some.inj hk,
    distinctVertices_iff hv, align_decode haux hp hv, hm, hn, covers, and_assoc, not_lt]
  rw [eq_comm (a := P.length), ← le_iff_lt_or_eq]

/-! ### Polynomial running time on arbitrary bit strings -/

private theorem polyCanonicalCoord : IsPolyTime canonical := by
  let step (_ b : Bool) : Bool × Bits := (b, [])
  have last (x : Bits) (d : Bool) : scan step (fun b => [b]) d x = [x.getLast?.getD d] := by
    induction x generalizing d with
    | nil => rfl
    | cons b x ih =>
      change scan step (fun b => [b]) b x = _
      rw [ih, List.getLast?_cons]
      cases x.getLast? <;> rfl
  convert polyHead (polyScan step (fun b => [b]) true) using 2 with x
  simp [last, canonical]

private theorem polyDistinct {X : Bits → Bits} (hX : IsPolyTime X) :
    IsPolyTime fun s => distinctVertices (X s) := by
  have hp : IsPolyTime fun s => cleanPair (firstFrame s) (afterFrame s) :=
    combine Bool.and ((polyAfterFrame.comp polyFirstFrame).comp polyCanonicalCoord)
      ((polyAfterFrame.comp polyAfterFrame).comp polyCanonicalCoord)
  exact combine Bool.and (polyAllF hp (polyConst []) hX)
    ((polyPair hX (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false))

private theorem polyAligned : IsPolyTime fun s => alignedEntry (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have p := F.comp F
  have v := (F.comp A).comp F
  have r := (F.comp A).comp A
  have h : IsPolyTime fun s => sumTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatAdd ((p.comp F).comp F) r (A.comp F))
      (polyNatAdd (v.comp F) ((p.comp F).comp A) (A.comp F)))
      (polyNatAdd ((p.comp A).comp F) r (A.comp A)))
      (polyNatAdd (v.comp A) ((p.comp A).comp A) (A.comp A))
  exact polyAnyF h (polyPack (A.comp F) (polyPack (A.comp A) (F.comp F))) (F.comp A)

private theorem polyNear : IsPolyTime fun s => nearTest (firstFrame s) (afterFrame s) := by
  have x := polyAfterFrame.comp polyFirstFrame
  have y := polyAfterFrame.comp polyAfterFrame
  have a := polyFirstFrame.comp polyFirstFrame
  have b := polyFirstFrame.comp polyAfterFrame
  have one := polyConst [true]
  exact combine Bool.or
    (combine Bool.and (polyNatEq x a) (combine Bool.or
      (combine Bool.or (polyNatEq y b) (polyNatAdd y one b)) (polyNatAdd b one y)))
    (combine Bool.and (polyNatEq y b) (combine Bool.or (polyNatAdd x one a) (polyNatAdd a one x)))

private theorem polyGridCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => gridCheck (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hP := hx.comp F
  have hk := hx.comp A
  have hV := hw.comp F
  have hC := (hw.comp A).comp F
  have heq : IsPolyTime fun s => memberTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have bounds := combine Bool.and (polyNotB (hk.comp polyIsEmpty))
    (combine Bool.or (polyFrameLt hk hP) (polyFrameCountEq hk hP))
  have valid := combine Bool.and (combine Bool.and bounds (polyNotB (polyFrameLt hk hC)))
    (polyDistinct hV)
  have alignedTest := polyAll2 polyAligned ((hw.comp A).comp A) hP hV
  exact combine Bool.and (combine Bool.and (combine Bool.and valid alignedTest)
    (polyAllF (P := fun vs u => anyF memberTest u vs) (polyAnyF heq A F) hV hC))
    (polyAllF (P := fun cs v => anyF nearTest v cs) (polyAnyF polyNear A F) hC hV)

private theorem polyGridVerifier : IsPolyTime gridVerifier := by
  have h : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp h
  have hw := polyAfterFrame.comp h
  have point : PolyDecodable NatPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have points := polyDecodable_list point
  have input := polyDecodable_prod (polyDecodable_list (polyDecodable_prod point point))
    polyDecodable_nat
  have cert := polyDecodable_prod points (polyDecodable_prod points
    (polyDecodable_prod polyDecodable_nat points))
  refine polyFromRaw (combine Bool.and (combine Bool.and (input _ hx) (cert _ hw))
    (polyGridCheck hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, gridVerifier]

/-! ### Constructing a short certificate -/

private def sums (r : ℕ) (p : EncodedPoint) : NatPair := (p.1.1 + r, p.2.1 + r)

private def shifted (r : ℕ) (p : EncodedPoint) : NatPair := (p.1.1 + r - p.1.2, p.2.1 + r - p.2.2)

private def small (r : ℕ) (p : EncodedPoint) : Prop :=
  p.1.1 < r ∧ p.1.2 < r ∧ p.2.1 < r ∧ p.2.2 < r

private theorem small_of_decode {x : Bits} {P : List EncodedPoint} {k : ℕ}
    (hx : bitDecode x = some (P, k)) : ∀ p ∈ P, small (2 ^ x.length) p := by
  have hpair : ∀ (b : Bits) (a : NatPair), bitDecode b = some a →
      max a.1.size a.2.size ≤ b.length := by
    intro b a hb
    obtain ⟨y, z, rfl, hy, hz⟩ := decoded_pair_parts hb
    have h₁ := size_decodeNat_le y
    have h₂ := size_decodeNat_le z
    rw [Option.some.inj hy] at h₁
    rw [Option.some.inj hz] at h₂
    rw [List.length_append, length_delimit]
    omega
  let width (p : EncodedPoint) := max (max p.1.1.size p.1.2.size) (max p.2.1.size p.2.2.size)
  have hwidth : ∀ (b : Bits) (p : EncodedPoint), bitDecode b = some p → width p ≤ b.length := by
    intro b p hb
    obtain ⟨y, z, rfl, hy, hz⟩ := decoded_pair_parts hb
    have h₁ := hpair y p.1 hy
    have h₂ := hpair z p.2 hz
    rw [List.length_append, length_delimit]
    unfold width
    omega
  intro p hp
  have hsum := sum_le_of_decode width hwidth (decode_pair_fields hx).1
  have hw := (List.le_sum_of_mem (List.mem_map_of_mem (f := width) hp)).trans hsum
  have h : width p ≤ x.length := by have := length_frames x; omega
  simpa only [small, width, max_le_iff, Nat.size_le, and_assoc] using h

private theorem aligned_shifted {r : ℕ} {P : List EncodedPoint} (h : ∀ p ∈ P, small r p) :
    aligned r (P.map (sums r)) P (P.map (shifted r)) = true := by
  simp only [aligned, List.length_map, decide_true, Bool.true_and, List.all_eq_true,
    List.any_eq_true]
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  rw [List.getElem_zip, List.getElem_map]
  have hi' : i < P.length := by simpa using hi
  have hp := h _ (List.getElem_mem hi')
  refine ⟨sums r P[i], List.mem_map_of_mem (List.getElem_mem hi'), ?_⟩
  change sumsOk r P[i] (shifted r P[i]) (sums r P[i]) = true
  unfold small at hp
  have h₁ : P[i].1.2 ≤ P[i].1.1 + r := by omega
  have h₂ : P[i].2.2 ≤ P[i].2.1 + r := by omega
  simp [sumsOk, sums, shifted, Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂]

private theorem cert_length {n : ℕ} {P : List EncodedPoint} {C : List NatPair}
    (hl : P.length ≤ n) (hp : ∀ p ∈ P, small (2 ^ n) p)
    (hc : C ⊆ P.map (shifted (2 ^ n))) (hc' : C.length ≤ n) :
    (bitEncode (P.map (shifted (2 ^ n)), C, 2 ^ n, P.map (sums (2 ^ n)))).length ≤
      64 * (n + 1) ^ 2 := by
  let r := 2 ^ n
  have short (v : NatPair) (hx : v.1 < r * 2) (hy : v.2 < r * 2) :
      (bitEncode v).length ≤ 3 * n + 4 := by
    have h₁ : v.1.size ≤ n + 1 := Nat.size_le.mpr (by rw [pow_succ]; exact hx)
    have h₂ : v.2.size ≤ n + 1 := Nat.size_le.mpr (by rw [pow_succ]; exact hy)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hv : ∀ v ∈ P.map (shifted r), (bitEncode v).length ≤ 3 * n + 4 := by
    intro v h
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp h
    have hsmall : small r p := hp p hmem
    unfold small at hsmall
    apply short <;> simp only [shifted] <;> omega
  have hd : ∀ v ∈ P.map (sums r), (bitEncode v).length ≤ 3 * n + 4 := by
    intro v h
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp h
    have hsmall : small r p := hp p hmem
    unfold small at hsmall
    apply short <;> simp only [sums] <;> omega
  have bound (L : List NatPair) (hL : L.length ≤ n)
      (h : ∀ v ∈ L, (bitEncode v).length ≤ 3 * n + 4) :
      (bitEncode L).length ≤ n * (2 * (3 * n + 4) + 1) :=
    (length_encode_list_le _ L h).trans (Nat.mul_le_mul_right _ hL)
  have h₁ := bound _ (by simpa using hl) hv
  have h₂ := bound _ hc' (fun v h => hv v (hc h))
  have h₃ := bound _ (by simpa using hl) hd
  have hr : r.size ≤ n + 1 := Nat.size_le.mpr (by
    rw [pow_succ]; have : 0 < r := by unfold r; positivity
    change r < r * 2
    omega)
  change (delimit (bitEncode (P.map (shifted r))) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode r) ++ bitEncode (P.map (sums r))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **DOMINATING SET for grid graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetGridGraphs_mem_NP :
    dominatingSetGridGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, gridVerifier, polyGridVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetGridGraphsInstance) x with
  | none => simp [dominatingSetGridGraphsDec, hx, gridVerifier]
  | some i =>
    obtain ⟨P, k⟩ := i
    simp only [dominatingSetGridGraphsDec, hx]
    rw [decide_eq_true_iff]
    unfold WellFormed GridGraphHamiltonianCircuit.WellFormed
    constructor
    · rintro ⟨⟨hn, hpos, hle⟩, hf⟩
      let r := 2 ^ x.length
      let V := P.map (shifted r)
      let D := P.map (sums r)
      have hp := small_of_decode hx
      have ha : aligned r D P V = true := aligned_shifted hp
      have he := aligned_sites r D ha
      obtain ⟨C, hl, hc⟩ := covers_of_feasible he hf
      have hlen := decoded_fst_list_length_le hx
      refine ⟨bitEncode (V, C, r, D), ?_, ?_⟩
      · simpa using cert_length hlen hp ((covers_iff _ _).mp hc).1 (hl.trans (hle.trans hlen))
      · apply (gridVerifier_iff hx (bitDecode_bitEncode (V, C, r, D))).mpr
        have hv : V.Nodup := List.Nodup.of_map (back r) (he ▸ hn)
        exact ⟨hpos, hle, hl, firstFrame_delimit _ _, hv, ha, hc⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨⟨V, C, r, D⟩, hw⟩ := Option.isSome_iff_exists.mp (show
          (bitDecode (α := Cert) w).isSome = true by
        simp only [gridVerifier, Bool.and_eq_true] at h
        exact h.1.2)
      obtain ⟨hpos, hle, hl, -, hn, ha, hc⟩ := (gridVerifier_iff hx hw).mp h
      have he := aligned_sites r D ha
      exact ⟨⟨he.symm ▸ hn.map (back_injective r), hpos, hle⟩, feasible_of_covers he hn hl hc⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
