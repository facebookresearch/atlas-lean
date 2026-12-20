/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphHomomorphismTriangleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Tactic.FinCases

/-!
# GRAPH HOMOMORPHISM onto a triangle belongs to NP

The certificate gives the colors of the two endpoints of each listed edge. The GRAPH COLORING
verifier checks the graph and the consistency of this sparse coloring. Three further tests look
for each edge of the triangle in the list of color pairs, in either orientation. This ensures
surjectivity even on vertices, without enumerating the possibly many isolated vertices of the
input graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle

open GraphHomomorphismIdentification GraphColoring.Verification
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity (isPolyTime_fst)
open IsPolyTime (combine)

/-! ### Recovering the coloring of the listed edges -/

private def paint (f : ℕ → Fin 3) (e : ℕ × ℕ) : ℕ × ℕ := (f e.1, f e.2)

-- Retain the actual colors in the certificate: an arbitrary proper coloring need not hit
-- every edge of the target.
private theorem coloring_iff {n : ℕ} {es cs : List (ℕ × ℕ)} :
    ok n 3 es cs = true ↔ GraphColoring.WellFormed (n, es, 3) ∧
      ∃ f : ℕ → Fin 3, cs = es.map (paint f) ∧ ∀ e ∈ es, f e.1 ≠ f e.2 := by
  constructor
  · intro h
    refine ⟨(sound h).1, ?_⟩
    simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := h
    let f : ℕ → Fin 3 := fun v => ⟨colorOf (recs es cs) v, colorOf_lt hs (by decide) v⟩
    have hcs : (recs es cs).map (fun r => r.2.2) = cs := by
      rw [recs, List.map_zipWith]
      simpa only [List.zip, List.map_zipWith] using
        (List.map_snd_zip (l₁ := es) (l₂ := cs) hlen.ge)
    refine ⟨f, ?_, ?_⟩
    · calc
        cs = (recs es cs).map (fun r => r.2.2) := hcs.symm
        _ = ((recs es cs).map (fun r => (r.1, r.2.1))).map (paint f) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro r hr
          obtain ⟨ha, hb⟩ := colorOf_rec hs hp hr
          exact Prod.ext ha.symm hb.symm
        _ = es.map (paint f) := by rw [map_recs es cs hlen]
    · intro e he
      obtain ⟨r, hr, ha, hb⟩ := mem_es hlen he
      obtain ⟨h₁, h₂⟩ := colorOf_rec hs hp hr
      rw [← ha, ← hb, Ne, Fin.ext_iff]
      change colorOf (recs es cs) r.1 ≠ colorOf (recs es cs) r.2.1
      rw [h₁, h₂]
      exact ((single_iff _ _ _).mp (hs r hr)).2.2.2.2.2
  · rintro ⟨⟨hnd, hw⟩, f, rfl, hcol⟩
    simp only [ok, Bool.and_eq_true, List.length_map, beq_self_eq_true, List.all_eq_true,
      recs_map, allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, by simp⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, hne, -⟩ := hw e he
      exact (single_iff _ _ _).mpr ⟨hu, hv, (f e.1).isLt, (f e.2).isLt, hne,
        fun h => hcol e he (Fin.ext h)⟩
    · refine hnd.imp_of_mem fun {e d} he hd hne => ?_
      rw [pairOk_iff]
      dsimp only [paint]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        apply (hw d hd).2.2.2
        rwa [show (d.2, d.1) = e from Prod.ext h.1.symm h.2.symm]
      all_goals intro h; rw [h]

/-! ### Checking that all three edges occur -/

private def occurs (a b : ℕ) (w : List Bool) : Bool :=
  anyF (fun _ p => decide (decodeNat (firstFrame p) = a) &&
    decide (decodeNat (afterFrame p) = b)) [] w

private theorem polyOccurs (a b : ℕ) : IsPolyTime (occurs a b) := by
  have h (k : ℕ) {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => decide (decodeNat (g s) = k) := by
    simpa only [decode_encodeNat] using polyNatEq hg (polyConst (encodeNat k))
  have hid : IsPolyTime (fun s : List Bool => s) := isPolyTime_dup.comp isPolyTime_fst
  unfold occurs
  exact polyAnyF (combine Bool.and (h a (polyAfterFrame.comp polyFirstFrame))
    (h b (polyAfterFrame.comp polyAfterFrame))) (polyConst []) hid

private theorem occurs_iff {w : List Bool} {cs : List (ℕ × ℕ)} (hw : bitDecode w = some cs)
    (a b : ℕ) : occurs a b w = true ↔ (a, b) ∈ cs := by
  unfold occurs
  rw [anyF_decode (Q := fun p => decide (p.1 = a) && decide (p.2 = b)) hw]
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨p, hp, ha, hb⟩ => (Prod.ext ha hb : p = (a, b)) ▸ hp,
      fun h => ⟨(a, b), h, rfl, rfl⟩⟩
  · rintro p ⟨i, j⟩ hp
    obtain ⟨hi, hj⟩ := decode_pair_fields hp
    have hi' : decodeNat (firstFrame p) = i := Option.some.inj hi
    have hj' : decodeNat (afterFrame p) = j := Option.some.inj hj
    simp only [hi', hj']

private def hits (a b : Fin 3) (w : List Bool) : Bool := occurs a b w || occurs b a w

private def covers (w : List Bool) : Bool := hits 0 1 w && hits 0 2 w && hits 1 2 w

private theorem hits_iff {n : ℕ} {es : List (ℕ × ℕ)} {w : List Bool} {f : ℕ → Fin 3}
    (hw : GraphColoring.WellFormed (n, es, 3)) (hc : bitDecode w = some (es.map (paint f)))
    {a b : Fin 3} (hab : a ≠ b) : hits a b w = true ↔
      ((GraphG (withTriangle (n, es))).map (fun v => f v.val)).Adj a b := by
  rw [hits, Bool.or_eq_true, occurs_iff hc, occurs_iff hc, SimpleGraph.map_adj']
  have lift (x y : Fin 3) (h : (x.val, y.val) ∈ es.map (paint f)) :
      ∃ u v : Fin n, (GraphG (withTriangle (n, es))).Adj u v ∧ f u.val = x ∧ f v.val = y := by
    obtain ⟨e, he, hxy⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    exact ⟨⟨e.1, hu⟩, ⟨e.2, hv⟩, ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩,
      Fin.ext (congrArg Prod.fst hxy), Fin.ext (congrArg Prod.snd hxy)⟩
  constructor
  · rintro (h | h)
    · exact ⟨hab, lift a b h⟩
    · obtain ⟨u, v, huv, hu, hv⟩ := lift b a h
      exact ⟨hab, v, u, huv.symm, hv, hu⟩
  · rintro ⟨-, u, v, huv, rfl, rfl⟩
    rcases huv.2 with h | h
    · exact Or.inl (List.mem_map_of_mem (f := paint f) h)
    · exact Or.inr (List.mem_map_of_mem (f := paint f) h)

private theorem covers_iff {n : ℕ} {es : List (ℕ × ℕ)} {w : List Bool} {f : ℕ → Fin 3}
    (hw : GraphColoring.WellFormed (n, es, 3)) (hc : bitDecode w = some (es.map (paint f))) :
    covers w = true ↔ (GraphG (withTriangle (n, es))).map (fun v => f v.val) =
      GraphH (withTriangle (n, es)) := by
  rw [covers, Bool.and_eq_true, Bool.and_eq_true, hits_iff hw hc (by decide),
    hits_iff hw hc (by decide), hits_iff hw hc (by decide)]
  generalize (GraphG (withTriangle (n, es))).map (fun v => f v.val) = G
  constructor
  · rintro ⟨⟨h₀₁, h₀₂⟩, h₁₂⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [GraphH, withTriangle, Cslib.Complexity.Karp.edgeGraph, h₀₁, h₀₂, h₁₂,
        h₀₁.symm, h₀₂.symm, h₁₂.symm]
  · rintro rfl
    simp only [GraphH, withTriangle, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide

/-! ### Verification on raw inputs -/

private def coloringInput (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (3 : ℕ))

private theorem decode_coloringInput {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) : bitDecode (coloringInput x) = some (n, es, 3) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [coloringInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphHomomorphismTriangleInstance) q.1).isSome &&
    gcCheck (coloringInput q.1) q.2 && covers q.2

private theorem polyVerify : IsPolyTime verify := by
  have hd : PolyDecodable GraphHomomorphismTriangleInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hi : IsPolyTime coloringInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst _))
  have hh (a b : Fin 3) : IsPolyTime (hits a b) :=
    combine Bool.or (polyOccurs a b) (polyOccurs b a)
  have hc : IsPolyTime covers := combine Bool.and (combine Bool.and (hh 0 1) (hh 0 2)) (hh 1 2)
  have hid : IsPolyTime (fun s : List Bool => s) := isPolyTime_dup.comp isPolyTime_fst
  exact polyCombinePair (polyCombinePair (isPolyTime_fst.comp (hd _ hid))
    (hi.map_fst.comp isPolyTime_gcCheck)) ((isPolyTime_swap.comp isPolyTime_fst).comp hc)

private theorem verify_iff {x w : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) : verify (x, w) = true ↔
      GraphColoring.WellFormed (n, es, 3) ∧ ∃ f : ℕ → Fin 3,
        bitDecode w = some (es.map (paint f)) ∧ (∀ e ∈ es, f e.1 ≠ f e.2) ∧
        (GraphG (withTriangle (n, es))).map (fun v => f v.val) = GraphH (withTriangle (n, es)) := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, gcCheck, decode_coloringInput hx,
    Bool.and_eq_true]
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none => simp
  | some cs =>
    simp only [coloring_iff, Option.some.injEq]
    constructor
    · rintro ⟨⟨h, f, rfl, hs⟩, hc⟩
      exact ⟨h, f, rfl, hs, (covers_iff h hw).mp hc⟩
    · rintro ⟨h, f, rfl, hs, hc⟩
      exact ⟨⟨h, f, rfl, hs⟩, (covers_iff h hw).mpr hc⟩

/-- **GRAPH HOMOMORPHISM onto a triangle belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphHomomorphismTriangle_mem_NP :
    graphHomomorphismTriangleDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 21 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  unfold graphHomomorphismTriangleDec
  cases hx : bitDecode (α := GraphHomomorphismTriangleInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      verify_iff hx]
    constructor
    · rintro ⟨⟨hnd, he, -⟩, g, -, hind, hmap⟩
      let f : ℕ → Fin 3 := fun v => if h : v < n then g ⟨v, h⟩ else 0
      have hf (v : Fin n) : f v.val = g v := by simp [f, v.isLt]
      refine ⟨bitEncode (es.map (paint f)), ?_, ⟨hnd, he⟩, f, bitDecode_bitEncode _, ?_, ?_⟩
      · have hlen := witness_length_le (es.map (paint f)) 3 (by
          intro c hc
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
          exact ⟨(f e.1).isLt, (f e.2).isLt⟩)
        rw [List.length_map] at hlen
        have := decoded_snd_list_length_le hx
        omega
      · intro e h
        obtain ⟨hu, hv, hne, -⟩ := he e h
        let u : Fin n := ⟨e.1, hu⟩
        let v : Fin n := ⟨e.2, hv⟩
        change f u.val ≠ f v.val
        rw [hf u, hf v]
        intro huv
        have hne' : u ≠ v := fun h => hne (congrArg Fin.val h)
        exact @hind (g v) u huv v rfl hne' ⟨hne', Or.inl h⟩
      · rwa [show (fun v : Fin n => f v.val) = g from funext hf]
    · rintro ⟨w, -, ⟨hnd, he⟩, f, -, hcol, hmap⟩
      refine ⟨⟨hnd, he, ?_⟩, fun v => f v.val, ?_, ?_, hmap⟩
      · dsimp [withTriangle]
        decide
      · intro a
        change Fin 3 at a
        obtain ⟨b, hb⟩ := exists_ne a
        have hab : (GraphH (withTriangle (n, es))).Adj a b := by
          simp only [GraphH, withTriangle, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
          revert hb
          revert a b
          decide
        rw [← hmap] at hab
        obtain ⟨-, u, _, _, hu, -⟩ := hab
        exact ⟨u, hu⟩
      · intro a u hu v hv _ huv
        have h : f u.val = f v.val := hu.trans hv.symm
        rcases huv.2 with h' | h'
        · exact hcol _ h' h
        · exact hcol _ h' h.symm

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle
