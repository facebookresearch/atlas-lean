/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.Internal.GraphFrames
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# 3-colorability of graphs of diameter at most three belongs to NP

The certificate gives the vertex colours at both ends of each edge, checked by GRAPH COLORING,
and a list of the positive vertex numbers. Prepending zero must give exactly `n` entries,
and appending `n` to that must give a strictly increasing sequence. Thus the augmented vertex
list without its final sentinel enumerates `Fin n`. For each pair of vertices we search for
a walk of length at most three, taking each successive vertex from the list.

The binary vertex count can be exponentially larger than the input. The verifier only loops
through supplied frames, not up to that count. On a yes-instance, every vertex other than
zero occurs on an edge by connectedness, so the vertex list fits in a quadratic bit budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (gcCheck ok)
open MetaMathlibExt.Complexity.NPComplete.Internal.GraphFrames
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Reading a graph on the supplied vertex list -/

-- `g` packs the edge list and vertex list. In a recursive call the search context
-- `c` packs `g`, the starting vertex, and the destination, in that order.
private def shortWalk : ℕ → List Bool → List Bool → List Bool → Bool
  | 0, _, x, y => decide (decodeNat x = decodeNat y)
  | k + 1, g, x, y => decide (decodeNat x = decodeNat y) ||
      anyF (fun c z =>
        hasAdj (firstFrame (firstFrame c)) (firstFrame (afterFrame c)) z &&
        shortWalk k (firstFrame c) z (afterFrame (afterFrame c)))
        (delimit g ++ (delimit x ++ y)) (afterFrame g)

private theorem shortWalk_iff {E V : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    {n : ℕ} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n) (k : ℕ) {x y : List Bool} {u v : Fin n}
    (hx : decodeNat x = u.val) (hy : decodeNat y = v.val) :
    shortWalk k (delimit E ++ V) x y = true ↔ (edgeGraph n es).edist u v ≤ k := by
  induction k generalizing x u with
  | zero => simp [shortWalk, hx, hy, SimpleGraph.edist_eq_zero_iff, Fin.ext_iff]
  | succ k ih =>
    simp only [shortWalk, Bool.or_eq_true, decide_eq_true_eq, hx, hy, ← Fin.ext_iff,
      afterFrame_delimit, anyF, hV, List.any_eq_true, firstFrame_delimit, Bool.and_eq_true]
    constructor
    · rintro (rfl | ⟨z, hz, hadj, hrest⟩)
      · simp
      let w : Fin n := ⟨decodeNat z, (hvs _).mp (List.mem_map_of_mem hz)⟩
      have ha := (hasAdj_iff (u := u) (v := w) hE hx rfl).mp hadj
      have hr := (ih (u := w) (x := z) rfl).mp hrest
      refine (SimpleGraph.edist_triangle (v := w)).trans ?_
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha, Nat.cast_succ, add_comm]
      exact add_le_add hr le_rfl
    · intro h
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (ne_of_lt (lt_of_le_of_lt h (ENat.natCast_lt_top _)))
      have hl : p.length ≤ k + 1 := by exact_mod_cast hp.le.trans h
      cases p with
      | nil => exact Or.inl rfl
      | @cons u w v ha q =>
        obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hvs w.val).mpr w.isLt)
        refine Or.inr ⟨z, hz, (hasAdj_iff hE hx he).mpr ha, (ih he).mpr ?_⟩
        have hq : q.length ≤ k := Nat.le_of_succ_le_succ hl
        exact (SimpleGraph.edist_le q).trans (by exact_mod_cast hq)

-- Check all destinations from `x` in the packed graph `g`.
private def diameterRow (g x : List Bool) : Bool :=
  allF (fun c y => shortWalk 3 (firstFrame c) (afterFrame c) y) (delimit g ++ x) (afterFrame g)

private def diameterTest (g : List Bool) : Bool := allF diameterRow g (afterFrame g)

private theorem diameterTest_iff {E V : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    {n : ℕ} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n) :
    diameterTest (delimit E ++ V) = true ↔ (edgeGraph n es).ediam ≤ 3 := by
  simp only [diameterTest, diameterRow, allF, afterFrame_delimit, firstFrame_delimit, hV,
    List.all_eq_true, SimpleGraph.ediam_le_iff]
  constructor
  · intro h u v
    obtain ⟨x, hx, he⟩ := List.mem_map.mp ((hvs u.val).mpr u.isLt)
    obtain ⟨y, hy, hf⟩ := List.mem_map.mp ((hvs v.val).mpr v.isLt)
    simpa using (shortWalk_iff hE hV hvs 3 he hf).mp (h x hx y hy)
  · intro h x hx y hy
    let u : Fin n := ⟨decodeNat x, (hvs _).mp (List.mem_map_of_mem hx)⟩
    let v : Fin n := ⟨decodeNat y, (hvs _).mp (List.mem_map_of_mem hy)⟩
    exact (shortWalk_iff hE hV hvs 3 (u := u) (v := v) rfl rfl).mpr (by simpa using h u v)

/-! ### Certifying the diameter restriction -/

-- The two lists in the lockstep check overlap in the entire witness `V`. They start
-- at zero and end at the input count, respectively, even when `V` is empty.
private def classTest (N E V : List Bool) : Bool :=
  enumTest N V && diameterTest (delimit E ++ (delimit [] ++ V))

private theorem classTest_iff {N E V : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs) :
    classTest N E V = true ↔ vs.length + 1 = decodeNat N ∧
      (([] :: vs ++ [N]).map decodeNat).SortedLT ∧ (edgeGraph (decodeNat N) es).ediam ≤ 3 := by
  have hleft : undelimitBlocks (delimit [] ++ V) = some ([] :: vs) := by
    rw [blocks_delimit, hV]; rfl
  simp only [classTest, Bool.and_eq_true, enumTest_iff hV, and_assoc]
  exact and_congr_right fun hlen => and_congr_right fun hsorted =>
    diameterTest_iff hE hleft (enum_covers hlen hsorted)

private theorem classTest_sound {N E V : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode E = some es) (h : classTest N E V = true) :
    0 < decodeNat N ∧ (edgeGraph (decodeNat N) es).ediam ≤ 3 := by
  cases hv : undelimitBlocks V with
  | none => simp [classTest, enumTest, frameCountEq, blocks_delimit, hv] at h
  | some vs =>
    obtain ⟨hlen, -, hd⟩ := (classTest_iff hE hv).mp h
    exact ⟨hlen ▸ Nat.succ_pos _, hd⟩

private theorem classTest_complete {N E : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode E = some es) (hn : 0 < decodeNat N)
    (hd : (edgeGraph (decodeNat N) es).ediam ≤ 3) :
    classTest N E (bitEncode (List.range (decodeNat N)).tail) = true := by
  have he := enumTest_complete (N := N) hn
  have h := bitDecode_bitEncode (List.range (decodeNat N)).tail
  rw [decode_list_nat] at h
  obtain ⟨vs, hv, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlen, hsorted⟩ := (enumTest_iff hv).mp he
  exact (classTest_iff hE hv).mpr ⟨hlen, hsorted, hd⟩

/-! ### Polynomial running time for each fixed search depth -/

private theorem polyShortWalk (k : ℕ) {g x y : List Bool → List Bool}
    (hg : IsPolyTime g) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => shortWalk k (g s) (x s) (y s) := by
  induction k generalizing g x y with
  | zero => exact polyNatEq hx hy
  | succ k ih =>
    have f := polyFirstFrame
    have a := polyAfterFrame
    have hnext := polyHasAdj ((f.comp f).comp f) ((f.comp a).comp f) a
    have hrest := ih (f.comp f) a ((f.comp a).comp a)
    exact combine Bool.or (polyNatEq hx hy) (polyAnyF (combine Bool.and hnext hrest)
      (polyPack hg (polyPack hx hy)) (hg.comp a))

private theorem polyClassTest {N E V : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hV : IsPolyTime V) :
    IsPolyTime fun s => classTest (N s) (E s) (V s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hg := polyPack hE (polyPack (polyConst []) hV)
  have hrow : IsPolyTime fun s => diameterRow (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun c y => shortWalk 3 (firstFrame c) (afterFrame c) y)
      (polyShortWalk 3 (f.comp f) (f.comp a) a) (polyPack f a) (f.comp a)
  exact combine Bool.and (polyEnumTest hN hV) (polyAllF hrow hg (hg.comp a))

/-! ### Combining the search with the GRAPH COLORING verifier -/

-- The certificate starts with a framed GRAPH COLORING witness; the remaining frames
-- enumerate the positive vertices. Guard the split of the input by the actual instance decoder.
private def verify (q : List Bool × List Bool) : Bool :=
  let N := firstFrame q.1
  let E := afterFrame q.1
  (bitDecode (α := ThreeColorabilityDiameterThreeInstance) q.1).isSome &&
    gcCheck (delimit N ++ (delimit E ++ encodeNat 3)) (firstFrame q.2) &&
    classTest N E (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := hx.comp polyAfterFrame
  have hvalid : PolyDecodable ThreeColorabilityDiameterThreeInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hgc := (polyPair (polyPack hn (polyPack he (polyConst (encodeNat 3))))
    (hw.comp polyFirstFrame)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hd := polyClassTest hn he (hw.comp polyAfterFrame)
  apply polyFromRaw (combine Bool.and (combine Bool.and (hvalid _ hx) hgc) hd)
  rintro ⟨x, w⟩
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (w : List Bool) :
    verify (x, w) = true ↔
      (∃ cs, bitDecode (firstFrame w) = some cs ∧ ok n 3 es cs = true) ∧
      classTest (firstFrame x) (afterFrame x) (afterFrame w) = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have heq : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ encodeNat 3)) = some (n, es, 3) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, Option.some.inj hn, he, GraphColoring.Verification.Top.decode_nat,
      decode_encodeNat, Option.map_some]
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, gcCheck, heq]
  cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) <;> simp

/-- **3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityDiameterThree_mem_NP :
    threeColorabilityDiameterThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold threeColorabilityDiameterThreeDec
  cases hx : bitDecode (α := ThreeColorabilityDiameterThreeInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    obtain ⟨hN, hE⟩ := decode_pair_fields hx
    have hnum := Option.some.inj hN
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨⟨hw, hn, hd⟩, hf⟩
      change 0 < n at hn
      change (edgeGraph n es).ediam ≤ 3 at hd
      obtain ⟨cs, hc, hl, hb⟩ := GraphColoring.Verification.complete (n := n) (K := 3)
        (es := es) hw hf
      refine ⟨delimit (bitEncode cs) ++ bitEncode (List.range n).tail, ?_, (verify_iff hx _).mpr ?_⟩
      · have hm := decoded_snd_list_length_le hx
        have hconn : (edgeGraph n es).Connected :=
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          ⟨SimpleGraph.preconnected_of_ediam_ne_top
            (ne_of_lt (lt_of_le_of_lt hd (by simpa using ENat.natCast_lt_top 3)))⟩
        have hv := vertices_le_of_connected hconn
        have hcs := GraphColoring.Verification.witness_length_le cs _ hb
        rw [hl] at hcs
        have hr := bounded_nat_list_encode_length_le (List.range n).tail n (by simp)
          (fun i hi => List.mem_range.mp (List.mem_of_mem_tail hi))
        have h₁ : (bitEncode cs).length ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
        have h₂ : (bitEncode (List.range n).tail).length ≤ 9 * (x.length + 1) ^ 2 := by nlinarith
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · rw [firstFrame_delimit, afterFrame_delimit]
        refine ⟨⟨cs, bitDecode_bitEncode _, hc⟩, ?_⟩
        rw [← hnum] at hn hd ⊢
        exact classTest_complete hE hn hd
    · rintro ⟨w, -, hw⟩
      obtain ⟨⟨cs, -, hc⟩, hd⟩ := (verify_iff hx w).mp hw
      obtain ⟨hgraph, hf⟩ := GraphColoring.Verification.sound hc
      have hclass := classTest_sound hE hd
      rw [hnum] at hclass
      exact ⟨⟨hgraph, hclass⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree
