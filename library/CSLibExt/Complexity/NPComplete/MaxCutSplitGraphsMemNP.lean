/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaxKCutMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic.Linarith

/-!
# MAX CUT on split graphs belongs to NP

Use MAXIMUM k-CUT with two parts for the cut and the simple-edge-list check. The extra
certificate lists a clique meeting every edge, so its complement is independent. We can
omit isolated vertices from the clique. This matters because the vertex count is binary:
a list of all vertices need not have polynomial length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open DominatingSetSplitGraphs (IsSplitGraph)
open MinimumEquivalentDigraph (stepOkRaw stepOkRaw_eq stepOk DAdj polyPairEqRaw size_decodeNat_le)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polySize polyLengthLe)

/-! ### Inserting the number of parts into the input -/

private def twoParts (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
    (delimit (encodeNat 2) ++ afterFrame (afterFrame x)))

private theorem polyTwoParts : IsPolyTime twoParts :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyPack (polyConst (encodeNat 2)) (polyAfterFrame.comp polyAfterFrame)))

private theorem twoParts_iff {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) :
    MaxKCut.maxKCutDec (twoParts x) = true ↔
      MaxCut.WellFormed (n, E, K) ∧ MaxCutSplitGraphsFeasible (n, E, K) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hd : bitDecode (twoParts x) = some (n, E, 2, K) := by
    simp only [twoParts, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, hk, Option.map_some,
      show bitDecode (encodeNat 2) = some (2 : ℕ) from bitDecode_bitEncode (2 : ℕ)]
  simp only [MaxKCut.maxKCutDec, hd, decide_eq_true_eq]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨a, -, ha, cut, hsub, hl, hc⟩
    let S := (Finset.range n).filter fun u => a.getD u 0 = 0
    refine ⟨S, fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1, cut, hsub, hl,
      fun e h => ?_⟩
    obtain ⟨hu, hv, -⟩ := hw.2 e (hsub.subset h)
    have hu' : a.getD e.1 0 < 2 := ha _ hu
    have hv' : a.getD e.2 0 < 2 := ha _ hv
    have := hc e h
    simp only [S, Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
    omega
  · rintro ⟨S, -, cut, hsub, hl, hc⟩
    let a := List.ofFn fun u : Fin n => if u.val ∈ S then 0 else 1
    have get (u : ℕ) (hu : u < n) : a.getD u 0 = if u ∈ S then 0 else 1 := by
      simp [a, List.getD_eq_getElem?_getD, hu]
    refine ⟨a, List.length_ofFn, fun u hu => ?_, cut, hsub, hl, fun e h => ?_⟩
    · rw [get u hu]; split <;> simp
    · obtain ⟨hu, hv, -⟩ := hw.2 e (hsub.subset h)
      rw [get _ hu, get _ hv]
      rcases hc e h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

/-! ### A sparse clique meeting every edge -/

private def SplitList (E : List (ℕ × ℕ)) (C : List ℕ) : Prop :=
  (∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) ∧
    ∀ u ∈ C, ∀ v ∈ C, u = v ∨ (u, v) ∈ E ∨ (v, u) ∈ E

private theorem SplitList.sound {E : List (ℕ × ℕ)} {C : List ℕ} (h : SplitList E C) (n : ℕ) :
    IsSplitGraph (edgeGraph n E) := by
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ C
  have mem (v : Fin n) : v ∈ (S : Set (Fin n)) ↔ v.val ∈ C := by simp [S]
  refine ⟨S, ?_, ?_⟩
  · intro u hu v hv hne
    exact ⟨hne, (h.2 _ ((mem u).mp hu) _ ((mem v).mp hv)).resolve_left
      (fun e => hne (Fin.ext e))⟩
  · rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
    intro u v huv
    rw [mem, mem]
    exact huv.2.elim (fun he => h.1 _ he) (fun he => (h.1 _ he).symm)

private theorem short_split {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hw : MaxCut.WellFormed (n, E, K))
    (hs : IsSplitGraph (edgeGraph n E)) :
    ∃ C, SplitList E C ∧ (bitEncode C).length ≤ 6 * (x.length + 1) ^ 2 := by
  obtain ⟨S, hcl, hind⟩ := hs
  rw [Finset.coe_compl, SimpleGraph.isIndepSet_compl_iff_isVertexCover] at hind
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let C := ends.filter fun u => decide (u ∈ S.map Fin.valEmbedding)
  have vertex {u : ℕ} (h : u ∈ C) : ∃ v ∈ S, v.val = u :=
    Finset.mem_map.mp (of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨C, ⟨fun e he => ?_, fun u hu v hv => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    have adj : (edgeGraph n E).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rcases hind adj with h | h
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he),
        decide_eq_true (Finset.mem_map.mpr ⟨_, h, rfl⟩)⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem he),
        decide_eq_true (Finset.mem_map.mpr ⟨_, h, rfl⟩)⟩)
  · obtain ⟨a, ha, rfl⟩ := vertex hu
    obtain ⟨b, hb, rfl⟩ := vertex hv
    exact or_iff_not_imp_left.mpr fun h => (hcl ha hb (fun e => h (congrArg Fin.val e))).2
  · have hn : n.size ≤ x.length + 1 := by
      rw [← show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1]
      exact (size_decodeNat_le _).trans (by have := length_frames x; omega)
    have hl : C.length ≤ 2 * x.length := by
      apply List.length_filter_le _ _ |>.trans
      simpa [ends, two_mul] using Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx)
    apply (list_nat_encode_length_le C (x.length + 1) fun _ h => ?_).trans
    · exact (Nat.mul_le_mul_right _ hl).trans (by nlinarith)
    · obtain ⟨v, -, rfl⟩ := vertex h
      exact (Nat.size_le_size v.isLt.le).trans hn

/-! ### Checking the split on the original frames -/

private def covers (C e : Bits) : Bool :=
  anyF (fun p v => decide (decodeNat (firstFrame p) = decodeNat v) ||
    decide (decodeNat (afterFrame p) = decodeNat v)) e C

private def compatible (ctx v : Bits) : Bool :=
  let E := afterFrame ctx
  let u := firstFrame ctx
  stepOkRaw E u v || stepOkRaw E v u

private def cliqueRow (ctx u : Bits) : Bool :=
  allF compatible (delimit u ++ firstFrame ctx) (afterFrame ctx)

private def checkSplit (E C : Bits) : Bool :=
  allF covers C E && allF cliqueRow (delimit E ++ C) C

private theorem checkSplit_iff {E C : Bits} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (he : bitDecode E = some es) (hc : bitDecode C = some cs) :
    checkSplit E C = true ↔ SplitList es cs := by
  have cov : allF covers C E = es.all (fun e => decide (e.1 ∈ cs ∨ e.2 ∈ cs)) := by
    refine allF_decode he fun e p hp => ?_
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    unfold covers
    rw [anyF_decode (Q := fun v => decide (p.1 = v) || decide (p.2 = v)) hc
      (fun _ _ h => by rw [Option.some.inj hu, Option.some.inj hv, Option.some.inj h])]
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true, and_or_left, exists_or]
  have rows : allF cliqueRow (delimit E ++ C) C = cs.all (fun u => cs.all fun v =>
      decide (u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es)) := by
    refine allF_decode hc fun u a ha => ?_
    simp only [cliqueRow, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hc fun v b hb => ?_
    rw [Bool.eq_iff_iff]
    simp only [compatible, firstFrame_delimit, afterFrame_delimit, stepOkRaw_eq he,
      Option.some.inj ha, Option.some.inj hb, stepOk, DAdj, Bool.or_eq_true,
      decide_eq_true_eq, List.contains_iff_mem]
    grind
  simp only [checkSplit, cov, rows, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    SplitList]

private theorem polyCheckSplit {E C : Bits → Bits} (he : IsPolyTime E) (hc : IsPolyTime C) :
    IsPolyTime fun s => checkSplit (E s) (C s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have cov : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) := by
    unfold covers
    refine polyAnyF ?_ r f
    exact combine Bool.or (polyNatEq (f.comp f) r) (polyNatEq (f.comp r) r)
  have step {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => stepOkRaw (afterFrame (firstFrame s)) (u s) (v s) :=
    combine Bool.or (polyNatEq hu hv) (polyAnyF polyPairEqRaw (polyPack hu hv) (f.comp r))
  have pair : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (step (f.comp f) r) (step r (f.comp f))
  have row : IsPolyTime fun s => cliqueRow (firstFrame s) (afterFrame s) :=
    polyAllF pair (polyPack r (f.comp f)) (f.comp r)
  exact combine Bool.and (polyAllF cov hc he) (polyAllF row (polyPack he hc) hc)

/-! ### Combining the certificates -/

/-- The split list is framed before the cut witness. Enforce the cut verifier's own bound,
not just the larger bound for the combined certificate. -/
private def verify (bound : ℕ → ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let x := q.1
  let C := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := MaxCutSplitGraphsInstance) x).isSome &&
    (bitDecode (α := List ℕ) C).isSome && decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    checkSplit (firstFrame (afterFrame x)) C && decide (w.length ≤ bound x.length) && V (x, w)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify p.eval V) := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have c := (polyAfterFrame.comp bits).comp polyFirstFrame
  have w := (polyAfterFrame.comp bits).comp polyAfterFrame
  have r := x.comp polyAfterFrame
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have dec := combine Bool.and (inst _ x) (polyDecodable_list polyDecodable_nat _ c)
  have pos := polyNatLt (polyConst []) (r.comp polyAfterFrame)
  have split := combine Bool.and (combine Bool.and dec pos)
    (polyCheckSplit (r.comp polyFirstFrame) c)
  have bound := (polyPair (x.comp (polySize p)) w).comp polyLengthLe
  refine polyFromRaw (combine Bool.and (combine Bool.and split bound) ((polyPair x w).comp hv)) ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify, show decodeNat [] = 0 from rfl]

/-- **MAX CUT on split graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxCutSplitGraphs_mem_NP :
    maxCutSplitGraphsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hv, spec⟩ := comp_mem_NP MaxKCut.maxKCut_mem_NP polyTwoParts
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2 + 1 + p, verify p.eval V,
    polyVerify p hv, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutSplitGraphsInstance) x with
  | none => simp [maxCutSplitGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    have hk : decodeNat (afterFrame (afterFrame x)) = K :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    have he := (decode_pair_fields (decode_pair_fields hx).2).1
    have cut := (twoParts_iff hx).symm.trans (spec x)
    simp only [maxCutSplitGraphsDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, hk, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨⟨hw, hs, hpos⟩, hf⟩
      obtain ⟨C, hc, hl⟩ := short_split hx hw hs
      obtain ⟨w, hw', hV⟩ := cut.mp ⟨hw, hf⟩
      refine ⟨delimit (bitEncode C) ++ w, ?_, ?_⟩
      · rw [List.length_append, length_delimit]; omega
      · rw [firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode]
        exact ⟨⟨⟨⟨rfl, hpos⟩, (checkSplit_iff he (bitDecode_bitEncode C)).mpr hc⟩, hw'⟩, hV⟩
    · rintro ⟨s, -, ⟨⟨⟨⟨hc, hpos⟩, hs⟩, hl⟩, hV⟩⟩
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hw, hf⟩ := cut.mpr ⟨_, hl, hV⟩
      exact ⟨⟨hw, ((checkSplit_iff he hC).mp hs).sound n, hpos⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs
