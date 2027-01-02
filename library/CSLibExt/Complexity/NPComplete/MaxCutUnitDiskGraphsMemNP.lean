/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsDecision
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskMemNP
import CSLibExt.Complexity.NPComplete.MaxKCutMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Preimage

/-!
# MAX CUT on unit disk graphs belongs to NP

Use MAXIMUM k-CUT with two parts for the cut, as in `MaxCutSplitGraphsMemNP`. To check the
geometric model, ask for a bisection cutting at least one edge. Every positive cut supplies an
edge, and its endpoints can always be separated by a bisection. Keep a zero threshold at
zero so that the bisection verifier rejects it as malformed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxBisectionUnitDisk
open MaxKCut (maxKCutDec maxKCut_mem_NP)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyEncode polyFromRaw polyLengthLe polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def probe (i : MaxCutUnitDiskGraphsInstance) : MaxCutUnitDiskGraphsInstance :=
  (i.1, i.2.1, if decide (0 < i.2.2) then 1 else 0)

private def twoParts (i : MaxCutUnitDiskGraphsInstance) : MaxKCut.MaxKCutInstance :=
  (i.1.length, i.2.1, 2, i.2.2)

private theorem bisect_one {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : MaxCut.WellFormed (n, E, K)) (hk : 0 < K) (hf : MaxCut.MaxCutFeasible (n, E, K)) :
    MaxBisectionPlanar.MaxBisectionFeasible (n, E, 1) := by
  obtain ⟨_, _, C, hsub, hlen, _⟩ := hf
  obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.mp (hk.trans_le hlen)
  have hE := hsub.subset he
  obtain ⟨hu, hv, hne, _⟩ := hw.2 e hE
  have h : {e.1} ⊆ (Finset.range n).erase e.2 := by simp [hne, hu]
  obtain ⟨S, huS, hS, hcard⟩ := Finset.exists_subsuperset_card_eq (n := n / 2) h
    (by simp; omega) (by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]
      omega)
  refine ⟨S, fun _ ha => Finset.mem_range.mp (Finset.mem_of_mem_erase (hS ha)), hcard,
    [e], List.singleton_sublist.mpr hE, le_rfl, ?_⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact Or.inl ⟨Finset.singleton_subset_iff.mp huS, fun hvS => Finset.notMem_erase _ _ (hS hvS)⟩

private theorem twoParts_iff (i : MaxCutUnitDiskGraphsInstance)
    (hw : MaxCut.WellFormed (toMaxCut i)) :
    MaxKCut.MaxKCutFeasible (twoParts i) ↔ MaxCutUnitDiskGraphsFeasible i := by
  constructor
  · rintro ⟨a, _, ha, cut, hsub, hl, hc⟩
    let S := (Finset.range i.1.length).filter fun v => a.getD v 0 = 0
    refine ⟨S, fun _ h => Finset.mem_range.mp (Finset.mem_filter.mp h).1, cut, hsub, hl,
      fun e he => ?_⟩
    obtain ⟨hu, hv, _⟩ := hw.2 e (hsub.subset he)
    have hu' : a.getD e.1 0 < 2 := ha _ hu
    have hv' : a.getD e.2 0 < 2 := ha _ hv
    have := hc e he
    simp only [S, Finset.mem_filter, Finset.mem_range, show e.1 < i.1.length from hu,
      show e.2 < i.1.length from hv, true_and]
    omega
  · rintro ⟨S, _, cut, hsub, hl, hc⟩
    let a := List.ofFn fun u : Fin i.1.length => if u.val ∈ S then 0 else 1
    have get (u : ℕ) (hu : u < i.1.length) : a.getD u 0 = if u ∈ S then 0 else 1 := by
      simp [a, List.getD_eq_getElem?_getD, hu]
    refine ⟨a, List.length_ofFn, fun u hu => ?_, cut, hsub, hl, fun e he => ?_⟩
    · rw [get u hu]; change _ < 2; split <;> decide
    · obtain ⟨hu, hv, _⟩ := hw.2 e (hsub.subset he)
      rw [get _ hu, get _ hv]
      rcases hc e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

private theorem accepts_iff (i : MaxCutUnitDiskGraphsInstance) :
    WellFormed i ∧ MaxCutUnitDiskGraphsFeasible i ↔
      maxBisectionUnitDiskDec (bitEncode (probe i)) = true ∧
      maxKCutDec (bitEncode (twoParts i)) = true := by
  simp only [maxBisectionUnitDiskDec, maxKCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hprobe : WellFormed (probe i) ↔ WellFormed i := by
    by_cases hk : 0 < i.2.2 <;> simp [WellFormed, MaxCut.WellFormed, toMaxCut, probe, hk]
  rw [hprobe]
  constructor
  · rintro ⟨hw, hf⟩
    have he := hw.2.2.1
    have hk := hw.2.2.2.2
    refine ⟨⟨hw, ?_⟩, he, (twoParts_iff i he).mpr hf⟩
    simp only [probe, hk, decide_true, ↓reduceIte]
    exact bisect_one he hk hf
  · rintro ⟨⟨hw, _⟩, he, hf⟩
    exact ⟨hw, (twoParts_iff i he).mp hf⟩

/-! ### Pairing the certificates -/

-- Each verifier must enforce its own bound even though the combined witness can be longer.
private theorem both_mem_NP {A B : DecisionProblem} (ha : A ∈ NP) (hb : B ∈ NP) :
    (fun x => A x && B x) ∈ NP := by
  obtain ⟨p, V, hv, hV⟩ := ha
  obtain ⟨q, W, hw, hW⟩ := hb
  refine ⟨p + p + 1 + q, fun s =>
    (decide ((firstFrame s.2).length ≤ p.eval s.1.length) && V (s.1, firstFrame s.2)) &&
    (decide ((afterFrame s.2).length ≤ q.eval s.1.length) && W (s.1, afterFrame s.2)),
    ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp hu
    have s := polyAfterFrame.comp hu
    have u := s.comp polyFirstFrame
    have v := s.comp polyAfterFrame
    have a := combine Bool.and ((polyPair (x.comp (polySize p)) u).comp polyLengthLe)
      ((polyPair x u).comp hv)
    have b := combine Bool.and ((polyPair (x.comp (polySize q)) v).comp polyLengthLe)
      ((polyPair x v).comp hw)
    refine polyFromRaw (combine Bool.and a b) fun ⟨y, w⟩ => ?_
    simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, List.length_replicate]
  · simp only [Bool.and_eq_true, hV, hW, decide_eq_true_eq, Polynomial.eval_add,
      Polynomial.eval_one]
    constructor
    · rintro ⟨⟨u, hu, hVu⟩, ⟨v, hv, hWv⟩⟩
      refine ⟨delimit u ++ v, ?_, ?_⟩
      · rw [List.length_append, length_delimit]; omega
      · rw [firstFrame_delimit, afterFrame_delimit]
        exact ⟨⟨hu, hVu⟩, hv, hWv⟩
    · rintro ⟨w, _, hu, hv⟩
      exact ⟨⟨_, hu⟩, _, hv⟩

private def input (x : Bits) : MaxCutUnitDiskGraphsInstance :=
  (bitDecode (α := MaxCutUnitDiskGraphsInstance) x).elim ([], [], 0) id

private theorem polyInput : IsPolyTime input := by
  have c := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have r := polyCanonical_prod c polyCanonical_nat
  have d := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have t := polyDecodable_prod d polyDecodable_nat
  exact PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list (polyCanonical_prod r r))
    (polyCanonical_prod (polyCanonical_list c) polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod t t))
      (polyDecodable_prod (polyDecodable_list d) polyDecodable_nat)) PolyRaw.id _

/-- **MAX CUT on unit disk graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxCutUnitDiskGraphs_mem_NP :
    maxCutUnitDiskGraphsDec ∈ Cslib.Complexity.NP := by
  have pts : PolyRaw (fun i : MaxCutUnitDiskGraphsInstance => i.1) := PolyRaw.fst
  have edges : PolyRaw (fun i : MaxCutUnitDiskGraphsInstance => i.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have k : PolyRaw (fun i : MaxCutUnitDiskGraphsInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have pos := ((PolyRaw.const 0).pair k).comp PolyRaw.natLt
  have hp : PolyRaw probe :=
    pts.pair (edges.pair (pos.ite (PolyRaw.const 1) (PolyRaw.const 0)))
  have ht : PolyRaw twoParts :=
    (pts.comp PolyRaw.length).pair (edges.pair ((PolyRaw.const 2).pair k))
  have eq : maxCutUnitDiskGraphsDec = fun x =>
      maxBisectionUnitDiskDec (bitEncode (probe (input x))) &&
      maxKCutDec (bitEncode (twoParts (input x))) := by
    funext x
    rw [Bool.eq_iff_iff, Bool.and_eq_true, ← accepts_iff]
    cases h : bitDecode (α := MaxCutUnitDiskGraphsInstance) x with
    | none => simp [maxCutUnitDiskGraphsDec, input, h, WellFormed]
    | some i => simp [maxCutUnitDiskGraphsDec, input, h]
  rw [eq]
  exact both_mem_NP
    (comp_mem_NP maxBisectionUnitDisk_mem_NP ((polyInput.comp hp.isPolyTime).comp polyEncode))
    (comp_mem_NP maxKCut_mem_NP ((polyInput.comp ht.isPolyTime).comp polyEncode))

end MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs
