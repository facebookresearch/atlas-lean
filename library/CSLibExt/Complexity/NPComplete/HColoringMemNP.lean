/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# H-COLORING belongs to NP

For a fixed pattern `(m, hs)`, the certificate gives the two colors of each edge in input
order. The sparse GRAPH COLORING verifier checks well-formedness and consistency for `m`
colors. We check the same certificate against `hs` in both orientations. A vertex missing
from the certificate can take color zero since a non-bipartite pattern has a vertex.

Each color needs only a constant number of bits, so the certificate length is linear in the
input length even when the binary vertex count is large. Neither check enumerates vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring.Verification
open GraphHomomorphism (WellFormed GraphHomomorphismFeasible)

/-! ### The verifier on bit strings -/

-- Hardwire the pattern: a disjunction of comparisons with the two endpoints of each edge.
private theorem polyPatternMem (hs : List (ℕ × ℕ)) {u v : List Bool → List Bool}
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => decide ((decodeNat (u s), decodeNat (v s)) ∈ hs) := by
  have eqConst {f : List Bool → List Bool} (hf : IsPolyTime f) (a : ℕ) :
      IsPolyTime fun s => decide (decodeNat (f s) = a) := by
    simpa only [decode_encodeNat] using polyNatEq hf (polyConst (encodeNat a))
  induction hs with
  | nil =>
    simp only [List.not_mem_nil, decide_false]
    exact polyHead (polyConst [])
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.mem_cons, Prod.mk.injEq, Bool.decide_or, Bool.decide_and]
    exact IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and (eqConst hu a) (eqConst hv b)) ih

-- The raw fields need not be canonical binary numerals. Compare their decoded values.
private def patternCheck (hs : List (ℕ × ℕ)) (w : List Bool) : Bool :=
  allF (fun _ p =>
    let a := decodeNat (firstFrame p)
    let b := decodeNat (afterFrame p)
    decide ((a, b) ∈ hs) || decide ((b, a) ∈ hs)) [] w

private theorem patternCheck_iff (hs : List (ℕ × ℕ)) {w : List Bool} {cs : List (ℕ × ℕ)}
    (hw : bitDecode w = some cs) :
    patternCheck hs w = true ↔ ∀ c ∈ cs, c ∈ hs ∨ c.swap ∈ hs := by
  unfold patternCheck
  rw [allF_decode (Q := fun c => decide (c ∈ hs) || decide (c.swap ∈ hs)) hw]
  · simp [List.all_eq_true]
  · rintro p ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [Option.some.inj ha, Option.some.inj hb, Prod.swap_prod_mk]

-- Turn a decoded `(n, es)` into `(n, es, m)` without changing either raw field.
private def addPalette (m : ℕ) (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode m)

private theorem decode_addPalette (m : ℕ) {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) :
    bitDecode (addPalette m x) = some (n, es, m) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp only [addPalette, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, he, bitDecode_bitEncode, Option.map_some]

-- Check that the original input decodes before using its projections.
private def verify (m : ℕ) (hs : List (ℕ × ℕ)) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HColoringInstance) q.1).isSome &&
    gcCheck (addPalette m q.1) q.2 && patternCheck hs q.2

private theorem polyVerify (m : ℕ) (hs : List (ℕ × ℕ)) : IsPolyTime (verify m hs) := by
  have hid : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hd : PolyDecodable HColoringInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hg : IsPolyTime (addPalette m) :=
    polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst (bitEncode m)))
  have hp : IsPolyTime (patternCheck hs) := by
    unfold patternCheck
    refine polyAllF ?_ (polyConst []) hid
    exact polyAfterFrame.comp (IsPolyTime.combine Bool.or
      (polyPatternMem hs polyFirstFrame polyAfterFrame)
      (polyPatternMem hs polyAfterFrame polyFirstFrame))
  have hf := Cslib.Complexity.isPolyTime_fst
  exact StreamScan.polyCombinePair (StreamScan.polyCombinePair (hf.comp (hd id hid))
    (hg.map_fst.comp isPolyTime_gcCheck)) ((isPolyTime_swap.comp hf).comp hp)

private theorem verify_iff (m : ℕ) (hs : List (ℕ × ℕ)) {x w : List Bool} {n : ℕ}
    {es cs : List (ℕ × ℕ)} (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some cs) :
    verify m hs (x, w) = true ↔ ok n m es cs = true ∧ ∀ c ∈ cs, c ∈ hs ∨ c.swap ∈ hs := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, gcCheck, decode_addPalette m hx, hw,
    Bool.and_eq_true, patternCheck_iff hs hw]

/-! ### Correctness of the certificate -/

private theorem coloringOfCertificate {n m : ℕ} {es cs hs : List (ℕ × ℕ)} (hm : 0 < m)
    (hok : ok n m es cs = true) (hc : ∀ c ∈ cs, c ∈ hs ∨ c.swap ∈ hs) :
    GraphHomomorphismFeasible (withPattern m hs (n, es)) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlen, -⟩, hsingle⟩, hpairs⟩ := hok
  let f (u : Fin n) : Fin m := ⟨colorOf (recs es cs) u, colorOf_lt hsingle hm _⟩
  refine ⟨f, ?_⟩
  intro e he hu hv
  obtain ⟨r, hr, hr₁, hr₂⟩ := mem_es hlen he
  have hmem : r.2.2 ∈ cs := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    unfold recs at hi ⊢
    rw [List.getElem_zipWith]
    exact List.getElem_mem _
  obtain ⟨h₁, h₂⟩ := colorOf_rec hsingle hpairs hr
  simp only [GraphHomomorphism.GraphTarget, withPattern, Cslib.Complexity.Karp.edgeGraph,
    SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, f]
  rw [← hr₁, ← hr₂, h₁, h₂]
  exact ⟨((single_iff n m r).mp (hsingle r hr)).2.2.2.2.2, hc _ hmem⟩

private theorem certificateOfColoring {n m : ℕ} {es hs : List (ℕ × ℕ)} (hm : 0 < m)
    (hw : WellFormed (withPattern m hs (n, es)))
    (hf : GraphHomomorphismFeasible (withPattern m hs (n, es))) :
    ∃ cs : List (ℕ × ℕ), (bitEncode cs).length ≤ es.length * (6 * m + 3) ∧
      ok n m es cs = true ∧ ∀ c ∈ cs, c ∈ hs ∨ c.swap ∈ hs := by
  obtain ⟨f, hf⟩ := hf
  let col (u : ℕ) : Fin m := if h : u < n then f ⟨u, h⟩ else ⟨0, hm⟩
  let colors (e : ℕ × ℕ) : ℕ × ℕ := (col e.1, col e.2)
  have hedges (e) (he : e ∈ es) :
      col e.1 ≠ col e.2 ∧ (colors e ∈ hs ∨ (colors e).swap ∈ hs) := by
    obtain ⟨hu, hv, -⟩ := hw.2.1 e he
    have hadj := hf e he hu hv
    change e.1 < n at hu
    change e.2 < n at hv
    simp only [colors, col, hu, hv, ↓reduceDIte]
    exact hadj
  refine ⟨es.map colors, ?_, ?_, ?_⟩
  · rw [← List.length_map (f := colors) (as := es)]
    apply witness_length_le
    intro c hc
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨(col e.1).isLt, (col e.2).isLt⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, List.length_map, Bool.or_eq_true, bne_iff_ne,
      List.all_eq_true, recs_map, allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, Or.inr hm.ne'⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, hne, -⟩ := hw.2.1 e he
      exact (single_iff ..).mpr ⟨hu, hv, (col e.1).isLt, (col e.2).isLt, hne,
        fun h => (hedges e he).1 (Fin.ext h)⟩
    · apply hw.1.imp_of_mem
      intro e d he _ hne
      rw [pairOk_iff]
      have hrev := (hw.2.1 e he).2.2.2
      dsimp only [colors]
      refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        apply hrev
        rwa [show (e.2, e.1) = d from Prod.ext h.2 h.1]
      all_goals exact fun h => congrArg (fun v => (col v).val) h
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact (hedges e he).2

/-- **H-COLORING belongs to NP for every fixed non-bipartite `H`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hColoring_mem_NP (m : ℕ) (hs : List (ℕ × ℕ)) (hH : ValidPattern m hs) :
    hColoringDec m hs ∈ Cslib.Complexity.NP := by
  classical
  have hm : 0 < m := by
    by_contra! h
    apply hH.2
    exact (Cslib.Complexity.Karp.edgeGraph m hs).colorable_of_fintype.mono (by simp; omega)
  refine ⟨Polynomial.X * Polynomial.C (6 * m + 3), verify m hs, polyVerify m hs, fun x => ?_⟩
  unfold hColoringDec
  cases hx : bitDecode (α := HColoringInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hb, hok, hc⟩ := certificateOfColoring hm hw hf
      exact ⟨bitEncode cs, hb.trans (Nat.mul_le_mul_right _ (decoded_snd_list_length_le hx)),
        (verify_iff m hs hx (bitDecode_bitEncode cs)).mpr ⟨hok, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, gcCheck, hw, decode_addPalette m hx] at hv
      | some cs =>
        obtain ⟨hok, hc⟩ := (verify_iff m hs hx hw).mp hv
        have hg := (sound hok).1
        exact ⟨⟨hg.1, hg.2, hH.1⟩, coloringOfCertificate hm hok hc⟩

end MetaMathlibExt.Complexity.NPComplete.HColoring
