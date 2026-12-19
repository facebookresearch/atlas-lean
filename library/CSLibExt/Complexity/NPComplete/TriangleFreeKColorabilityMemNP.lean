/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityDefs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# K-COLORABILITY OF TRIANGLE-FREE GRAPHS belongs to NP for every fixed K

Keep the certificate for fixed-color graph coloring. To exclude triangles, scan triples of
edges in both orientations, comparing the decoded endpoint numbers. This works even for
noncanonical encodings, and never enumerates the potentially exponentially many isolated
vertices allowed by a binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyCombinePair)
open GraphColoring (GraphColoringInstance Graph)
open FixedKColorability (fixedKColorabilityDec fixedKColorabilityDec_mem_NP)

-- Test both orders of the endpoints of each listed edge.
private def someArc (es : List Bool) (P : List Bool → List Bool → Bool) : Bool :=
  anyF (fun _ e => P (firstFrame e) (afterFrame e) || P (afterFrame e) (firstFrame e)) [] es

-- Pass the current input as the context of the frame loop. In a nested scan this gives the
-- inner test access to the edges chosen by the outer scans.
private theorem polySomeArc {es : List Bool → List Bool}
    {P : List Bool → List Bool → List Bool → Bool} (hes : IsPolyTime es)
    (hP : ∀ (s u v : List Bool → List Bool), IsPolyTime s → IsPolyTime u → IsPolyTime v →
      IsPolyTime fun x => P (s x) (u x) (v x)) :
    IsPolyTime fun x => someArc (es x) (P x) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have h := polyAnyF (P := fun x e =>
      P x (firstFrame e) (afterFrame e) || P x (afterFrame e) (firstFrame e))
    (IsPolyTime.combine Bool.or (hP _ _ _ polyFirstFrame hf ha) (hP _ _ _ polyFirstFrame ha hf))
    (c := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ hes
  simpa only [someArc, anyF, id_eq] using h

private theorem someArc_iff {es : List Bool} {E : List (ℕ × ℕ)}
    {P : List Bool → List Bool → Bool} {Q : ℕ → ℕ → Prop} (hd : bitDecode es = some E)
    (hP : ∀ u v, P u v = true ↔ Q (decodeNat u) (decodeNat v)) :
    someArc es P = true ↔ ∃ a b, ((a, b) ∈ E ∨ (b, a) ∈ E) ∧ Q a b := by
  classical
  unfold someArc
  rw [anyF_decode (Q := fun e => decide (Q e.1 e.2 ∨ Q e.2 e.1)) hd, List.any_eq_true]
  · simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, he, hab | hba⟩
      · exact ⟨a, b, Or.inl he, hab⟩
      · exact ⟨b, a, Or.inr he, hba⟩
    · rintro ⟨a, b, he | he, hab⟩
      · exact ⟨(a, b), he, Or.inl hab⟩
      · exact ⟨(b, a), he, Or.inr hab⟩
  · rintro e ⟨a, b⟩ he
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    rw [Bool.eq_iff_iff, Bool.or_eq_true, hP, hP, decide_eq_true_eq,
      Option.some.inj ha, Option.some.inj hb]

private def hasTriangle (es : List Bool) : Bool :=
  someArc es fun a b => someArc es fun c d =>
    decide (decodeNat a = decodeNat c) && someArc es fun e f =>
      decide (decodeNat b = decodeNat e) && decide (decodeNat d = decodeNat f)

private theorem polyHasTriangle : IsPolyTime hasTriangle := by
  unfold hasTriangle
  refine polySomeArc (es := id) ⟨Turing.idComputableInPolyTime bitEncode⟩ ?_
  intro s a b hs ha hb
  refine polySomeArc hs ?_
  intro t c d ht hc hd
  refine IsPolyTime.combine Bool.and (polyNatEq (ht.comp ha) hc) (polySomeArc (ht.comp hs) ?_)
  intro r e f hr he hf
  exact IsPolyTime.combine Bool.and (polyNatEq (hr.comp (ht.comp hb)) he)
    (polyNatEq (hr.comp hd) hf)

private theorem noTriangle_iff {i : GraphColoringInstance} {es : List Bool}
    (hd : bitDecode es = some i.2.1) (hw : GraphColoring.WellFormed i) :
    (!hasTriangle es) = true ↔ (Graph i).CliqueFree 3 := by
  let edge (a b : ℕ) := (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1
  have bounds : ∀ {a b}, edge a b → a < i.1 ∧ b < i.1 ∧ a ≠ b := by
    rintro a b (h | h)
    · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ h
      exact ⟨ha, hb, hn⟩
    · obtain ⟨hb, ha, hn, -⟩ := hw.2 _ h
      exact ⟨ha, hb, hn.symm⟩
  have ht : hasTriangle es = true ↔ ∃ a b, edge a b ∧ ∃ c d, edge c d ∧ a = c ∧
      ∃ e f, edge e f ∧ b = e ∧ d = f := by
    refine someArc_iff hd fun a b => someArc_iff hd fun c d => ?_
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right' (someArc_iff hd fun e f => ?_)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rw [Bool.not_eq_true', ← Bool.not_eq_true, ht]
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h ⟨a, b, hab.2, a, c, hac.2, rfl, b, c, hbc.2, rfl, rfl⟩
  · rintro h ⟨a, b, hab, _, c, hac, rfl, _, _, hbc, rfl, rfl⟩
    obtain ⟨ha, hb, nab⟩ := bounds hab
    obtain ⟨-, hc, nac⟩ := bounds hac
    exact h {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨⟨fun e => nab (congrArg Fin.val e), hab⟩, ⟨fun e => nac (congrArg Fin.val e), hac⟩,
        ⟨fun e => (bounds hbc).2.2 (congrArg Fin.val e), hbc⟩⟩)

-- The fixed-color decision already rejects undecodable strings and malformed graph-coloring
-- instances. Only on well-formed graph-coloring instances do we need the triangle scan's spec.
private theorem accept_iff (k : ℕ) (x : List Bool) :
    triangleFreeKColorabilityDec k x = true ↔ fixedKColorabilityDec k x = true ∧
      (!hasTriangle (firstFrame (afterFrame x))) = true := by
  classical
  unfold triangleFreeKColorabilityDec fixedKColorabilityDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => simp
  | some i =>
    obtain ⟨n, E, K⟩ := i
    have he := (decode_pair_fields (decode_pair_fields hd).2).1
    rw [decide_eq_true_iff, decide_eq_true_iff, WellFormed, FixedKColorability.WellFormed]
    by_cases hw : GraphColoring.WellFormed (n, E, K)
    · rw [noTriangle_iff he hw]
      tauto
    · simp [hw]

private theorem triangleFreeKColorabilityDec_mem_NP (k : ℕ) :
    triangleFreeKColorabilityDec k ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := fixedKColorabilityDec_mem_NP k
  have check := polyNotB ((polyAfterFrame.comp polyFirstFrame).comp polyHasTriangle)
  refine ⟨p, _, polyCombinePair hR (Cslib.Complexity.isPolyTime_fst.comp check), fun x => ?_⟩
  rw [accept_iff, spec]
  simp only [Function.comp_apply, Bool.and_eq_true, ← and_assoc, exists_and_right]

-- The bound is part of the problem statement, but the verifier works for every number of colors.
set_option linter.unusedVariables false in
/-- **K-COLORABILITY OF TRIANGLE-FREE GRAPHS belongs to NP for every fixed `K ≥ 3`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem triangleFreeKColorability_mem_NP (k : ℕ) (hk : 3 ≤ k) :
    triangleFreeKColorabilityDec k ∈ Cslib.Complexity.NP :=
  triangleFreeKColorabilityDec_mem_NP k

end MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability
