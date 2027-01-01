/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFourDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4 belongs to NP

This module proves `feedbackVertexSetBipartitePlanarMaxDegreeFour_mem_NP`: the decision problem
`feedbackVertexSetBipartitePlanarMaxDegreeFourDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

-- A certificate has two parts. The first is a witness for a verifier of FEEDBACK VERTEX SET on
-- bipartite graphs (`FeedbackVertexSetBipartite.exists_verifier`), which accepts exactly when the
-- instance is well formed, its graph is bipartite and a feedback vertex set of at most `K`
-- vertices exists. The second is a drawing certificate for planar graphs of maximum degree 4
-- (`ChromaticNumberPlanarMaxDegreeFour.drawingCheck`), whose check also asks for `0 < K ≤ n`.

/-- Drawing certificates (`ChromaticNumberPlanarMaxDegreeFour.drawingCheck`). -/
private abbrev Drawing := List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)

/-- The drawing test on an instance, read from the first bit string, and a drawing certificate,
read from the second. -/
private def drawTest (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := FeedbackVertexSetInstance × Drawing) (delimit p.1 ++ p.2)).elim false
    ChromaticNumberPlanarMaxDegreeFour.drawingCheck

/-- The verifier built from a verifier `V` of FEEDBACK VERTEX SET on bipartite graphs: `V` reads
its witness from the first frame of the certificate, and the drawing test reads the drawing
certificate from the rest of it. -/
private def verify (V : List Bool × List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  V (q.1, firstFrame q.2) && drawTest (q.1, afterFrame q.2)

/-- The drawing test on the instance and on the certificate after its first frame is raw
polynomial-time. -/
private theorem polyDraw :
    PolyRaw fun p : List Bool × List Bool => drawTest (p.1, afterFrame p.2) := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have cp : PolyCanonical (ℕ × ℕ × ℕ) := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have dp : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have cI : PolyCanonical FeedbackVertexSetInstance :=
    polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)
  have dI : PolyDecodable FeedbackVertexSetInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)
  have cD : PolyCanonical Drawing :=
    polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cp cn))
  have dD : PolyDecodable Drawing :=
    polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dp dn))
  have input : PolyRaw fun p : List Bool × List Bool => delimit p.1 ++ afterFrame p.2 :=
    PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit))
      (PolyRaw.snd.comp (PolyRaw.of_bits polyAfterFrame))
  exact input.comp (PolyRaw.of_bits (PolyRaw.decodeElim (polyCanonical_prod cI cD)
    (polyDecodable_prod dI dD) ChromaticNumberPlanarMaxDegreeFour.drawingCheck_polyRaw false))

private theorem polyVerify {V : List Bool × List Bool → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify V) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have rawV : PolyRaw V :=
    PolyRaw.of_decoder (StreamScan.polyPair (polyFirstFrame.comp hu) (polyAfterFrame.comp hu))
      (fun ⟨x, w⟩ => by
        simp only [PolyRaw.encode_pair, Function.comp_apply, firstFrame_delimit,
          afterFrame_delimit, StreamScan.unframeBits_encode]) hv
  have first : PolyRaw fun p : List Bool × List Bool => (p.1, firstFrame p.2) :=
    PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp (PolyRaw.of_bits polyFirstFrame))
  exact (PolyRaw.boolOp Bool.and (first.comp rawV) polyDraw).isPolyTime

/-! ### Membership in NP -/

/-- The certificate bound: `64 (|x| + 1)^2` for the first part and `14000 (|x| + 1)^3` for the
drawing certificate, with room for the frame. -/
private noncomputable def bound : Polynomial ℕ := Polynomial.C 14200 * (Polynomial.X + 1) ^ 3

/-- The degree bound and planarity of the two graph models agree: both are the edge graph of the
instance. -/
private theorem wellFormed_iff (i : FeedbackVertexSetInstance) :
    WellFormed i ↔ FeedbackVertexSetBipartite.WellFormed i ∧
      ChromaticNumberPlanarMaxDegreeFour.WellFormed i := by
  unfold WellFormed FeedbackVertexSetBipartite.WellFormed
    ChromaticNumberPlanarMaxDegreeFour.WellFormed
  constructor
  · rintro ⟨⟨hw, hp, hd⟩, hb, hK, hKn⟩
    exact ⟨⟨hw, hb⟩, hw, hK, hKn, hp, hd⟩
  · rintro ⟨⟨hw, hb⟩, -, hK, hKn, hp, hd⟩
    exact ⟨⟨hw, hp, hd⟩, hb, hK, hKn⟩

private theorem verify_iff {V : List Bool × List Bool → Bool}
    (hc : ∀ x, FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec x →
      ∃ w : List Bool, w.length ≤ 64 * (x.length + 1) ^ 2 ∧ V (x, w))
    (hs : ∀ x w, V (x, w) → FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec x)
    (x : List Bool) :
    feedbackVertexSetBipartitePlanarMaxDegreeFourDec x = true ↔
      ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify V (x, w) = true := by
  classical
  constructor
  · intro h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetBipartitePlanarMaxDegreeFourDec, hx] at h
    | some i =>
      simp only [feedbackVertexSetBipartitePlanarMaxDegreeFourDec, hx, decide_eq_true_eq,
        wellFormed_iff] at h
      obtain ⟨⟨hb, hw⟩, hf⟩ := h
      have hbd : FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec x := by
        simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq]
        exact ⟨hb, hf⟩
      obtain ⟨w, hwl, hv⟩ := hc x hbd
      obtain ⟨rs, hr, hrl⟩ := ChromaticNumberPlanarMaxDegreeFour.drawingCheck_complete hw hx
      refine ⟨delimit w ++ bitEncode rs, ?_, ?_⟩
      · rw [List.length_append, length_delimit]
        simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have h2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
        have h1 : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
      · simp only [verify, drawTest, firstFrame_delimit, afterFrame_delimit, hv, Bool.true_and,
          GraphColoring.Verification.Top.decode_delimit_append, hx, bitDecode_bitEncode,
          Option.bind_some, Option.map_some, Option.elim_some]
        exact hr
  · rintro ⟨w, -, h⟩
    rw [verify, Bool.and_eq_true] at h
    obtain ⟨hv, hdr⟩ := h
    have hb := hs x _ hv
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx] at hb
    | some i =>
      simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx,
        decide_eq_true_eq] at hb
      obtain ⟨hbw, hf⟩ := hb
      simp only [drawTest, GraphColoring.Verification.Top.decode_delimit_append, hx,
        Option.bind_some] at hdr
      cases hr : bitDecode (α := Drawing) (afterFrame w) with
      | none => simp [hr] at hdr
      | some rs =>
        simp only [hr, Option.map_some, Option.elim_some] at hdr
        have hw := ChromaticNumberPlanarMaxDegreeFour.drawingCheck_sound hbw.1 hdr
        simp only [feedbackVertexSetBipartitePlanarMaxDegreeFourDec, hx, decide_eq_true_eq,
          wellFormed_iff]
        exact ⟨⟨hbw, hw⟩, hf⟩

/-- **FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetBipartitePlanarMaxDegreeFour_mem_NP :
    feedbackVertexSetBipartitePlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hp, hc, hs⟩ := FeedbackVertexSetBipartite.exists_verifier
  exact ⟨bound, verify V, polyVerify hp, verify_iff hc hs⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
