/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.PinsWF
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.ZeroBends
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Sound
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Frames
public import CSLibExt.Complexity.NPComplete.GridIntersectionGraphRecognitionHardness

/-!
# The reduction for every `k`

For `k ≥ 1`, the pinned graph of the gadget graph of a bipartite graph is built in polynomial time.
With the soundness of the pins and the drawing for completeness, GRID INTERSECTION GRAPH RECOGNITION
reduces to RECOGNITION OF `B_k`-VPG graphs. With the case `k = 0`, so does SAT for every `k`.
-/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open MetaMathlibExt.Complexity.NPComplete.GridIntersectionGraphRecognition

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
  Cslib.Complexity.PolynomialEncoding.PolyRaw

private theorem rawPinVerts : PolyRaw pinVerts := by
  have h1 : PolyRaw (fun I : BkVPGInstance => I.2.flatMap fun e => [e.1, e.2]) :=
    listFlatMap (h := fun I : BkVPGInstance => I.2) (f := fun _ e => [e.1, e.2]) snd
      (cons (snd.comp fst) (singleton (snd.comp snd)))
  exact (dedup_comp h1).congr fun I => rfl

private theorem rawPins_N (k : ℕ) : PolyRaw (fun I : BkVPGInstance => I.1 * pinSize k) :=
  natMul fst (const (pinSize k))

private theorem rawPins_g (k : ℕ) : PolyRaw (fun q : (BkVPGInstance × ℕ) × (ℕ × ℕ) =>
      (q.1.2 * pinSize k + q.2.1, q.1.2 * pinSize k + q.2.2)) :=
    pair (natAdd (natMul (fst.comp snd) (const (pinSize k))) (snd.comp fst))
      (natAdd (natMul (fst.comp snd) (const (pinSize k))) (snd.comp snd))

private theorem rawPins_f (k : ℕ) : PolyRaw (fun p : BkVPGInstance × ℕ =>
      (localEdges k).map fun e => (p.2 * pinSize k + e.1, p.2 * pinSize k + e.2)) :=
  listMap (h := fun _ : BkVPGInstance × ℕ => localEdges k)
    (f := fun p e => (p.2 * pinSize k + e.1, p.2 * pinSize k + e.2)) (const (localEdges k))
    (rawPins_g k)

/- The shifted copy of the local edges. -/
private noncomputable def shiftedLocal (k x : ℕ) : List (ℕ × ℕ) :=
  (localEdges k).map fun e => (x * pinSize k + e.1, x * pinSize k + e.2)

private theorem rawPins_f' (k : ℕ) : PolyRaw (fun p : BkVPGInstance × ℕ => shiftedLocal k p.2) :=
  rawPins_f k

private theorem rawPins_L (k : ℕ) : PolyRaw (fun I : BkVPGInstance => (pinVerts I).flatMap
    (shiftedLocal k)) :=
  listFlatMap (h := pinVerts) (f := fun _ x => shiftedLocal k x) rawPinVerts (rawPins_f' k)

private theorem rawPins_pt (k : ℕ) (s s' : Bool) : PolyRaw (fun p : BkVPGInstance × (ℕ × ℕ) =>
      (p.2.1 * pinSize k + hostIdx k s, p.2.2 * pinSize k + hostIdx k s')) :=
  pair (natAdd (natMul (snd.comp fst) (const (pinSize k))) (const (hostIdx k s)))
    (natAdd (natMul (snd.comp snd) (const (pinSize k))) (const (hostIdx k s')))

private theorem rawPins_C (k : ℕ) : PolyRaw (fun I : BkVPGInstance => I.2.flatMap
    (crossEdges k)) := by
  have hc : PolyRaw (fun p : BkVPGInstance × (ℕ × ℕ) => crossEdges k p.2) :=
    cons (rawPins_pt k false false) (cons (rawPins_pt k false true)
      (cons (rawPins_pt k true false) (singleton (rawPins_pt k true true))))
  exact listFlatMap (h := fun I : BkVPGInstance => I.2) (f := fun _ e => crossEdges k e) snd hc

private theorem rawPins (k : ℕ) : PolyRaw (pins k) :=
  (pair (rawPins_N k) (append (rawPins_L k) (rawPins_C k))).congr fun I => by
    simp only [pins]; rfl

/- The reduction for `k ≥ 1`. -/
private noncomputable def convertK (k : ℕ) (i : Src) : BkVPGInstance :=
  if inRange i then pins k (build i) else bad

private theorem convertK_correct (k : ℕ) (hk : 1 ≤ k) (i : Src) :
    (GridIntersectionGraphRecognition.WellFormed i ∧ GridIntersectionGraphRecognitionFeasible i) ↔
      (WellFormed (convertK k i) ∧ IsBkVPG k (Graph (convertK k i))) := by
  by_cases h : inRange i = true
  · have hr := (inRange_iff i).mp h
    have hc : convertK k i = pins k (build i) := by simp [convertK, h]
    rw [hc]
    constructor
    · rintro ⟨⟨hnd, -⟩, hf⟩
      exact ⟨wellFormed_pins k ((wellFormed_build hr).mpr hnd), pins_complete k hr hnd hf⟩
    · rintro ⟨hw, hb⟩
      have hwb := wellFormed_of_pins k hw
      exact ⟨⟨(wellFormed_build hr).mp hwb, hr⟩, feasible_of_bkVPG hr (bk_to_b0 hk hwb hb)⟩
  · have hr : ¬InRange i := fun hr => h ((inRange_iff i).mpr hr)
    have hc : convertK k i = bad := by simp [convertK, h]
    rw [hc]
    constructor
    · rintro ⟨⟨-, hr'⟩, -⟩
      exact absurd hr' hr
    · rintro ⟨hw, -⟩
      exact absurd (hw.2 (0, 0) (by simp [bad])).1 (by simp [bad])

private theorem rawConvertK (k : ℕ) : PolyRaw (convertK k) :=
  PolyRaw.ite rawInRange (rawBuild.comp (rawPins k)) (PolyRaw.const bad)

/- For `k ≥ 1`, GRID INTERSECTION GRAPH RECOGNITION reduces in polynomial time to RECOGNITION
OF `B_k`-VPG graphs. -/
private theorem gig_polyManyOneRed_bk (k : ℕ) (hk : 1 ≤ k) :
    Cslib.Complexity.PolyManyOneRed gridIntersectionGraphRecognitionDec
      (bkVPGRecognitionDec k) := by
  refine ⟨fun x => bitEncode ((bitDecode (α := Src) x).elim bad (convertK k)),
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_list
            (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
              FrameLoop.polyDecodable_nat))))
      (rawConvertK k) bad) MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun x => ?_⟩
  cases hx : bitDecode (α := Src) x with
  | none =>
    simp [gridIntersectionGraphRecognitionDec, bkVPGRecognitionDec, hx, bad, WellFormed]
  | some i =>
    simp only [gridIntersectionGraphRecognitionDec, bkVPGRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convertK_correct k hk i)

/- SAT reduces in polynomial time to RECOGNITION OF `B_k`-VPG graphs, for every `k`. -/
theorem satDec_polyManyOneRed_bk (k : ℕ) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (bkVPGRecognitionDec k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Cslib.Complexity.PolyManyOneRed.trans
      satDec_polyManyOneRed_gridIntersectionGraphRecognition
      gridIntersectionGraphRecognitionDec_polyManyOneRed_bkVPGRecognitionDec_zero
  · exact Cslib.Complexity.PolyManyOneRed.trans
      satDec_polyManyOneRed_gridIntersectionGraphRecognition (gig_polyManyOneRed_bk k hk)

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
