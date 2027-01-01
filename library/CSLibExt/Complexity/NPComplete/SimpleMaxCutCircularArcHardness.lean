/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness.Emit

/-!
# SAT reduces to SIMPLE MAX CUT on circular-arc graphs

Compose the reduction to independent set with an interval construction. All the arcs are
nonwrapping, including those that join the centers of different blocks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding Gadget

private theorem correct (k n : ℕ) (bs : Bits) (hl : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) = simpleMaxCutCircularArcDec (emit (encodeKG k n bs)) := by
  have hw : WellFormed (output n k (adjBits n bs)) := by
    apply wellFormed _ (arcs_ordered _ _ (links_valid _ _))
    unfold bound cost pins scale
    positivity
  apply Bool.eq_iff_iff.mpr
  rw [emit_spec _ _ _ hl, signals_iff n k bs hl]
  simp only [simpleMaxCutCircularArcDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  have h := gap _ (baseline n + k) _ (links_valid n (adjBits n bs))
  rw [links_length, links_span] at h
  exact h.symm

/-- **SAT reduces to SIMPLE MAX CUT for circular-arc graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Table 1; de Figueiredo, de Melo, Sasaki and
Silva (2022); Adhikary, Bose, Mukherjee and Roy (2023). -/
public theorem satDec_polyManyOneRed_simpleMaxCutCircularArc :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutCircularArcDec := by
  refine ⟨emit ∘ flipKG ∘ reduceClique,
    (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp polyEmit, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  simp only [Function.comp_apply]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    have he : flipKG (reduceClique x) = encodeKG 1 0 [] := by
      simp [reduceClique, h, flipKG, noKG]
    rw [he]
    exact correct 1 0 [] rfl
  | some φ =>
    have he : flipKG (reduceClique x) =
        encodeKG φ.length (occs φ).length ((cliqueBits φ).map not) := by
      simp [reduceClique, h, toClique, flipKG]
    rw [he]
    exact correct _ _ _ (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc
