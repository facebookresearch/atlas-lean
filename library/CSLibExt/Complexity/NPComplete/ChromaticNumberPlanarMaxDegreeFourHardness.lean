/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilitySatDecPolyManyOneRedPlanarDegreeFourThreeColorability
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# SAT reduces to CHROMATIC NUMBER for planar graphs of maximum degree four

We reuse the reduction to planar 3-colorability of maximum degree four. To meet the additional
constraint `0 < K ≤ n`, give a nonempty graph at most three colors, one per vertex if it has
fewer than three vertices. Replace the empty graph by a single isolated vertex. Keeping the
edge list even in this case preserves rejection: neither zero nor one vertex admits a simple edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

open Cslib.Complexity (IsPolyTime isPolyTime_const isPolyTime_id)
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open GraphColoring (GraphColoringInstance GraphColoringFeasible)
open PlanarDegreeFourThreeColorability (Graph PlanarDegreeFourThreeColorabilityInstance
  PlanarDegreeFourThreeColorabilityFeasible planarDegreeFourThreeColorabilityDec
  satDec_polyManyOneRed_planarDegreeFourThreeColorability)

private def addColorBound (i : PlanarDegreeFourThreeColorabilityInstance) : GraphColoringInstance :=
  let n := max i.1 1
  (n, i.2, min n 3)

private theorem addColorBound_correct (i : PlanarDegreeFourThreeColorabilityInstance) :
    PlanarDegreeFourThreeColorability.WellFormed i ∧ PlanarDegreeFourThreeColorabilityFeasible i ↔
      WellFormed (addColorBound i) ∧ GraphColoringFeasible (addColorBound i) := by
  classical
  obtain ⟨n, es⟩ := i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change _ ↔ WellFormed (1, es, 1) ∧ GraphColoringFeasible (1, es, 1)
    constructor
    · rintro ⟨⟨⟨hnd, he⟩, _⟩, _⟩
      refine ⟨⟨⟨hnd, fun e h => (Nat.not_lt_zero _ (he e h).1).elim⟩, Nat.one_pos, le_rfl,
        ?_, ?_⟩, ?_⟩
      · exact Or.inr ⟨fun _ => 0, Function.injective_of_subsingleton _,
          fun _ _ h => (h.ne (Subsingleton.elim ..)).elim,
          fun _ _ _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩
      · intro v
        rw [SimpleGraph.degree_eq_zero_of_subsingleton]
        decide
      · simpa [GraphColoringFeasible] using (GraphColoring.Graph (1, es, 1)).colorable_of_fintype
    · rintro ⟨⟨⟨hnd, he⟩, _⟩, _⟩
      refine ⟨⟨⟨hnd, ?_⟩, Or.inl (by simp), fun v => v.elim0⟩, ?_⟩
      · intro e h
        obtain ⟨hu, hv, hne, _⟩ := he e h
        exact (hne ((Nat.lt_one_iff.mp hu).trans (Nat.lt_one_iff.mp hv).symm)).elim
      · exact (Graph (0, es)).colorable_of_fintype.mono (by simp)
  · have hbound : addColorBound (n, es) = (n, es, min n 3) := by
      simp only [addColorBound, max_eq_left (show 1 ≤ n from hn)]
    rw [hbound]
    refine and_congr ?_ ?_
    · have hpos : 0 < min n 3 := by omega
      simp only [PlanarDegreeFourThreeColorability.WellFormed, WellFormed, hpos, min_le_left,
        true_and, ← SimpleGraph.ncard_neighborSet]
      rfl
    · change (Graph (n, es)).Colorable 3 ↔ (Graph (n, es)).Colorable (min n 3)
      refine ⟨fun hc => ?_, fun hc => hc.mono (min_le_right ..)⟩
      rcases le_total n 3 with h | h
      · rw [min_eq_left h]
        simpa using (Graph (n, es)).colorable_of_fintype
      · rwa [min_eq_right h]

/-- **SAT reduces to CHROMATIC NUMBER for planar graphs of maximum degree 4.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4], comment; Garey, Johnson
and Stockmeyer (1976). -/
public theorem satDec_polyManyOneRed_chromaticNumberPlanarMaxDegreeFour :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chromaticNumberPlanarMaxDegreeFourDec := by
  apply satDec_polyManyOneRed_planarDegreeFourThreeColorability.trans
  have hi := isPolyTime_id (α := PlanarDegreeFourThreeColorabilityInstance)
  have hn := polyMaxNat (polyFst hi) (isPolyTime_const 1)
  have hb : IsPolyTime addColorBound :=
    polyProd hn (polyProd (polySnd hi) (polyMinNat hn (isPolyTime_const 3)))
  refine ⟨_, polyDecodeThen (hb.comp polyEncode) [], fun x => ?_⟩
  rw [Bool.eq_iff_iff, planarDegreeFourThreeColorabilityDec, chromaticNumberPlanarMaxDegreeFourDec]
  cases bitDecode (α := PlanarDegreeFourThreeColorabilityInstance) x with
  | none => rfl
  | some i =>
    simp only [Option.elim_some, Function.comp_apply, bitDecode_bitEncode, decide_eq_true_eq]
    exact addColorBound_correct i

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour
