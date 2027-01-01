/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.Iso
public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Reduction.PolyTime
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Bands
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets.Iff
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3SAT reduces to recognition of weak rectangle visibility graphs

A well-formed monotone 3-SAT instance `(n, φ)` is sent to the edge list of the guarded join
of 53 copies of the formula graph `Bphi φ` with four guards (`Reduction.Emit`); every other
instance is sent to a malformed instance. The formula is satisfiable exactly when its formula
graph has an admissible colouring, exactly when the guarded join is a weak rectangle visibility
graph. Composed with the reduction from 3SAT to monotone 3-SAT, this gives the reduction
from 3SAT.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)

namespace Internal.Reduction

private theorem feasible_iff {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    MonotoneThreeSatFeasible i ↔ CNFSat i.2 := by
  rw [cnfSat_iff_exists_satisfies]
  constructor
  · rintro ⟨bs, _, hs⟩
    exact ⟨_, hs⟩
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun j : Fin i.1 => a j), by simp, ?_⟩
    intro c hc
    obtain ⟨l, hl, h⟩ := ha c hc
    have hlt := (hw c hc).2.1 l hl
    refine ⟨l, hl, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hlt, CNFLiteral.Satisfies] using h

private theorem is3_of_wellFormed {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) :
    Cslib.Complexity.Karp.is3 i.2 = true := by
  unfold Cslib.Complexity.Karp.is3
  rw [List.all_eq_true]
  intro c hc
  simp [(hw c hc).1]

private theorem emit_bad {i : MonotoneThreeSatInstance} (hw : ¬ MonotoneThreeSat.WellFormed i) :
    ¬ WellFormed (emit i) := by
  have hb := mt (countP_badClause i).mp hw
  simp only [emit, hb, ↓reduceIte]
  rintro ⟨-, h⟩
  exact (h (0, 0) (by simp)).2.2.1 rfl

private theorem emit_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (emit i) ∧ WeakRectangleVisibilityFeasible (emit i)) := by
  by_cases hw : MonotoneThreeSat.WellFormed i
  · obtain ⟨e⟩ := emit_iso hw
    have hB : Admissible (Bphi i.2) (guardedPhi i.2) ↔ CNFSat i.2 :=
      admissible_Bphi_iff i.2 (is3_of_wellFormed hw)
    have hJ : IsWeakRectangleVisibilityGraph (guardedJoin (Bphi i.2) (guardedPhi i.2) 53) ↔
        IsWeakRectangleVisibilityGraph (Graph (emit i)) :=
      ⟨fun h => h.comap e e.injective (fun _ _ huv => e.map_adj_iff.mpr huv),
        fun h => h.comap e.symm e.symm.injective (fun _ _ huv => e.symm.map_adj_iff.mpr huv)⟩
    constructor
    · rintro ⟨-, hf⟩
      exact ⟨emit_wellFormed hw, hJ.mp (weak_of_admissible _ _ (Bphi_guarded i.2)
        (hB.mpr ((feasible_iff hw).mp hf)) 53)⟩
    · rintro ⟨-, hg⟩
      exact ⟨hw, (feasible_iff hw).mpr (hB.mp (admissible_of_weak _ _ (Bphi_guarded i.2)
        (Bphi_unguarded i.2) (Bphi_no_four_cycle i.2) 53 le_rfl (hJ.mpr hg)))⟩
  · exact ⟨fun h => absurd h.1 hw, fun h => absurd h.1 (emit_bad hw)⟩

end Internal.Reduction

open Internal.Reduction

/-- **MONOTONE 3-SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS.** There is a
polynomial-time map on bit strings that sends exactly the codes of satisfiable well-formed
monotone 3-SAT instances to codes of well-formed graphs that are weak rectangle visibility
graphs. -/
theorem monotoneThreeSatDec_polyManyOneRed_weakRectangleVisibilityRecognition :
    Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec weakRectangleVisibilityRecognitionDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (1, [(0, 0)])
      emit), (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        polyRaw_emit (1, [(0, 0)])).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, weakRectangleVisibilityRecognitionDec, hx, bitDecode_bitEncode,
      WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, weakRectangleVisibilityRecognitionDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (emit_correct i)

/-- **3SAT reduces to RECOGNITION OF WEAK RECTANGLE VISIBILITY GRAPHS.** The decision problem
3SAT has a polynomial-time many-one reduction to the recognition of weak rectangle visibility
graphs. -/
theorem sat3Dec_polyManyOneRed_weakRectangleVisibilityRecognition :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.sat3Dec
      weakRectangleVisibilityRecognitionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP)
    monotoneThreeSatDec_polyManyOneRed_weakRectangleVisibilityRecognition

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
