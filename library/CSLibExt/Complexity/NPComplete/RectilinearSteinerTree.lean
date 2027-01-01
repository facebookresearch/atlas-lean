/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Membership
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Joining
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Emitter
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Computability.Complexity.DenseSATInNP

/-!
# RECTILINEAR STEINER TREE is NP-complete

For membership, move integer coordinates onto the finite terminal grid and
certify the resulting links with ranks and suffix costs. For hardness, route a
padded dense formula through a rectangular array of lattice crossings. Four
isolated groups per cell account for the entire budget above the terminal count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
open Board Emitter

/-- The empty formula maps to a single terminal at the origin. A nonempty formula
maps to the encoded array for its padded literal mask. -/
def reduceDense (w : List Bool) : List Bool :=
  if (padDense w).isEmpty then bitEncode (([0], 1) : RectilinearSteinerTreeInstance)
  else bitEncode (parse (padDense w)).instanceOf

/-- The reduction computes its output in polynomial time on the canonical encoding
of bit strings. -/
theorem reduceDense_poly : IsPolyTime reduceDense :=
  polyIte (isPolyTime_padDense.comp polyIsEmpty) (polyConst _)
    (polyBoard (parse_ready.comp isPolyTime_padDense))

/-- The reduction preserves the answer on every bit string, including those that
decode to an empty formula. -/
theorem reduceDense_correct (w : List Bool) :
    denseSatDec w = rectilinearSteinerTreeDec (reduceDense w) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, decide_eq_true_eq, rectilinearSteinerTreeDec, reduceDense]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases empty : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, empty]
    simp only [hp, List.isEmpty_nil, ↓reduceIte, bitDecode_bitEncode, decide_eq_true_eq]
    constructor
    · intro _
      refine ⟨by simp [WellFormed], Rooted.cert_sound (r := 0) (c := [0]) ?_⟩
      simp [Rooted.accepts, Cslib.Complexity.PolynomialEncoding.ListChecks.chainTo_def,
        Rooted.step, Rooted.len, Rooted.site, rectilinear]
    · exact fun _ ↦ ⟨[], fun c hc ↦ by simp [empty] at hc⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [empty])
    have hp : padDense w =
        List.replicate (w.length / 2) true ++ false ::
          (List.replicate (decodeCNF w).length true ++ false ::
            paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, empty]
    have ne : (padDense w).isEmpty = false := by simp [hp]
    simp only [ne, Bool.false_eq_true, ↓reduceIte]
    rw [hp, parse_ok, bitDecode_bitEncode, decide_eq_true_eq]
    have ok := feasible_padded hn hm (decodeCNF_clause_length_le w)
    exact ⟨fun h ↦ ⟨good hm (by simp [width, hn]), ok.mpr h⟩, fun h ↦ ok.mp h.2⟩

/-- Dense CNF-SAT reduces to rectilinear Steiner tree on the specified bit encodings. -/
theorem denseSatDec_polyManyOneRed_rectilinearSteinerTreeDec :
    Cslib.Complexity.PolyManyOneRed denseSatDec rectilinearSteinerTreeDec :=
  ⟨reduceDense, reduceDense_poly, reduceDense_correct⟩

/-- **RECTILINEAR STEINER TREE is NP-complete.** Source: Garey and Johnson (1979), [ND13],
comment; Garey and Johnson (1977). -/
public theorem rectilinearSteinerTree_npComplete :
    rectilinearSteinerTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L rectilinearSteinerTreeDec :=
  Cslib.Complexity.NPComplete.mk rectilinearSteinerTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard
      denseSatDec_polyManyOneRed_rectilinearSteinerTreeDec)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
