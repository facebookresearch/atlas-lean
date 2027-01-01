/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCutDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Realisation
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Geometry
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Emitter

/-!
# SAT reduces to planar MATCHING CUT

Each clause occupies a strip with four possible positions for the cut. The two bits of
its position record a variable value and a clause flag. A square exchanges adjacent
positions, but does not admit two simultaneous cuts on the input side. The strips can
therefore test forbidden pairs of positions by bringing them to a common border.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT
open MatchingCut DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction

private abbrev Word := List Bool

open Strips.Emit (lamp emit emit_eq emit_poly)

private def Lights (m n : ℕ) (bits : Word) : Prop :=
  ∃ a : ℕ → Bool, ∀ i < m, ∃ j < n, lamp n bits i j (a j) = true

private theorem lamp_padded {φ : CNF} {n i j : ℕ} (hc : ∀ c ∈ φ, c.length ≤ n)
    (hi : i < φ.length) (hj : j < n) (b : Bool) :
    lamp n (paddedBits n φ) i j b = true ↔ φ[i][j]? = some (some b) := by
  unfold lamp
  rw [getD_paddedBits hc hi (by split <;> omega)]
  cases b <;> simp [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]

private theorem lights_padded {φ : CNF} {n : ℕ} (hc : ∀ c ∈ φ, c.length ≤ n) :
    Lights φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(List.range n).map a, ?_⟩
    intro c h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j, hj, h⟩ := ha i hi
    exact ⟨j, a j, (lamp_padded hc hi hj _).mp h, by simp [hj]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    have hm := List.getElem_mem hi
    obtain ⟨j, b, hb, he⟩ := ha _ hm
    have hj := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hb).choose (hc _ hm)
    refine ⟨j, hj, (lamp_padded hc hi hj _).mpr ?_⟩
    simpa [List.getD_eq_getElem?_getD, he] using hb

private def board (m n : ℕ) (bits : Word) : MatchingCutInstance :=
  Strips.boardGraph m (Strips.program (lamp n bits) n)

private theorem board_wellFormed (m n : ℕ) (bits : Word) :
    WellFormed (board m n bits) := ⟨Strips.canonical_wf _ _, Strips.boardGraph_planar _ _⟩

private theorem board_feasible {m : ℕ} (hm : 0 < m) (n : ℕ) (bits : Word) :
    MatchingCutFeasible (board m n bits) ↔ Lights m n bits :=
  (Strips.boardGraph_feasible hm _).trans (Strips.run_program _ _ _)
private theorem emit_nil : planarMatchingCutDec (emit []) = true := by
  classical
  have hl : Lights 1 1 [true] := by
    refine ⟨fun _ => true, fun i hi => ⟨0, by decide, ?_⟩⟩
    obtain rfl : i = 0 := by omega
    rfl
  rw [show emit [] = bitEncode (board 1 1 [true]) from rfl, planarMatchingCutDec,
    bitDecode_bitEncode]
  exact decide_eq_true ⟨board_wellFormed _ _ _, (board_feasible (by decide : 0 < 1) _ _).mpr hl⟩

private theorem denseReduction : PolyManyOneRed denseSatDec planarMatchingCutDec := by
  classical
  refine ⟨emit ∘ padDense, isPolyTime_padDense.comp emit_poly, fun w => ?_⟩
  rw [Function.comp_apply, Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : decodeCNF w = []
  · rw [show padDense w = [] by simp [padDense, h], emit_nil, h]
    exact ⟨fun _ => rfl, fun _ => ⟨[], by simp [cnfSat]⟩⟩
  obtain ⟨hm, _⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
  rw [← lights_padded (decodeCNF_clause_length_le w)]
  simp only [padDense, List.isEmpty_iff, h, ↓reduceIte, emit_eq,
    planarMatchingCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun hs => ⟨board_wellFormed _ _ _, (board_feasible hm _ _).mpr hs⟩,
    fun hs => (board_feasible hm _ _).mp hs.2⟩

/-- **SAT reduces to MATCHING CUT on planar graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bonsma (2009). -/
public theorem satDec_polyManyOneRed_planarMatchingCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarMatchingCutDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    cook_levin_SAT_np_complete.1).trans denseReduction

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut
