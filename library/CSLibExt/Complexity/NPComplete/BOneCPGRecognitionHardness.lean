/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs

import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Completeness
import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Emission
import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Soundness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to B₁-CPG GRAPH RECOGNITION

This module proves `satDec_polyManyOneRed_bOneCPGRecognition`: SAT has a polynomial-time many-one
reduction to B₁-CPG GRAPH RECOGNITION. The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction (paddedBits getD_paddedBits)
open DominatingSetPartialGrid.PadDense (padDense isPolyTime_padDense decodeCNF_clause_length_le)
open Reduction

/- Outline. SAT reduces to satisfiability of dense CNF formulas, that is, of matrices with a row for
each clause and an entry for each of the `2 * n` literals. The graph consists of cells arranged like
this matrix, with a column for each clause and a row for each literal; further cells close the
columns and join the two rows of each variable (`BOneCPGRecognition.Construction`).

Each path has two ends, and at a common point of two paths one of them ends, so the ends are a
budget for the edges. The anchors and cliques of a tile use up so many ends that its ports spend an
end on only one of the two horizontal neighbours, and on both vertical neighbours only if the
literal belongs to the clause and no end goes east (`tile_ports` in `BOneCPGRecognition.Soundness`).
So each column has a tile whose literal belongs to the clause and that spends no end on its eastern
neighbour. The tiles to its right pass this on to the last column, where it can happen in only one
of the two rows of a variable, and this row gives the value of the variable. Conversely, a
satisfying assignment selects drawings of the cells that fit together
(`BOneCPGRecognition.Completeness`). -/

/- The graph of a formula whose clauses have at most `n` slots is a `B₁`-CPG graph exactly when the
formula is satisfiable. -/
private theorem feasible_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n)
    {bit : ℕ → ℕ → Bool}
    (hbit : ∀ i c, bit i c = (paddedBits n φ).getD (i * (2 * n) + c) false) :
    BOneCPGRecognitionFeasible (cellInstance φ.length n bit) ↔ ∃ a, cnfSat φ a := by
  have key : ∀ i (hi : i < φ.length) c, c < 2 * n →
      (bit i c = true ↔ (φ[i])[c / 2]? = some (some (decide (c % 2 = 0)))) := by
    intro i hi c hc
    rw [hbit]
    exact getD_paddedBits hφ hi hc
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_choice_of_feasible h
    refine ⟨(List.range n).map v, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨k, hk, hb, hl⟩ := hv i hi
    refine ⟨k / 2, decide (k % 2 = 0), (key i hi k hk).mp hb, ?_⟩
    have hk' : k / 2 < n := by omega
    rw [List.getElem?_map, List.getElem?_range hk', Option.map_some, Option.some.injEq]
    unfold litTrue at hl
    split_ifs at hl with h2 <;> simpa [h2] using hl
  · rintro ⟨a, ha⟩
    have hex : ∀ i, ∃ k, i < φ.length → k < 2 * n ∧ bit i k = true ∧
        litTrue (fun j => a.getD j false) k = true := by
      intro i
      by_cases hi : i < φ.length
      · obtain ⟨j, b, h1, h2⟩ := ha _ (List.getElem_mem hi)
        have hj : j < n := by
          have h3 := hφ _ (List.getElem_mem hi)
          have h4 := (List.getElem?_eq_some_iff.mp h1).1
          omega
        refine ⟨2 * j + (if b then 0 else 1), fun _ => ?_⟩
        have e1 : (2 * j + (if b then 0 else 1)) / 2 = j := by split_ifs <;> omega
        have e2 : decide ((2 * j + (if b then 0 else 1)) % 2 = 0) = b := by cases b <;> simp
        have e3 : 2 * j + (if b then 0 else 1) < 2 * n := by split_ifs <;> omega
        refine ⟨e3, (key i hi _ e3).mpr (by rw [e1, e2, h1]), ?_⟩
        have h5 : a.getD j false = b := by rw [List.getD_eq_getElem?_getD, h2]; rfl
        simp only [litTrue, e1, h5]
        cases b <;> simp
      · exact ⟨0, fun h => absurd h hi⟩
    choose ch hch using hex
    exact feasible_of_choice (fun j => a.getD j false) ch fun i hi => hch i hi

/- The padded form of a dense formula lists its variables, clauses and incidence bits. -/
private theorem exists_padded (w : List Bool) : ∃ n, (∀ c ∈ decodeCNF w, c.length ≤ n) ∧
    numVars (padDense w) = n ∧ numClauses (padDense w) = (decodeCNF w).length ∧
    ∀ i c, inputBit (padDense w) i c =
      (paddedBits n (decodeCNF w)).getD (i * (2 * n) + c) false := by
  by_cases hφ : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, hφ]
    rw [hp, hφ]
    exact ⟨0, by simp, rfl, rfl, fun i c => by rw [inputBit_eq]; rfl⟩
  · have hp : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++ false ::
          paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, hφ]
    have h1 : numVars (padDense w) = w.length / 2 := by
      rw [hp, numVars, leadOnes_eq, List.length_replicate]
    refine ⟨w.length / 2, decodeCNF_clause_length_le w, h1, ?_, fun i c => ?_⟩
    · rw [hp, numClauses, afterZero_eq, leadOnes_eq, List.length_replicate]
    · rw [inputBit_eq, h1, hp, afterZero_eq, afterZero_eq]

/- The reduction from dense CNF satisfiability. -/
private def reduceDense (w : List Bool) : List Bool := writeInstance (padDense w)

private theorem reduceDense_correct (w : List Bool) :
    denseSatDec w = bOneCPGRecognitionDec (reduceDense w) := by
  classical
  obtain ⟨n, h1, h2, h3, h4⟩ := exists_padded w
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, bOneCPGRecognitionDec, reduceDense, writeInstance, bitDecode_bitEncode,
    decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  rw [h2, h3, ← feasible_iff h1 h4]
  exact ⟨fun h => ⟨wellFormed_instance, h⟩, fun h => h.2⟩

private theorem denseSatDec_polyManyOneRed_bOneCPGRecognition :
    PolyManyOneRed denseSatDec bOneCPGRecognitionDec :=
  ⟨reduceDense, isPolyTime_padDense.comp polyWriteInstance, reduceDense_correct⟩

/-- **SAT reduces to `B₁`-CPG GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Champseix, Galby, Munaro and Ries (2021), Theorem 9; ISGCI,
class `gc_1338`. -/
public theorem satDec_polyManyOneRed_bOneCPGRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bOneCPGRecognitionDec :=
  (CookLevin.Hardness.denseSatDec_npHard Cslib.CookLevin.satDec
    SatVerifier.Machine.satDec_mem_NP).trans denseSatDec_polyManyOneRed_bOneCPGRecognition

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
