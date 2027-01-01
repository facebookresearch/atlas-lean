/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingDefs
import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Coordinates
import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Emit
import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingHardness.Flags
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to unit-length tree embedding in the grid

Pad the clauses of the decoded dense formula to a common width. Orient a
drawing so the dummy station's false arm points up. In each row, neither
leaf on an upper variable arm is extended exactly when that row contains
the literal selected by the arm. The dummy station supplies a gap below.
An empty dense formula gives a table with no rows.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense Comb

/-- Specialize `getD_paddedBits` to a variable and its polarity for a row
and variable in bounds, with every clause at most the padded width. -/
private theorem literal {n : ℕ} {φ : CNF} (hw : ∀ c ∈ φ, c.length ≤ n)
    {j i : ℕ} (hj : j < φ.length) (hi : i < n) (b : Bool) :
    (fromMask n φ.length (paddedBits n φ)).bit i b j = true ↔ φ[j][i]? = some (some b) := by
  change (paddedBits n φ).getD (j * (2 * n) + (2 * i + (!b).toNat)) false = true ↔ _
  cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false]
  · rw [getD_paddedBits hw hj (by omega)]
    simp [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
  · rw [getD_paddedBits hw hj (by omega)]
    simp

private theorem padded_sat {n : ℕ} {φ : CNF} (hw : ∀ c ∈ φ, c.length ≤ n) :
    (fromMask n φ.length (paddedBits n φ)).Sat ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨List.ofFn (fun i : Fin n => a i.val), ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨i, hi, he⟩ := ha j hj
    change i < n at hi
    exact ⟨i, a i, (literal hw hj hi _).mp he, by simp [hi]⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a.getD i false, ?_⟩
    intro j hj
    change j < φ.length at hj
    have hm := List.getElem_mem hj
    obtain ⟨i, b, hc, hb⟩ := ha φ[j] hm
    have hi : i < n := by
      apply lt_of_lt_of_le _ (hw _ hm)
      by_contra! h
      rw [List.getElem?_eq_none h] at hc
      contradiction
    exact ⟨i, hi, (literal hw hj hi _).mpr (by simpa [List.getD_eq_getElem?_getD, hb] using hc)⟩

private theorem mask_sat (w : List Bool) :
    (parse (padDense w)).Sat ↔ ∃ a, cnfSat (decodeCNF w) a := by
  by_cases he : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, he]
    rw [hp, he]
    exact ⟨fun _ => ⟨[], fun c hc => by simp at hc⟩,
      fun _ => ⟨fun _ => false, fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  · simp only [padDense, List.isEmpty_iff, he, ↓reduceIte, parse_fields]
    exact padded_sat (decodeCNF_clause_length_le w)

private theorem dense_reduction :
    PolyManyOneRed denseSatDec unitLengthTreeGridEmbeddingDec := by
  classical
  refine ⟨(fun z => bitEncode (parse z).tree) ∘ padDense, isPolyTime_padDense.comp poly_tree, ?_⟩
  intro w
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, denseSatDec, unitLengthTreeGridEmbeddingDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  rw [← mask_sat]
  exact ⟨fun hs => ⟨Table.wellFormed _, Table.sat_feasible hs⟩,
    fun ⟨_, hf⟩ => (Table.drawing _ hf).elim fun d => d.sat⟩

/-- **SAT reduces to UNIT-LENGTH TREE EMBEDDING IN THE GRID.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Bhatt and Cosmadakis (1987); de Sá, da Fonseca, Machado and
de Figueiredo (2011). -/
public theorem satDec_polyManyOneRed_unitLengthTreeGridEmbedding :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitLengthTreeGridEmbeddingDec :=
  Karp.satDec_polyManyOneRed_sat3Dec.trans
    ((Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard Karp.sat3Dec
      Karp.sat3Dec_npComplete.1).trans dense_reduction)

end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
