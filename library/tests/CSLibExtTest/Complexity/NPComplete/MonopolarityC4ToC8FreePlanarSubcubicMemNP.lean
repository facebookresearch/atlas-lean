/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubicMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.PlanarSubcubic
import Mathlib.Tactic.FinCases

/-! # Tests for monopolarity on planar subcubic graphs without short induced cycles -/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic

open BitstringEncoding ComplexityTheory SimpleGraph

-- The empty graph admits the empty partition, even though the auxiliary languages require
-- positive numbers of colors and cliques. An incomplete frame admits no bounded witness.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x, monopolarityC4ToC8FreePlanarSubcubicDec x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((0, []) : MonopolarityInstance)).length ∧
      R (bitEncode ((0, []) : MonopolarityInstance), w)) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ R ([true], w) := by
  obtain ⟨p, R, hR, h⟩ := monopolarityC4ToC8FreePlanarSubcubic_mem_NP
  refine ⟨p, R, hR, h, (h _).mp ?_, ?_⟩
  · simp only [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨⟨by simp, .inl (by simp), fun v => Fin.elim0 v, ?_⟩,
      ∅, fun {v} => Fin.elim0 v, fun v => Fin.elim0 v.val⟩
    rintro k hk _ ⟨f⟩
    exact Fin.elim0 (f ⟨0, by omega⟩)
  · intro hw
    have hn : bitDecode (α := MonopolarityInstance) [true] = none := rfl
    simpa [monopolarityC4ToC8FreePlanarSubcubicDec, hn] using (h [true]).mpr hw

-- A square violates the first of the five induced-cycle exclusions.
example : monopolarityC4ToC8FreePlanarSubcubicDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)]) : MonopolarityInstance)) = false := by
  simp only [monopolarityC4ToC8FreePlanarSubcubicDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  apply hw.2.2.2 4 le_rfl (by decide)
  refine ⟨⟨Function.Embedding.refl (Fin 4), fun {a b} => ?_⟩⟩
  simp only [Function.Embedding.refl_apply, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

-- The degree-three test must exclude the four-leaf star even though the drawing allows it.
open Classical in
example : ∃ L : DecisionProblem, L ∈ NP ∧
    (∀ x (i : GraphColoring.GraphColoringInstance), bitDecode x = some i →
      GraphColoring.WellFormed i → (L x = true ↔ (GraphColoring.Graph i).IsPlanar ∧
        ∀ v, (GraphColoring.Graph i).degree v ≤ 3)) ∧
    L (bitEncode ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 4) : GraphColoring.GraphColoringInstance)) =
      false := by
  classical
  let i : GraphColoring.GraphColoringInstance := (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 4)
  obtain ⟨L, hL, h⟩ := GraphColoring.exists_mem_NP_planar_subcubic
  refine ⟨L, hL, h, Bool.eq_false_iff.mpr fun hl => ?_⟩
  have hd := ((h _ i (bitDecode_bitEncode i) (by unfold GraphColoring.WellFormed i; decide)).mp
    hl).2 0
  have he : (GraphColoring.Graph i).neighborFinset 0 = {1, 2, 3, 4} := by
    ext a
    rw [mem_neighborFinset, GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    fin_cases a <;> decide
  rw [degree, he] at hd
  exact absurd hd (by decide)

end MetaMathlibExt.Complexity.NPComplete.MonopolarityC4ToC8FreePlanarSubcubic
