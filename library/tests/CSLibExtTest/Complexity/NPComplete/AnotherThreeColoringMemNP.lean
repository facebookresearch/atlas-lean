/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AnotherThreeColoringMemNP
import Mathlib.Logic.Equiv.Basic

/-!
# Certificates and color renamings for ANOTHER 3-COLORING
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.AnotherThreeColoring

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧ ∀ i : AnotherThreeColoringInstance,
      (WellFormed i ∧ AnotherThreeColoringFeasible i) ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ v (bitEncode i, w) = true := by
  obtain ⟨p, v, hv, h⟩ := anotherThreeColoring_mem_NP
  refine ⟨p, v, hv, fun i => ?_⟩
  simpa [anotherThreeColoringDec, bitDecode_bitEncode] using h (bitEncode i)

-- On one vertex every change of color can be made by a single swap.
example : anotherThreeColoringDec (bitEncode ((1, [], [0]) : AnotherThreeColoringInstance)) =
    false := by
  have hn : ¬ AnotherThreeColoringFeasible (1, [], [0]) := by
    rintro ⟨f, h⟩
    apply h
    refine ⟨Equiv.swap 0 (f 0), fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv]
    exact (Equiv.swap_apply_left _ _).symm
  simp [anotherThreeColoringDec, bitDecode_bitEncode, hn]

-- Two isolated vertices with the same given color can instead receive distinct colors.
example : anotherThreeColoringDec (bitEncode ((2, [], [0, 0]) : AnotherThreeColoringInstance)) =
    true := by
  simp only [anotherThreeColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  have empty : ∀ u v, ¬ (Graph (2, [], [0, 0])).Adj u v := by
    intro u v h
    simpa using h.2
  refine ⟨⟨by simp, rfl, by simp, fun u v h => (empty u v h).elim⟩,
    SimpleGraph.Coloring.mk (fun v => Fin.ofNat 3 v.val) (fun {u v} h => (empty u v h).elim), ?_⟩
  rintro ⟨σ, h⟩
  have h₀ : (0 : Fin 3) = σ 0 := h 0
  have h₁ : (1 : Fin 3) = σ 0 := h 1
  exact zero_ne_one (h₀.trans h₁.symm)
