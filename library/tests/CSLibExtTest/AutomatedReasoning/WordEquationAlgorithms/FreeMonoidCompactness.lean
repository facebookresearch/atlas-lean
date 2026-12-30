/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.FreeMonoidCompactness

/-!
# Tests for the compactness property of free monoids

The empty alphabet, an infinite alphabet and no unknowns are allowed. With infinitely many unknowns
the property fails.
-/

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

-- The empty alphabet, an infinite alphabet, and no unknowns.
example : HasCompactness Empty (Fin 3) := (freeMonoid_compactness Empty (Fin 3)).1
example : HasCompactness ℕ (Fin 3) := (freeMonoid_compactness ℕ (Fin 3)).1
example : HasCompactness Bool Empty := (freeMonoid_compactness Bool Empty).1

-- Independent systems over two letters are finite, so their maximal size is not infinite.
example (n : ℕ) : independentSize Bool (Fin n) false ≠ ⊤ := fun h => by
  have hle := (freeMonoid_compactness Bool (Fin n)).2.2.2
  rw [h, top_le_iff] at hle
  exact WithTop.coe_ne_top hle

-- The equation which says that the `n`-th unknown is sent to the empty word.
private def erase (n : ℕ) : Equation ℕ := .ofWords [n] []

private theorem erase_satisfiedBy (n : ℕ) (σ : ℕ → List Bool) :
    (erase n).SatisfiedBy σ ↔ σ n = [] := by
  simp [erase]

private theorem erase_injective : Function.Injective erase := fun m n h => by
  simpa [erase, Equation.ofWords] using h

-- Finitely many unknowns are needed: these equations are independent and infinitely many.
example : ¬ HasCompactness Bool ℕ := by
  intro h
  have hind : Independent Bool (Set.range erase) := by
    refine (independent_iff_witness Bool _).2 ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨fun m => if m = n then [true] else [], ?_, by simp [erase_satisfiedBy]⟩
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    have hmn : m ≠ n := fun h => hm (by rw [h]; rfl)
    simp [erase_satisfiedBy, hmn]
  exact Set.infinite_range_of_injective erase_injective (hind.finite_of_compactness h)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
