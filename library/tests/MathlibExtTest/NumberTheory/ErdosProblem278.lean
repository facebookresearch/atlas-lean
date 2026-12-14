/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import MathlibExt.NumberTheory.ErdosProblem278

/-!
# Checking the minimum for moduli 2, 4, and 6

The minimum is 24 integers in a period of length 48. The residues `(0, 1, 1)` cover 40.
-/

open MathlibExt.NumberTheory.ErdosProblem278Wanted

private def moduli : Fin 3 → ℕ := ![2, 4, 6]

private def mixed (i : Fin 3) : Fin (moduli i) :=
  ⟨(![0, 1, 1] : Fin 3 → ℕ) i, by fin_cases i <;> decide⟩

private def tally (b : Fin 3 → ℕ) : ℕ :=
  ((Finset.range 48).filter fun x => ∃ i, Nat.ModEq (moduli i) x (b i)).card

private theorem count_eq_tally (a : (i : Fin 3) → Fin (moduli i)) :
    coveredCount 3 moduli a = tally (fun i => (a i).val) := by
  classical
  unfold coveredCount tally
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, show Finset.univ.prod moduli = 48 by decide]

example : (∀ a, 24 ≤ coveredCount 3 moduli a) ∧
    coveredCount 3 moduli (fun i => ⟨0, by fin_cases i <;> decide⟩) = 24 ∧
    coveredCount 3 moduli mixed = 40 := by
  have inc : StrictMono moduli := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨c, hc, hmin⟩ := conjecture_holds 3 moduli inc (by decide)
  have hc' : c = 0 ∨ c = 1 := by
    have h : c < 2 := hc 0
    omega
  have hcount : coveredCount 3 moduli (fun i => ⟨c, hc i⟩) = 24 := by
    rw [count_eq_tally]
    change tally (fun _ => c) = 24
    rcases hc' with rfl | rfl <;> decide
  exact ⟨fun a => hcount ▸ hmin a, by rw [count_eq_tally]; decide,
    by rw [count_eq_tally]; decide⟩
