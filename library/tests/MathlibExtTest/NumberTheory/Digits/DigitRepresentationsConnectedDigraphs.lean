/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # Digit expansions, connected components and nonempty walks -/

namespace MathlibExtTest.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs

open MetaMathlibExt

-- Reading the two digits 1,1 in base −2 gives −1 rather than 3.
example : Relation.TransGen (ecsdAdj (fun _ ↦ (-2 : ℤ)) ![0, 1]) 0 (-1) := by
  have h : ecsdAdj (fun _ ↦ (-2 : ℤ)) ![0, 1] 0 1 := ⟨1, by decide⟩
  exact (Relation.TransGen.single h).tail ⟨1, by decide⟩

-- In positive base two, zero is on a cycle but −1 has no expansion using 0 and 1.
example : ¬ ∀ x y : ℤ, Relation.EqvGen (ecsdAdj (fun _ ↦ (2 : ℤ)) ![0, 1]) x y := by
  intro conn
  have residues (n : ℤ) : ∃! i : Fin 2, (2 : ℤ) ∣ n - (![0, 1] : Fin 2 → ℤ) i := by
    by_cases he : 2 ∣ n
    · refine ⟨0, by simpa using he, ?_⟩
      intro j hj
      fin_cases j <;> simp_all
      omega
    · refine ⟨1, by change 2 ∣ n - 1; omega, ?_⟩
      intro j hj
      fin_cases j <;> simp_all
      omega
  have cycle : Relation.TransGen (ecsdAdj (fun _ ↦ (2 : ℤ)) ![0, 1]) 0 0 :=
    .single ⟨0, by decide⟩
  obtain ⟨k, b, hb, hs⟩ := (ecsd_digit_representation_iff 2 (by decide) 2 (by decide)
    ![0, 1] residues).mpr ⟨conn, cycle⟩ (-1)
  have hn : 0 ≤ ∑ j ∈ Finset.range (k + 1), b j * 2 ^ j := by
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨i, hi⟩ := hb j (by have := Finset.mem_range.mp hj; omega)
    apply mul_nonneg _ (by positivity)
    rw [hi]
    fin_cases i <;> decide
  omega

end MathlibExtTest.NumberTheory.Digits.DigitRepresentationsConnectedDigraphs
