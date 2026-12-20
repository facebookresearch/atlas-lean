/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MaximalCouplingFace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- One excess source letter feeds two deficient letters. Despite more than one
-- destination, exactly one coupling attains agreement probability 3/4.
example : let p : Fin 3 → ℝ := ![1/2, 1/4, 1/4]
    let q : Fin 3 → ℝ := ![1/4, 3/8, 3/8]
    ∃! c : Fin 3 → Fin 3 → ℝ, ((∀ i j, 0 ≤ c i j) ∧ (∀ i, ∑ j, c i j = p i) ∧
      (∀ j, ∑ i, c i j = q j)) ∧ ∑ i, c i i = 3/4 := by
  intro p q
  have h := (maximal_coupling_face p q (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; fin_cases i <;> norm_num [q]) (by norm_num [p,q,Fin.sum_univ_three])).2.2
  have z := h (Or.inl ⟨0, by intro i hi; fin_cases i <;> norm_num [p,q,min_def] at *⟩)
  have a : (∑ i, min (p i) (q i)) = 3/4 := by norm_num [p,q,Fin.sum_univ_three,min_def]
  simpa only [a] using z
