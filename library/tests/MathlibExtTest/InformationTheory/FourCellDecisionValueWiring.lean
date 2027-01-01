/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourCellDecisionValueWiring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open InformationTheory Set

-- These wirings both help at equal costs, yet their yes/no signatures separate elsewhere.
example : let h := fun x y t : ℝ => (x-t*y)*(1-x-t*(1-y))<0
    (h (3/10) (9/20) 1 ∧ h (2/5) (7/20) 1) ∧
      ¬∀ t>0,h (3/10) (9/20) t ↔ h (2/5) (7/20) t := by
  intro h; refine ⟨by norm_num [h],?_⟩
  let p : Fin 4 → ℝ := ![1/10,1/5,3/10,2/5]; let q : Fin 4 → ℝ := ![1/4,1/5,1/10,9/20]
  have law := four_cell_decision_value_wiring p q (by intro i; fin_cases i <;> norm_num [p,q])
    (by norm_num [p,q]) (by intro i j ne; fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | norm_num [p,q])
  intro same; have bad := law.mp (by convert same using 2; norm_num [p,q,h])
  norm_num [p,q] at bad
