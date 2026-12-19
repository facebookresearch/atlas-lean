/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.CNF.TruthTableSynthesis

/-! # Truth-table synthesis, including no-variable formulas -/

open Cslib.Logic.LegacyPL

example (v : ℕ → Bool) : (CNF.truthTableCNF (n := 0) fun _ => true).Satisfies v :=
  (CNF.truthTableCNF_satisfies _ v).2 rfl

example (v : ℕ → Bool) : ¬ (CNF.truthTableCNF (n := 0) fun _ => false).Satisfies v := by
  rw [CNF.truthTableCNF_satisfies]; decide

-- The second bit is ignored by this table, but every blocking clause still has full width.
example (c : CNFClause) (hc : c ∈ CNF.truthTableCNF fun x : Fin 2 → Bool => x 0) :
    c.length = 2 := (CNF.truthTableCNF_dimensions _).2.1 c hc

example (v : ℕ → Bool) : (CNF.truthTableCNF fun x : Fin 2 → Bool => xor (x 0) (x 1)).Satisfies v ↔
    v 0 ≠ v 1 := by
  rw [CNF.truthTableCNF_satisfies]
  change xor (v 0) (v 1) = true ↔ _
  cases v 0 <;> cases v 1 <;> decide

example (n : ℕ) : (CNF.truthTableCNF (n := n) fun _ => true).length = 0 := by
  simp [CNF.truthTableCNF]
