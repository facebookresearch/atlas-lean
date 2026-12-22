/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PresburgerQuantifierElimination

/-! # Eliminating the quantifier in the parity predicate -/

open FirstOrder FirstOrder.Language Cslib.Logic.PresburgerWanted
open Cslib.Logic.PresburgerQEWanted

private def parity : PresburgerLanguage.BoundedFormula Empty 1 :=
  let x : PresburgerLanguage.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y : PresburgerLanguage.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  (BoundedFormula.equal x (.func .add ![y, y])).ex

private theorem parity_iff (x : ℕ) : parity.Realize Empty.elim ![x] ↔ ∃ y : ℕ, x = y + y := by
  rw [parity, BoundedFormula.realize_ex]
  rfl

-- Both evaluations are of the same normal form returned for the existential formula.
example : ∃ p : PresburgerQF 1, p.Holds Empty.elim ![4] ∧ ¬p.Holds Empty.elim ![3] := by
  obtain ⟨p, hp⟩ := presburger_quantifier_elimination parity
  refine ⟨p, (hp _ _).2 ((parity_iff 4).2 ⟨2, rfl⟩), ?_⟩
  intro h
  obtain ⟨y, hy⟩ := (parity_iff 3).1 ((hp _ _).1 h)
  omega
