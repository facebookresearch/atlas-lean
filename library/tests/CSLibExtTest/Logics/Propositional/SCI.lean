/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.SCI

/-! # Tests for SCI denotations and truth -/

namespace Cslib.Logic.SCI

private def v : ℕ → Bool × Bool
  | 0 => (true, true)
  | _ => (true, false)

private def p : Formula := .var 0
private def q : Formula := .var 1

-- Both atoms are designated. Identity still sees the second bit.
example : twoBitModel.denote v (biconditional p q) = (true, false) := rfl

example : twoBitModel.denote v (ident p q) = (false, false) := rfl

example : twoBitModel.toNMatrix.outputs Connective.ident ![v 0, v 1] = {(false, false)} := rfl

-- The fixed expansion of conjunction can change the denotation even when
-- both arguments are the same formula.
example : twoBitModel.denote v (conj p p) = (true, false) := rfl

example : ¬ twoBitModel.Satisfies v (ident p (conj p p)) := by
  rw [twoBitModel.satisfies_ident]
  exact (by decide : (true, true) ≠ (true, false))

example : twoBitModel.toNMatrix.Entails ∅ (biconditional p (conj p p)) :=
  (valid_iff _).mp (valid_biconditional_conj_self p) _ twoBitModel

example : ¬ Valid.{0} (ident p (conj p p)) :=
  fun h ↦ valid_biconditional_not_ident.{0}.2 (h _ twoBitModel _)

example : ∃ (U : Type) (M : Model U) (w : Formula → U),
    M.toNMatrix.IsValuation w ∧ w (ident p q) ∈ M.toNMatrix.designated :=
  (satisfiable_iff _).mp satisfiable_ident_distinct_atoms

end Cslib.Logic.SCI
