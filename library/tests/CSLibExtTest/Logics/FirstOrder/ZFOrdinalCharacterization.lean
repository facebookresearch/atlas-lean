/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ZFOrdinalCharacterization
import Mathlib.ModelTheory.Bundled

/-! # Test the bound variables in the ZF characterization of ordinals -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

-- Decode the sentence by soundness. The second ordinal predicate must refer to `y`, not `x`.
example (N : ZFTheory.ModelType.{0, 0, 0}) (x : N) :
    isVonNeumannOrdinal.Realize ![x] ↔
      (∀ y : N, y ∈ₛ x → ∀ z : N, z ∈ₛ y → z ∈ₛ x) ∧
      (∀ y : N, y ∈ₛ x → isVonNeumannOrdinal.Realize ![y]) := by
  have h := zfTheory_provable_ordinal_iff_transitive_and_forall_mem_ordinal.models N
    (fun _ ↦ x) default
  change Formula.Realize _ _ at h
  rw [Formula.realize_relabel, Formula.Realize, BoundedFormula.realize_all] at h
  specialize h x
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr,
    BoundedFormula.realize_relabel, Formula.boundedFormula_realize_eq_realize,
    realize_isVonNeumannOrdinal, Function.comp_apply, Fin.castAdd_zero,
    Subsingleton.elim (default : Fin 0 → N) ![], Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h ⊢
  exact h

end Cslib.Logic.FOL
