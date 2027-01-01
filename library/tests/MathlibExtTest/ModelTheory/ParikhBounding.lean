/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.BoundedInduction

/-!
# Doubling in ordinary bounded arithmetic

The single input is free and the witness is bound. In every presentation of the signature of
ordinary bounded arithmetic, apply the bounding theorem to the concrete equation $y=x+x$.
The premise is proved independently of the bounding theorem, by interpreting the addition term.
-/

open FirstOrder Language

/-- **Doubling in ordinary bounded arithmetic.** A single term bounds the witness $y=x+x$
for every input in every model of $I\Delta_0$. -/
public theorem MathlibExtTest.iDeltaZero_doubling {L : Language} [L.IsOrdered]
    (A : L.ArithmeticOperations) (hA : A.Exhaustive) :
    let x : L.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
    let φ : L.BoundedFormula (Fin 1) 1 := &0 =' A.add.apply₂ x x
    ∃ t : L.Term (Fin 1), A.iDeltaZero ⊨ᵇ φ.existsLETerm t := by
  intro x φ
  apply A.iDeltaZero_term_bound hA (.of_isQF (.of_isAtomic (.equal _ _)))
  apply Theory.models_formula_iff.mpr
  intro M a
  apply BoundedFormula.realize_ex.mpr
  refine ⟨Structure.funMap A.add ![a 0, a 0], ?_⟩
  simp only [x, BoundedFormula.realize_bdEqual, Term.realize_functions_apply₂,
    Function.comp_apply,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl
