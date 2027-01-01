/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.BussTermBounds

/-!
# Proof-level tests for Parikh bounding

In the ordered Peano signature and in Buss's language, the concrete formula $y=x+x$ has a
provable existential closure. Both tests use Parikh's theorem to obtain a term bound *inside*
the first-order proof calculus; neither supplies a term as the conclusion's witness.
-/

open FirstOrder Language Cslib.Logic.FOL Cslib.Logic.FOL.BoundedArithmetic

local notation "Lₐ" => ArithmeticLanguage.sum Language.order

/-- **A provable bound for doubling.** In $I\Delta_0$ there is a term $t(x)$ such that
$\forall x\,\exists y\le t(x)\,(y=x+x)$ has a first-order derivation. -/
public theorem CSLibExtTest.iDeltaZero_proves_doubling :
    let plus : (Lₐ).Functions 2 := .inl ArithmeticFunctions.add
    let x : (Lₐ).Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
    let φ : (Lₐ).BoundedFormula (Fin 1) 1 := &0 =' plus.apply₂ x x
    ∃ t, ProvesClosure Arithmetic.iDeltaZero (φ.existsLETerm t) := by
  intro plus x φ
  apply Arithmetic.parikh_iDeltaZero (.of_isQF (.of_isAtomic (.equal _ _)))
  apply provesClosure_iff_models.mpr
  apply Theory.models_formula_iff.mpr
  intro M a
  apply BoundedFormula.realize_ex.mpr
  refine ⟨Structure.funMap plus ![a 0, a 0], ?_⟩
  simp only [x, BoundedFormula.realize_bdEqual, Term.realize_functions_apply₂,
    Function.comp_apply,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **Doubling with polynomial induction.** For every $i\ge 0$ one term $t(x)$ bounds the
witness to $y=x+x$ provably in $S_2^i$. -/
public theorem CSLibExtTest.s2i_proves_doubling (i : ℕ) :
    let x : BussLanguage.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
    let φ : BussLanguage.BoundedFormula (Fin 1) 1 := &0 =' tAdd x x
    ∃ t, ProvesClosure (S2i i) (φ.existsLETerm t) := by
  intro x φ
  apply parikh_S2i i (.of_isQF (.of_isAtomic (.equal _ _)))
  apply provesClosure_iff_models.mpr
  apply Theory.models_formula_iff.mpr
  intro M a
  apply BoundedFormula.realize_ex.mpr
  let plus : BussLanguage.Functions 2 := BussFunctions.add
  let y := Structure.funMap (L := BussLanguage) plus ![a 0, a 0]
  refine ⟨y, ?_⟩
  exact (Term.realize_functions_apply₂ (L := BussLanguage) (f := plus) (t₁ := x) (t₂ := x)
    (v := Sum.elim a (Fin.snoc default y))).symm
