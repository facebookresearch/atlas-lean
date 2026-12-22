/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.AssociativeModalLogic
public import Mathlib.Computability.Partrec
public import Mathlib.Order.Bounds.Defs
public import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast
public import CSLibExt.Logic.AssociativeNormalModalLogicIsAssociativeNormalIff
public import CSLibExt.Logic.AssociativeNormalModalLogicPowersetUnionFrameIsAssociative
public import CSLibExt.Logic.AssociativeNormalModalLogicLogicDecidableIff

/-!
# Associative normal modal logic

Effective translations between formulas and equations, and the powerset-union logic, for the
existing binary-diamond language and Boolean semigroups. Syntactic normality, the algebraic
semantics in Boolean semigroups and the algebraic completeness theorem `mem_iff_varietyValid` are in
`CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast`. The powerset-union frame and its
associativity `powersetUnionFrame_isAssociative` are in
`CSLibExt.Logic.AssociativeNormalModalLogicPowersetUnionFrameIsAssociative`. Equations, codes,
decidability on codes and `logicDecidable_iff` are in
`CSLibExt.Logic.AssociativeNormalModalLogicLogicDecidableIff`.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

open Cslib.Logic.Modal (Proposition)

/-- **Formula to equation.** Translate a formula to the equation asserting that its value is top. -/
def formulaToEquation (φ : Formula ℕ) : Equation := (φ, .not .false)

/-- **Equation to formula.** Translate an equation to the bi-implication of its two terms. -/
def equationToFormula (e : Equation) : Formula ℕ := Proposition.iff e.1 e.2

/-- **Effective equivalence of a logic and its equational theory.** Computable translations
on codes between formulas and equations preserve validity in both directions. -/
def EffectiveEquivalence (L : Set (Formula ℕ)) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    (∀ φ, f (formulaCode φ) = equationCode (formulaToEquation φ)) ∧
    (∀ e, g (equationCode e) = formulaCode (equationToFormula e)) ∧
    (∀ φ, φ ∈ L ↔ EquationalTheory L (formulaToEquation φ)) ∧
    (∀ e, EquationalTheory L e ↔ equationToFormula e ∈ L)

/-- **The logic of the powerset-union frame.** The formulas valid on the powerset-union
frame. -/
def powersetUnionLogic : Set (Formula ℕ) :=
  {φ | φ.valid (Cslib.Logic.Modal.modelsOfFrame powersetUnionFrame)}

/-- **Effective translation between a logic and its equational theory.** For an associative
normal modal logic `L`, the translations `φ ↦ (φ ≈ ⊤)` and `(s ≈ t) ↦ (s ↔ t)` are computable
on codes and preserve validity in both directions: `φ ∈ L` exactly when `φ ≈ ⊤` holds in `V_L`,
and `s ≈ t` holds in `V_L` exactly when `s ↔ t ∈ L`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Proposition 2.3, numbered as in
https://arxiv.org/abs/2506.16366v2. -/
theorem_wanted effectiveEquivalence_of_isAssociativeNormal (L : Set (Formula ℕ))
    (hL : IsAssociativeNormal L) : EffectiveEquivalence L

end AssociativeModalLogic.Wanted
