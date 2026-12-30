/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic

/-!
# The hooked arrows and the box of the binary diamond

In the language of associative normal modal logic, with one binary diamond `∘`, this module
defines the two hooked arrows `φ ↪ ψ = ¬(φ ∘ ¬ψ)` and `ψ ↩ φ = ¬(¬ψ ∘ φ)` and the box
`□φ = (⊤ ↪ φ) ∧ ((φ ↩ ⊤) ∧ ([⊤ ↪ φ] ↩ ⊤))` built from them.

## Main definitions

* `AssociativeModalLogic.hookRight`: the right hooked arrow `φ ↪ ψ`.
* `AssociativeModalLogic.hookLeft`: the left hooked arrow `ψ ↩ φ`.
* `AssociativeModalLogic.box`: the box `□φ`.

## Implementation notes

The formulas are CSLib's modal propositions `AssociativeModalLogic.Formula`, built from
propositional variables by falsehood, negation, disjunction and the binary diamond
`AssociativeModalLogic.binaryDiamond`. The truth constant `⊤ = ¬⊥` and the conjunction
`φ ∧ ψ = ¬(¬φ ∨ ¬ψ)` are CSLib's `Cslib.Logic.Modal.Proposition.true` and
`Cslib.Logic.Modal.Proposition.and`. The box brackets its three conjuncts as the page does,
`(⊤ ↪ φ) ∧ ((φ ↩ ⊤) ∧ ([⊤ ↪ φ] ↩ ⊤))`, with the conjunction of the last two inside.

## References

* [S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal logics*
  (Section 2, Definition 2.1, p. 3; Section 4, Remark 4.2, p. 14) (not read;
  unverified)][knudstorp2026diamonds]
-/

@[expose] public section

namespace AssociativeModalLogic

universe u

open Cslib.Logic.Modal

variable {V : Type u}

/-- **The right hooked arrow.** Consider the formulas built from propositional variables in $V$
by falsehood $\bot$, negation $\neg$, disjunction $\vee$ and the binary diamond $\circ$. For
formulas $\varphi$ and $\psi$, the right hooked arrow is the formula

$$\varphi \hookrightarrow \psi = \neg(\varphi \circ \neg\psi).$$

Source: [S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics* (Section 2, Definition 2.1, p. 3; Section 4, Remark 4.2, p. 14)
(not read; unverified)][knudstorp2026diamonds]. -/
def hookRight (φ ψ : Formula V) : Formula V :=
  Proposition.not (binaryDiamond φ (Proposition.not ψ))

/-- **The left hooked arrow.** Consider the formulas built from propositional variables in $V$
by falsehood $\bot$, negation $\neg$, disjunction $\vee$ and the binary diamond $\circ$. For
formulas $\psi$ and $\varphi$, the left hooked arrow is the formula

$$\psi \hookleftarrow \varphi = \neg(\neg\psi \circ \varphi),$$

with $\psi$ as the first argument of `hookLeft` and $\varphi$ as the second.

Source: [S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics* (Section 2, Definition 2.1, p. 3; Section 4, Remark 4.2, p. 14)
(not read; unverified)][knudstorp2026diamonds]. -/
def hookLeft (ψ φ : Formula V) : Formula V :=
  Proposition.not (binaryDiamond (Proposition.not ψ) φ)

/-- **The box defined from the binary diamond.** Consider the formulas built from propositional
variables in $V$ by falsehood $\bot$, negation $\neg$, disjunction $\vee$ and the binary diamond
$\circ$, with the right and left hooked arrows
$\varphi \hookrightarrow \psi = \neg(\varphi \circ \neg\psi)$ and
$\psi \hookleftarrow \varphi = \neg(\neg\psi \circ \varphi)$. Write $\top = \neg\bot$ and
$\chi \wedge \theta = \neg(\neg\chi \vee \neg\theta)$. For a formula $\varphi$, the box is the
formula

$$\Box\varphi = (\top \hookrightarrow \varphi) \wedge
\big((\varphi \hookleftarrow \top) \wedge
([\top \hookrightarrow \varphi] \hookleftarrow \top)\big).$$

Source: [S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics* (Section 4, Remark 4.2, p. 14) (not read; unverified)][knudstorp2026diamonds]. -/
def box (φ : Formula V) : Formula V :=
  Proposition.and (hookRight Proposition.true φ)
    (Proposition.and (hookLeft φ Proposition.true)
      (hookLeft (hookRight Proposition.true φ) Proposition.true))

end AssociativeModalLogic
