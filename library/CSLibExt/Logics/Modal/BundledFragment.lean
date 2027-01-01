/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Quantified
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# The bundled fragment of first-order modal logic

The formulas of the bundled fragment B-FOML, in which every quantifier is immediately followed by a
modality. They use named variables; `BundledFormula.toQuantified` reads them in the first-order
modal language of `Cslib.Modal.Quantified`.

## Main definitions

* `BundledFormula`: the formulas of the fragment.
* `BundledFormula.allDia`, `BundledFormula.exDia`: the dual bundles.
* `BundledFormula.freeVars`, `BundledFormula.IsSentence`: free variables and sentences.
* `BundledFormula.toQuantified`: the formula of the full language.

The abbreviations `⊥`, `⊤`, `φ ⊔ ψ` (disjunction) and `φ ⇨ ψ` (implication) are given by instances.

## References

* A. Padmanabha, R. Ramanujam and Y. Wang, *Bundled fragments of first-order modal logic:
  (un)decidability*, FSTTCS 2018, LIPIcs 122, 43:1–43:20, doi:10.4230/LIPIcs.FSTTCS.2018.43
  (Section 2, Definition 1).
-/

@[expose] public section

namespace Cslib.Modal.Quantified

/-- **Formulas of the bundled fragment B-FOML of first-order modal logic.** The variables are the
natural numbers, and there are countably many predicate letters of each arity, numbered by the
natural numbers as in `Formula`. The vocabulary has no equality, no constants and no function
symbols. The bundled fragment, in which every quantifier is followed by a modality, has the formulas
$$\varphi ::= P(x_1 \cdots x_n) \mid \neg\varphi \mid (\varphi \wedge \varphi) \mid
\exists x \Box \varphi \mid \forall x \Box \varphi,$$
where $x, x_1, \dots, x_n$ are variables and $P$ is a predicate letter of arity $n$. There is no
quantifier or modality outside the two bundles.

The symbols $\bot$, $\top$, $\vee$ and $\to$ are abbreviations, the dual bundles
$\forall x \Diamond$ and $\exists x \Diamond$ are `BundledFormula.allDia` and
`BundledFormula.exDia`, the free variables are `BundledFormula.freeVars`, and a sentence
(`BundledFormula.IsSentence`) has none.

Source: A. Padmanabha, R. Ramanujam and Y. Wang, *Bundled fragments of first-order modal logic:
(un)decidability*, FSTTCS 2018, LIPIcs 122, 43:1–43:20, doi:10.4230/LIPIcs.FSTTCS.2018.43 (the
abstract, p. 43:1, and Section 2, Definition 1, p. 43:4). -/
inductive BundledFormula : Type
  /-- The atomic formula `P(x₁ ⋯ xₙ)`, for a predicate letter of arity `n`. -/
  | atom {arity : ℕ} (letter : ℕ) (args : Fin arity → ℕ) : BundledFormula
  /-- Negation. -/
  | neg : BundledFormula → BundledFormula
  /-- Conjunction. -/
  | conj : BundledFormula → BundledFormula → BundledFormula
  /-- The bundle `∃x□`. -/
  | exBox (x : ℕ) : BundledFormula → BundledFormula
  /-- The bundle `∀x□`. -/
  | allBox (x : ℕ) : BundledFormula → BundledFormula

namespace BundledFormula

/-- The dual bundle `∀x◇φ`, defined as `¬∃x□¬φ`. -/
def allDia (x : ℕ) (φ : BundledFormula) : BundledFormula := .neg (.exBox x (.neg φ))

/-- The dual bundle `∃x◇φ`, defined as `¬∀x□¬φ`. -/
def exDia (x : ℕ) (φ : BundledFormula) : BundledFormula := .neg (.allBox x (.neg φ))

/-- Falsity `⊥` is defined as `φ ∧ ¬φ` for the sentence `φ = ∀x₀□P₀(x₀)`, so it has no free
variables. -/
instance instBot : Bot BundledFormula :=
  ⟨let φ : BundledFormula := .allBox 0 (.atom 0 fun _ : Fin 1 => 0); .conj φ (.neg φ)⟩

/-- Truth `⊤` is defined as `¬⊥`. -/
instance instTop : Top BundledFormula := ⟨.neg ⊥⟩

/-- Disjunction `φ ⊔ ψ` is defined as `¬(¬φ ∧ ¬ψ)`. -/
instance instMax : Max BundledFormula := ⟨fun φ ψ => .neg (.conj (.neg φ) (.neg ψ))⟩

/-- Implication `φ ⇨ ψ` is defined as `¬(φ ∧ ¬ψ)`. -/
instance instHImp : HImp BundledFormula := ⟨fun φ ψ => .neg (.conj φ (.neg ψ))⟩

/-- The set of free variables of a bundled formula. The variables of an atomic formula are free, and
`∃x□` and `∀x□` bind `x`: they remove `x`, and no other variable, from the free variables. -/
def freeVars : BundledFormula → Finset ℕ
  | .atom _ args => Finset.univ.image args
  | .neg φ => φ.freeVars
  | .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exBox x φ | .allBox x φ => φ.freeVars.erase x

/-- A bundled formula is a sentence if it has no free variables. -/
def IsSentence (φ : BundledFormula) : Prop := φ.freeVars = ∅

/-- The formula of the first-order modal language that a bundled formula denotes, for an assignment
`c` of slots to its free variables. The bundles `∃x□φ` and `∀x□φ` become a quantifier applied to
`□φ`, whose variable `x` takes the newest slot `0`. A sentence needs no slots. -/
def toQuantified : (φ : BundledFormula) → {n : ℕ} → (φ.freeVars → Fin n) → Formula n
  | .atom p args, _, c =>
    .atom p fun i => c ⟨args i, Finset.mem_image_of_mem args (Finset.mem_univ i)⟩
  | .neg φ, _, c => .neg (φ.toQuantified c)
  | .conj φ ψ, _, c =>
    .conj (φ.toQuantified fun x => c ⟨x, Finset.mem_union_left _ x.2⟩)
      (ψ.toQuantified fun x => c ⟨x, Finset.mem_union_right _ x.2⟩)
  | .exBox x φ, _, c => .ex (.box (φ.toQuantified fun y =>
      if h : y.1 = x then 0 else (c ⟨y, Finset.mem_erase.2 ⟨h, y.2⟩⟩).succ))
  | .allBox x φ, _, c => .all (.box (φ.toQuantified fun y =>
      if h : y.1 = x then 0 else (c ⟨y, Finset.mem_erase.2 ⟨h, y.2⟩⟩).succ))

end BundledFormula

end Cslib.Modal.Quantified
