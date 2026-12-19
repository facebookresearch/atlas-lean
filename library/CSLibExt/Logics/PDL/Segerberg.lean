/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Basic
public import CSLibExt.Logics.Propositional.HeytingSemantics

/-!
# Segerberg's calculus for propositional dynamic logic

`SegerbergDerivable` is theoremhood, with no context of local hypotheses. Propositional
schemas use CSLib's propositional syntax. We test them for validity in the Boolean algebra
of propositions *before* substituting arbitrary PDL formulas for their variables.
-/

@[expose] public section

namespace Cslib.PDL

variable {Atom Label : Type*}

/-- **Conjunction in PDL.** The formula $φ ∧ ψ$ abbreviates $((φ → (ψ → ⊥)) → ⊥)$. -/
def Formula.conj (φ ψ : Formula Atom Label) : Formula Atom Label :=
  .imp (.imp φ (.imp ψ .bot)) .bot

/-- **Biconditional in PDL.** The formula $φ ↔ ψ$ abbreviates $(φ → ψ) ∧ (ψ → φ)$. -/
def Formula.biimp (φ ψ : Formula Atom Label) : Formula Atom Label :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- **Propositional substitution into PDL.** Replace each variable `x` by `σ x`, preserving
falsity and implication. Conjunction uses `Formula.conj`, and disjunction $φ ∨ ψ$ abbreviates
$(φ → ⊥) → ψ$. -/
def Formula.ofPropositional {Var : Type*} (σ : Var → Formula Atom Label) :
    Logic.PL.Proposition Var → Formula Atom Label
  | .atom x => σ x
  | .falsum => .bot
  | .and A B => .conj (ofPropositional σ A) (ofPropositional σ B)
  | .or A B => .imp (.imp (ofPropositional σ A) .bot) (ofPropositional σ B)
  | .imp A B => .imp (ofPropositional σ A) (ofPropositional σ B)

/-- **Segerberg derivability for PDL.** The theorems form the least set that is closed under
modus ponens (from $φ$ and $φ → ψ$ infer $ψ$) and generalization (from a theorem $φ$ infer
$[α]φ$ for any program $α$) and contains every substitution instance of a classical
propositional tautology as well as the following schemas for all programs $α, β$ and formulas
$φ, ψ$:

* $[α](φ → ψ) → ([α]φ → [α]ψ)$;
* $[α](φ ∧ ψ) ↔ ([α]φ ∧ [α]ψ)$;
* $[α ∪ β]φ ↔ ([α]φ ∧ [β]φ)$;
* $[α;β]φ ↔ [α][β]φ$;
* $[ψ?]φ ↔ (ψ → φ)$;
* $[α^*]φ ↔ (φ ∧ [α][α^*]φ)$;
* $(φ ∧ [α^*](φ → [α]φ)) → [α^*]φ$.

Source: [D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*
(Axiom System 5.5, pp. 173–174)][harel2000dynamic] (not read; unverified) -/
inductive SegerbergDerivable : Formula Atom Label → Prop where
  | tautology {Var : Type} (A : Logic.PL.Proposition Var) (σ : Var → Formula Atom Label)
      (h : ∀ v : Var → Prop, A.heytingEval v) :
      SegerbergDerivable (.ofPropositional σ A)
  | boxImp (α : Program Atom Label) (φ ψ : Formula Atom Label) :
      SegerbergDerivable (.imp (.box α (.imp φ ψ)) (.imp (.box α φ) (.box α ψ)))
  | boxConj (α : Program Atom Label) (φ ψ : Formula Atom Label) :
      SegerbergDerivable (.biimp (.box α (.conj φ ψ)) (.conj (.box α φ) (.box α ψ)))
  | boxChoice (α β : Program Atom Label) (φ : Formula Atom Label) :
      SegerbergDerivable (.biimp (.box (.choice α β) φ) (.conj (.box α φ) (.box β φ)))
  | boxSeq (α β : Program Atom Label) (φ : Formula Atom Label) :
      SegerbergDerivable (.biimp (.box (.seq α β) φ) (.box α (.box β φ)))
  | boxTest (ψ φ : Formula Atom Label) :
      SegerbergDerivable (.biimp (.box (.test ψ) φ) (.imp ψ φ))
  | starUnfold (α : Program Atom Label) (φ : Formula Atom Label) :
      SegerbergDerivable (.biimp (.box (.star α) φ) (.conj φ (.box α (.box (.star α) φ))))
  | starInduction (α : Program Atom Label) (φ : Formula Atom Label) :
      SegerbergDerivable (.imp (.conj φ (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ))
  | mp {φ ψ : Formula Atom Label} :
      SegerbergDerivable φ → SegerbergDerivable (.imp φ ψ) → SegerbergDerivable ψ
  | gen (α : Program Atom Label) {φ : Formula Atom Label} :
      SegerbergDerivable φ → SegerbergDerivable (.box α φ)

end Cslib.PDL
