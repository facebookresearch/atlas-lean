/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.PDL.Basic
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Cslib
namespace PDL

/-- **Fischer–Ladner closure for PDL.** The Fischer–Ladner closure `FL(φ)` of a PDL formula `φ`
is the finite set of formulas computed by mutual recursion on formulas and programs, with an
auxiliary function `B(α, ψ)` breaking down the program at the head of `[α]ψ` without recursing
on the continuation `ψ`. The formula clauses are `FL(p) = {p}`, `FL(⊥) = {⊥}`,
`FL(φ → ψ) = {φ → ψ} ∪ FL(φ) ∪ FL(ψ)`, and `FL([α]ψ) = B(α, ψ) ∪ FL(ψ)`. Each program clause
includes `[α]ψ` plus, by outer constructor: atomic actions add nothing; choice adds
`B(β, ψ) ∪ B(γ, ψ)`; sequence adds `B(β, [γ]ψ) ∪ B(γ, ψ)`; iteration adds `B(β, [β*]ψ)`;
tests add `FL(θ)`. Every recursive call decreases the size of the first argument, counting
formula and program constructors together including tests; the continuation may grow.
Boolean and diamond abbreviations are expanded before applying the definition
(`Formula.dia` unfolds to core `imp`/`box`/`bot`). `DecidableEq` on formulas is required
to form finite sets (`Finset`). Source: D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*,
MIT Press, 2000, §6.1, pp. 191–192, clauses (a)–(i). -/
def_wanted fischerLadnerClosure {Atom Label : Type*} [DecidableEq (Formula Atom Label)] :
    { fl : Formula Atom Label → Finset (Formula Atom Label) //
      ∃ b : Program Atom Label → Formula Atom Label → Finset (Formula Atom Label),
        (∀ a : Atom, fl (.atom a) = {.atom a}) ∧
        (fl .bot = {.bot}) ∧
        (∀ φ ψ : Formula Atom Label, fl (.imp φ ψ) = {.imp φ ψ} ∪ fl φ ∪ fl ψ) ∧
        (∀ (α : Program Atom Label) (ψ : Formula Atom Label),
          fl (.box α ψ) = b α ψ ∪ fl ψ) ∧
        (∀ (a : Label) (ψ : Formula Atom Label),
          b (.atomic a) ψ = {.box (.atomic a) ψ}) ∧
        (∀ (β γ : Program Atom Label) (ψ : Formula Atom Label),
          b (.choice β γ) ψ = {.box (.choice β γ) ψ} ∪ b β ψ ∪ b γ ψ) ∧
        (∀ (β γ : Program Atom Label) (ψ : Formula Atom Label),
          b (.seq β γ) ψ = {.box (.seq β γ) ψ} ∪ b β (.box γ ψ) ∪ b γ ψ) ∧
        (∀ (β : Program Atom Label) (ψ : Formula Atom Label),
          b (.star β) ψ = {.box (.star β) ψ} ∪ b β (.box (.star β) ψ)) ∧
        (∀ (θ ψ : Formula Atom Label),
          b (.test θ) ψ = {.box (.test θ) ψ} ∪ fl θ) }

end PDL
end Cslib
