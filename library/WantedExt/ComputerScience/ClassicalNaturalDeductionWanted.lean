/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.CurryHowardSurjectivity

@[expose] public section

namespace WantedExt.ComputerScience.ClassicalNaturalDeductionWanted

open Cslib.Logic.LegacyPL
open Cslib.Languages.LambdaCalculus.Stlc

universe u

/-- **Classical natural deduction for implication and falsity.** Formulas are built from
propositional variables and $\bot$ using only implication; $\neg A$ abbreviates $(A \to \bot)$.
A context $\Gamma$ is a finite set of assumptions $x:A$ with distinct natural-number labels.
Write $\Gamma,x:A$ for the extension of $\Gamma$ by $x:A$ at a fresh label $x$.

The judgment $\Gamma \vdash_{\mathrm{cl}} A$ is the least relation closed under four rules:

* An assumption $(x:A) \in \Gamma$ gives $\Gamma \vdash_{\mathrm{cl}} A$.
* From $(\Gamma,x:A) \vdash_{\mathrm{cl}} B$, infer $\Gamma \vdash_{\mathrm{cl}} (A \to B)$.
* From $\Gamma \vdash_{\mathrm{cl}} (A \to B)$ and $\Gamma \vdash_{\mathrm{cl}} A$,
  infer $\Gamma \vdash_{\mathrm{cl}} B$.
* From $(\Gamma,k:\neg A) \vdash_{\mathrm{cl}} \bot$, infer $\Gamma \vdash_{\mathrm{cl}} A$,
  including when $A = \bot$.

An assumption need not be used. Discharging a label leaves all other assumptions in place,
including any with the same formula.

Sources: J. Espírito Santo, *A note on strong normalization in classical natural deduction*
(2016); H. Eades and A. Stump, *Hereditary Substitution for the λΔ-Calculus* (2013). -/
def_wanted classicalNaturalDeduction (Atom : Type u) :
    let Formula := { A : Proposition (WithBot Atom) // IsImpProp A }
    let Context := { Γ : Finset (Nat × Formula) //
      ∀ (x : Nat) (A B : Formula), (x, A) ∈ Γ → (x, B) ∈ Γ → A = B }
    let Extends := fun (Γ Δ : Context) (x : Nat) (A : Formula) =>
      (∀ B : Formula, (x, B) ∉ Γ.val) ∧
      (∀ p : Nat × Formula, p ∈ Δ.val ↔ p = (x, A) ∨ p ∈ Γ.val)
    let Closed := fun (R : Context → Formula → Prop) =>
      (∀ (Γ : Context) (x : Nat) (A : Formula),
        (x, A) ∈ Γ.val → R Γ A) ∧
      (∀ (Γ Δ : Context) (x : Nat) (A B C : Formula),
        C.val = Proposition.imp A.val B.val →
        Extends Γ Δ x A → R Δ B → R Γ C) ∧
      (∀ (Γ : Context) (A B C : Formula),
        C.val = Proposition.imp A.val B.val → R Γ C → R Γ A → R Γ B) ∧
      (∀ (Γ Δ : Context) (k : Nat) (A N Z : Formula),
        N.val = Proposition.neg A.val → Z.val = ⊥ →
        Extends Γ Δ k N → R Δ Z → R Γ A)
    { D : Context → Formula → Prop //
      Closed D ∧
      ∀ R : Context → Formula → Prop, Closed R →
        ∀ (Γ : Context) (A : Formula), D Γ A → R Γ A }

end WantedExt.ComputerScience.ClassicalNaturalDeductionWanted
