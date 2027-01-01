/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFRelativization

@[expose] public section

set_option autoImplicit false

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

-- Membership between two variable slots in the current context.
local notation:50 x:51 " ∈ᵥ " y:51 =>
  Language.adj.boundedFormula₂ (Term.var x) (Term.var y)

/-- **Formulas with bounded quantifiers.** The $\Delta_0$ formulas of set theory form the
least family containing $\bot$, $x=y$, and $x\in y$, closed under implication and under
$\forall x\,(x\in y\to\varphi)$ and $\exists x\,(x\in y\land\varphi)$. In each quantifier
rule, $y$ is a variable from the context before $x$ is bound; it may be free or bound by
an enclosing quantifier. -/
inductive IsDeltaZero {α : Type*} : {m : ℕ} → Language.graph.BoundedFormula α m → Prop where
  /-- **Falsity.** $\bot$ is $\Delta_0$. -/
  | falsum {m : ℕ} : IsDeltaZero (.falsum : Language.graph.BoundedFormula α m)
  /-- **Equality.** For variables $x,y$, the formula $x=y$ is $\Delta_0$. -/
  | equal {m : ℕ} (x y : α ⊕ Fin m) :
      IsDeltaZero (BoundedFormula.equal (Term.var x) (Term.var y))
  /-- **Membership.** For variables $x,y$, the formula $x\in y$ is $\Delta_0$. -/
  | mem {m : ℕ} (x y : α ⊕ Fin m) : IsDeltaZero (x ∈ᵥ y)
  /-- **Implication.** If $\varphi$ and $\psi$ are $\Delta_0$, so is $\varphi\to\psi$. -/
  | imp {m : ℕ} {φ ψ : Language.graph.BoundedFormula α m} :
      IsDeltaZero φ → IsDeltaZero ψ → IsDeltaZero (φ.imp ψ)
  /-- **Bounded universal quantification.** If $\varphi$ is $\Delta_0$ and $y$ is a variable
  in the outer context, then $\forall x\,(x\in y\to\varphi)$ is $\Delta_0$. -/
  | allMem {m : ℕ} (y : α ⊕ Fin m) {φ : Language.graph.BoundedFormula α (m + 1)} :
      IsDeltaZero φ →
        IsDeltaZero (((Sum.inr (Fin.last m) ∈ᵥ Sum.map id Fin.castSucc y).imp φ).all)
  /-- **Bounded existential quantification.** If $\varphi$ is $\Delta_0$ and $y$ is a variable
  in the outer context, then $\exists x\,(x\in y\land\varphi)$ is $\Delta_0$. -/
  | exMem {m : ℕ} (y : α ⊕ Fin m) {φ : Language.graph.BoundedFormula α (m + 1)} :
      IsDeltaZero φ →
        IsDeltaZero (((Sum.inr (Fin.last m) ∈ᵥ Sum.map id Fin.castSucc y) ⊓ φ).ex)

end Cslib.Logic.FOL
