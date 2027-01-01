/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Syntax

@[expose] public section

namespace WantedExt.Logic.HilbertCalculusOneVariableIdentityWanted

open FirstOrder FirstOrder.Language

universe u v

/-- **Box-implication signature.** The first-order language with a single unary operation symbol
$\Box$ and a single binary operation symbol $\to$, and no other operation or relation symbols.
Adjoining it to a signature supplies the fresh modal and implication connectives. -/
public def boxImp : Language.{0, 0} :=
  ⟨fun n => match n with | 1 => Unit | 2 => Unit | _ => Empty, fun _ => Empty⟩

/-- **Hilbert calculus attached to a one-variable identity.** Fix a finite algebraic signature
$\Sigma$ with operation symbols of finite arity, a finite set $\Phi$ of identities between
$\Sigma$-terms, and one-variable $\Sigma$-terms $\alpha(x)$ and $\beta(x)$. Let $V$ be the class of
nonempty $\Sigma$-algebras validating $\Phi$. Adjoin a fresh unary $\Box$ and a fresh binary $\to$;
formulas are terms over the expanded signature on a countably infinite variable set. The logic
$L(\alpha,\beta)$ is the least consequence relation closed under assumption and the following
Hilbert rule schemata under simultaneous substitution: $x\to x$; modus ponens; congruence $f(\bar
x)\to f(\bar y)$ from $x_i\to y_i$ and $y_i\to x_i$ for every operation symbol $f$; $x\vdash\Box
x\to x$, $x\vdash x\to\Box x$, and $\Box x\to x,x\to\Box x\vdash x$; $\varepsilon\to\delta$ and
$\delta\to\varepsilon$ for each $\varepsilon\approx\delta$ in $\Phi$; and
$\alpha(\psi)\to\beta(\psi)\vdash\psi$ for the five patterns $x\to(y\to x)$, $(x\to(y\to
z))\to((x\to y)\to(x\to z))$, $x\to(x\to\Box x)$, $x\to(\Box x\to x)$, $(\Box x\to x)\to((x\to\Box
x)\to x)$ and, for each operation symbol $f$, the pattern prepending $x_i\to y_i,y_i\to x_i$ as
right-associated antecedents to $f(\bar x)\to f(\bar y)$ (for nullary $f$ the pattern is $f\to f$).
Consequence is derivability by finitely many rule instances.

Source: Tommaso Moraschini, "A computational glimpse at the Leibniz and Frege hierarchies", Annals
of Pure and Applied Logic 169(1):1–20 (2018), doi:10.1016/j.apal.2017.07.003; arXiv:1908.00922v1,
Definition 5.1, p. 16. -/
public def_wanted hilbertCalculusOneVariableIdentity (S : Language.{u, v})
    (hAlg : S.IsAlgebraic) (hFin : Finite S.Symbols)
    (Φ : Set (S.Term ℕ × S.Term ℕ)) (hΦ : Φ.Finite) (α β : S.Term (Fin 1)) :
    { L : Set ((S.sum boxImp).Term ℕ) → ((S.sum boxImp).Term ℕ) → Prop //
      let F := (S.sum boxImp).Term ℕ;
      let imp : F → F → F := fun a b => Functions.apply₂ (Sum.inr ()) a b;
      let box : F → F := fun a => Functions.apply₁ (Sum.inr ()) a;
      let insert : S.Term (Fin 1) → F → F :=
        fun t ψ => ((LHom.sumInl : S →ᴸ S.sum boxImp).onTerm t).subst (fun _ => ψ);
      let eval : S.Term ℕ → (ℕ → F) → F :=
        fun t σ => ((LHom.sumInl : S →ᴸ S.sum boxImp).onTerm t).subst σ;
      let patF : ∀ {n : ℕ}, (S.sum boxImp).Functions n → (Fin n → F) → (Fin n → F) → F :=
        fun {n} f φ ψ =>
          let base := imp (Term.func f φ) (Term.func f ψ);
          let antes : List F :=
            (List.finRange n).flatMap (fun i => [imp (φ i) (ψ i), imp (ψ i) (φ i)]);
          antes.foldr imp base;
      let Closed : (Set F → F → Prop) → Prop := fun L' =>
        (∀ Γ (φ : F), φ ∈ Γ → L' Γ φ) ∧
        (∀ Γ (φ : F), L' Γ (imp φ φ)) ∧
        (∀ Γ (φ ψ : F), L' Γ φ → L' Γ (imp φ ψ) → L' Γ ψ) ∧
        (∀ Γ {n : ℕ} (f : (S.sum boxImp).Functions n) (φ ψ : Fin n → F),
          (∀ i, L' Γ (imp (φ i) (ψ i)) ∧ L' Γ (imp (ψ i) (φ i))) →
          L' Γ (imp (Term.func f φ) (Term.func f ψ))) ∧
        (∀ Γ (φ : F), L' Γ φ → L' Γ (imp (box φ) φ)) ∧
        (∀ Γ (φ : F), L' Γ φ → L' Γ (imp φ (box φ))) ∧
        (∀ Γ (φ : F), L' Γ (imp (box φ) φ) → L' Γ (imp φ (box φ)) → L' Γ φ) ∧
        (∀ Γ (ε δ : S.Term ℕ), (ε, δ) ∈ Φ → ∀ σ : ℕ → F,
          L' Γ (imp (eval ε σ) (eval δ σ))) ∧
        (∀ Γ (ε δ : S.Term ℕ), (ε, δ) ∈ Φ → ∀ σ : ℕ → F,
          L' Γ (imp (eval δ σ) (eval ε σ))) ∧
        (∀ Γ (φ χ : F),
          let ψ1 := imp φ (imp χ φ);
          L' Γ (imp (insert α ψ1) (insert β ψ1)) → L' Γ ψ1) ∧
        (∀ Γ (φ χ θ : F),
          let ψ2 := imp (imp φ (imp χ θ)) (imp (imp φ χ) (imp φ θ));
          L' Γ (imp (insert α ψ2) (insert β ψ2)) → L' Γ ψ2) ∧
        (∀ Γ (φ : F),
          let ψ3 := imp φ (imp φ (box φ));
          L' Γ (imp (insert α ψ3) (insert β ψ3)) → L' Γ ψ3) ∧
        (∀ Γ (φ : F),
          let ψ4 := imp φ (imp (box φ) φ);
          L' Γ (imp (insert α ψ4) (insert β ψ4)) → L' Γ ψ4) ∧
        (∀ Γ (φ : F),
          let ψ5 := imp (imp (box φ) φ) (imp (imp φ (box φ)) φ);
          L' Γ (imp (insert α ψ5) (insert β ψ5)) → L' Γ ψ5) ∧
        (∀ Γ {n : ℕ} (f : (S.sum boxImp).Functions n) (φ ψ : Fin n → F),
          let ψf := patF f φ ψ;
          L' Γ (imp (insert α ψf) (insert β ψf)) → L' Γ ψf);
      Closed L ∧ ∀ L', Closed L' → ∀ Γ φ, L Γ φ → L' Γ φ }

end WantedExt.Logic.HilbertCalculusOneVariableIdentityWanted
