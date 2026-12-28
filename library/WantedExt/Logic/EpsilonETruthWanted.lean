/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Logic.EpsilonETruthWanted

open FirstOrder FirstOrder.Language MeasureTheory

universe u v w z

/-- **εE-truth in a probability structure.** For a first-order language $\mathcal L$ with
countable signature, an $\mathcal L$-structure $\mathcal M$ on a measurable space $M$,
a probability measure $\mathcal D$ on $M$, and $0 \leq \epsilon \leq 1$, the relation
$(\mathcal M,\mathcal D) \models_\epsilon \phi$ is specified for formulas with assignments
of their free and currently bound variables to elements of $M$. The bounds $0 \le \varepsilon \le 1$
are the source's setting; the specification does not use them.

Falsity is false and its negation is true. Atoms have ordinary first-order truth values.
Conjunction and disjunction mean “and” and “or”; $\exists x\,\phi$ means that some
$a \in M$ satisfies $\phi(a)$; and $\forall x\,\phi$ means that its satisfying set is
measurable and has
$\mathcal D$-measure at least $1-\epsilon$.

Atomic negation complements atomic truth. Compound negation obeys De Morgan's laws,
double-negation elimination, and the dualities $\neg\exists x\,\phi = \forall x\,\neg\phi$
and $\neg\forall x\,\phi = \exists x\,\neg\phi$. Implication is evaluated as
$\neg\phi \vee \psi$, its negation as $\phi \wedge \neg\psi$, and equivalence as
$(\phi \to \psi) \wedge (\psi \to \phi)$.

Source: G. Yang, *Computabilities of validity and satisfiability in probability logics
over finite and countable models*, arXiv:1410.3059v2, Section 1.1.2, p. 5, and
Definition 2.1.1, pp. 6–7, https://arxiv.org/abs/1410.3059v2. -/
def_wanted epsilonETruth (L : Language.{u, v}) [Countable L.Symbols]
    (M : Type w) [L.Structure M] [MeasurableSpace M]
    (D : Measure M) [IsProbabilityMeasure D]
    (ε : ℝ) (_hε₀ : 0 ≤ ε) (_hε₁ : ε ≤ 1) (α : Type z) :
    { truth : ∀ n : ℕ, L.BoundedFormula α n → (α → M) → (Fin n → M) → Prop //
      ∀ (n : ℕ) (v : α → M) (xs : Fin n → M),
        (truth n .falsum v xs ↔ False) ∧
        (truth n (.falsum : L.BoundedFormula α n).not v xs ↔ True) ∧
        (∀ φ : L.BoundedFormula α n, φ.IsAtomic →
          (truth n φ v xs ↔ φ.Realize v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ ⊓ ψ) v xs ↔ truth n φ v xs ∧ truth n ψ v xs) ∧
          (truth n (φ ⊔ ψ) v xs ↔ truth n φ v xs ∨ truth n ψ v xs)) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          truth n φ.ex v xs ↔ ∃ a : M, truth (n + 1) φ v (Fin.snoc xs a)) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          truth n φ.all v xs ↔
            MeasurableSet {a : M | truth (n + 1) φ v (Fin.snoc xs a)} ∧
            ENNReal.ofReal (1 - ε) ≤ D {a : M | truth (n + 1) φ v (Fin.snoc xs a)}) ∧
        (∀ φ : L.BoundedFormula α n, φ.IsAtomic →
          (truth n φ.not v xs ↔ ¬ truth n φ v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ ⊓ ψ).not v xs ↔ truth n (φ.not ⊔ ψ.not) v xs) ∧
          (truth n (φ ⊔ ψ).not v xs ↔ truth n (φ.not ⊓ ψ.not) v xs)) ∧
        (∀ φ : L.BoundedFormula α n,
          truth n φ.not.not v xs ↔ truth n φ v xs) ∧
        (∀ φ : L.BoundedFormula α (n + 1),
          (truth n φ.ex.not v xs ↔ truth n φ.not.all v xs) ∧
          (truth n φ.all.not v xs ↔ truth n φ.not.ex v xs)) ∧
        (∀ φ ψ : L.BoundedFormula α n,
          (truth n (φ.imp ψ) v xs ↔ truth n φ.not v xs ∨ truth n ψ v xs) ∧
          (truth n (φ.imp ψ).not v xs ↔ truth n (φ ⊓ ψ.not) v xs) ∧
          (truth n (φ.iff ψ) v xs ↔ truth n (φ.imp ψ ⊓ ψ.imp φ) v xs)) }

end WantedExt.Logic.EpsilonETruthWanted
