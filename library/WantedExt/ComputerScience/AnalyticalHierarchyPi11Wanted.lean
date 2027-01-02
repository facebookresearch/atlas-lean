/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.AnalyticalHierarchy
public import Mathlib.Computability.Reduce

public section

namespace Cslib.Decidability

/-- **The first lightface analytical level and many-one completeness.** Specify four predicates
on sets of natural numbers, represented by their membership predicates. For effectively coded
objects the set is the set of codes.

* A set is in $\Pi^1_1$ exactly when membership of $n$ has the form $\forall f,\,\theta(n,f)$.
  The oracle formula $\theta$ has just the two indicated arguments and binds only numbers.
  The function $f$ ranges over all maps $\mathbb N \to \mathbb N$, computable or not.
* A set is in $\Sigma^1_1$ exactly when its complement is in $\Pi^1_1$, or equivalently when
  membership has the existential form $\exists f,\,\theta(n,f)$ with the same restrictions.
* A set is $\Pi^1_1$-hard exactly when every $\Pi^1_1$ set reduces to it by a total computable
  many-one map, not necessarily injective. Completeness requires both hardness and membership
  in $\Pi^1_1$.

Source: [D. Carral, L. Gerlach, L. Larroque and M. Thomazo, *Restricted Chase Termination:
You Want More than Fairness* (§2, p. 4, and Appendix A.1,
pp. 17–19)][carral2025restricted] (not read; unverified). -/
def_wanted analyticalPi11ManyOne :
    { classes : ((ℕ → Prop) → Prop) × ((ℕ → Prop) → Prop) ×
        ((ℕ → Prop) → Prop) × ((ℕ → Prop) → Prop) //
      let pi := classes.1
      let sigma := classes.2.1
      let hard := classes.2.2.1
      let complete := classes.2.2.2
      (∀ A, pi A ↔ ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
        ∀ n, A n ↔ ∀ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n)) ∧
      (∀ A, sigma A ↔ pi (fun n => ¬ A n)) ∧
      (∀ A, sigma A ↔ ∃ θ : AnalyticalFormula 1 1, θ.functionPrefix = [] ∧
        ∀ n, A n ↔ ∃ f : ℕ → ℕ, θ.Realize (fun _ => f) (fun _ => n)) ∧
      (∀ B, hard B ↔ ∀ A, pi A → ManyOneReducible A B) ∧
      (∀ B, complete B ↔ hard B ∧ pi B) }

end Cslib.Decidability
