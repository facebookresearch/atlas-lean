/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.AnalyticalHierarchy

/-!
# Kleene's finite-prefix normal form for lightface $\Pi^1_1$ sets
-/

namespace WantedExt.TheoryOfComputation.KleenePiOneOneNormalFormWanted

open Cslib.Decidability

/-- **Kleene's normal form.** A predicate $A$ on the natural numbers is lightface $\Pi^1_1$
in the function-oracle hierarchy exactly when a single computable relation $R$ on a number
and a finite list of natural numbers has the following property. For every $x$, $A(x)$ holds
if and only if every total function $f : \mathbb N \to \mathbb N$, computable or not, has a
prefix $[f(0),\ldots,f(n-1)]$ accepted by $R$ together with $x$. The length $n$ may be zero,
giving the empty list. The decision procedure for $R$ uses the pair and list encodings, with
no oracle or set parameter.

Source: W. Dean and A. Naibo, *Recursive Functions*, Stanford Encyclopedia of Philosophy,
Spring 2025 archive, §3.6.2, Proposition 3.11; Y. N. Moschovakis, *Hyperarithmetical Sets*,
in E. G. Omodeo and A. Policriti (eds.), *Martin Davis on Computability, Computational Logic,
and Mathematical Foundations*, Springer, 2017, pp. 187–208. Author's 9 November 2016 version,
Theorem 3D.2 (finite-sequence form; the additional monotonicity conclusion is not required). -/
public theorem_wanted isAnalyticalPi_one_iff_forall_exists_prefix (A : ℕ → Prop) :
    IsAnalyticalPi 1 A ↔ ∃ R : ℕ × List ℕ → Prop, ComputablePred R ∧
      ∀ x : ℕ, A x ↔ ∀ f : ℕ → ℕ, ∃ n : ℕ, R (x, List.ofFn fun i : Fin n => f i.val)

end WantedExt.TheoryOfComputation.KleenePiOneOneNormalFormWanted
