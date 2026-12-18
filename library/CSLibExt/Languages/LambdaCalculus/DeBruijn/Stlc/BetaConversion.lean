/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.FullBeta
public import Mathlib.Logic.Relation

/-!
# β-conversion of intrinsically typed terms

Two intrinsically typed terms of the simply typed lambda calculus, of one type in one context, are
β-convertible when a finite chain of full beta steps, each taken forwards or backwards, joins them:
β-conversion is the equivalence closure of `FullBeta`. It differs from the beta-eta relations of
`CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.NbeConversion`, which also contract eta redexes.

## References

* [M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism* (§3.2,
  Definition 3.2.6(ii), p. 47) (not read; unverified)][sorensen1998curryhoward]
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.Stlc

universe u

/-- **β-conversion of typed terms.** Two intrinsically typed terms $t$ and $u$ of the simply typed
lambda calculus, of the same type $A$ in the same context $\Gamma$, are $\beta$-convertible,
written $t =_\beta u$, when the least equivalence relation on the terms of type $A$ in context
$\Gamma$ that contains full beta reduction $\to_\beta$ relates them. Equivalently, $=_\beta$ is the
least relation that contains $\to_\beta$ and is reflexive, symmetric and transitive.

Source: [M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism* (§3.2,
Definition 3.2.6(ii), p. 47; §1.2, Definition 1.2.2(ii), p. 6)
(not read; unverified)][sorensen1998curryhoward]. -/
abbrev BetaConv {Base : Type u} {Γ : List (Ty Base)} {A : Ty Base} :
    Tm Γ A → Tm Γ A → Prop :=
  Relation.EqvGen (@FullBeta Base Γ A)

end Cslib.Languages.LambdaCalculus.Stlc
