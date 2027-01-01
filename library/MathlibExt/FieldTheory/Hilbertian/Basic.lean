/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Hilbertian fields in terms of bivariate polynomials

The outer variable is the polynomial variable and the inner variable is the parameter.
No separability condition is imposed on the polynomial.
-/

namespace MathlibExt

/-- A field `k` is Hilbertian here if every irreducible polynomial in `k[t][X]` of positive
`X`-degree specializes to an irreducible polynomial in `k[X]` at infinitely many `t` in `k`.
This condition tests all such polynomials, including inseparable ones. -/
@[expose] public def Hilbertian (k : Type*) [Field k] : Prop :=
  ∀ P : Polynomial (Polynomial k), Irreducible P → 0 < P.natDegree →
    {c : k | Irreducible (P.map (Polynomial.evalRingHom c))}.Infinite

end MathlibExt
