/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting commutation on the algebraic dual

Taking dual maps reverses the order of composition. On a projective module the linear functionals
separate points, so passing to the dual also reflects commutation.

## Main results

* `LinearMap.commute_dualMap_iff`: dual endomorphisms commute exactly when the original ones do.
-/

public section

namespace LinearMap

/-- **Commutation on the algebraic dual.** Let $S$ and $T$ be endomorphisms of a projective module
$M$ over a commutative semiring $R$. Their dual maps on $\operatorname{Hom}_R(M,R)$ commute if and
only if $S$ and $T$ commute on $M$. Here the dual of $S$ sends a functional $f$ to $f\circ S$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5E, Exercise 5, p. 180](https://linear.axler.net/LADR4e.pdf#page=194), for finite-dimensional
real or complex vector spaces. The extension to projective modules over commutative semirings,
without a finiteness assumption, is derived here. -/
theorem commute_dualMap_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] (S T : Module.End R M) :
    Commute S.dualMap T.dualMap ↔ Commute S T := by
  constructor
  · intro h
    refine LinearMap.ext fun x ↦ Module.eval_apply_injective R (LinearMap.ext fun f ↦ ?_)
    exact LinearMap.congr_fun (LinearMap.congr_fun h.symm.eq f) x
  · intro h
    exact congrArg LinearMap.dualMap h.symm.eq

end LinearMap
