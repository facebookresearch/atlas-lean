/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Invariant kernels and ranges of polynomials in an operator

An operator commuting with $S$ also commutes with every polynomial in $S$, hence preserves the
kernel and range of that polynomial operator.

## Main results

* `Commute.ker_range_aeval_mem_invtSubmodule`: invariance of both submodules for every polynomial.
-/

public section

open Module Polynomial

namespace Commute

/-- **Invariant kernel and range of a polynomial in a commuting operator.** Suppose $S$ and $T$
are commuting endomorphisms of a module over a commutative semiring $R$. For each $p\in R[X]$,
$T$ maps the kernel of $p(S)$ into itself and maps the range of $p(S)$ into itself.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5E, Exercise 3(a)–(b), p. 180](https://linear.axler.net/LADR4e.pdf#page=194), for real or
complex vector spaces. The extension to modules over commutative semirings is derived here. -/
theorem ker_range_aeval_mem_invtSubmodule {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {S T : End R M} (h : Commute S T) (p : R[X]) :
    (aeval S p).ker ∈ T.invtSubmodule ∧ (aeval S p).range ∈ T.invtSubmodule := by
  have hc : Commute T (aeval S p) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R S) h.symm
  have heq (x : M) : aeval S p (T x) = T (aeval S p x) := LinearMap.congr_fun hc.symm.eq x
  constructor
  · intro x hx
    exact LinearMap.mem_ker.mpr ((heq x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero]))
  · rintro _ ⟨x, rfl⟩
    exact ⟨T x, heq x⟩

end Commute
