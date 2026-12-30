/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Two-absorbing ideals

An ideal $I$ of a commutative ring is two-absorbing when it is nonzero and proper and a product
$abc$ of three elements lies in $I$ only if one of the products $ab$, $ac$ and $bc$ does
(`Ideal.IsTwoAbsorbing`).

## References

* [A. Badawi, *On 2-absorbing ideals of commutative rings* (pp. 417–418)
  (not read; unverified)][badawi2007absorbing]
-/

@[expose] public section

set_option autoImplicit false

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Two-absorbing ideal.** Let $R$ be a commutative ring with identity. An ideal $I$ of $R$ is
*two-absorbing* if $I \ne 0$, $I \ne R$, and for all $a, b, c \in R$, $abc \in I$ implies
$ab \in I$, $ac \in I$ or $bc \in I$. The definition does not assume $1 \ne 0$: on a ring with
$1 \ne 0$ it is the notion just stated, and on the zero ring, where $0 = R$, no ideal is
two-absorbing.

Source: [A. Badawi, *On 2-absorbing ideals of commutative rings* (pp. 417–418)
(not read; unverified)][badawi2007absorbing]. -/
structure IsTwoAbsorbing (I : Ideal R) : Prop where
  /-- A two-absorbing ideal is nonzero. -/
  ne_bot : I ≠ ⊥
  /-- A two-absorbing ideal is proper. -/
  ne_top : I ≠ ⊤
  /-- A triple product in the ideal has one of its three pairwise products in the ideal. -/
  mul_mem_or_mul_mem_or_mul_mem :
    ∀ a b c : R, a * b * c ∈ I → a * b ∈ I ∨ a * c ∈ I ∨ b * c ∈ I

end Ideal
