/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic

/-!
# The Frobenius pairing for polynomials over a finite field

Over a finite field `F` of characteristic `p`, the pairing map sends two polynomials `A` and `B`
in `F[X]` to `X * A ^ p + B ^ p`, where the indeterminate `X` plays the role of `Z`. The finiteness
of `F` is carried as an argument the formula does not use.

## References

* [Jeroen Demeyer, *Recursively enumerable sets of polynomials over a finite field are
  Diophantine*][demeyer2007recursively] (Section 5, pairing map, p. 662) (not read; unverified)
-/

@[expose] public section

namespace Polynomial

/-- **Frobenius pairing for polynomials over a finite field.** Let $\mathbb F_q$ be a finite field
of characteristic $p$ and let $R = \mathbb F_q[Z]$, whose indeterminate $Z$ is `X`. The pairing
map $\delta : R^2 \to R$ sends $(A, B)$ to

$$\delta(A, B) = Z A^p + B^p.$$

Here $p$ is the characteristic of the field (`ringChar F`). The finiteness of the field is the
page's assumption; the formula does not use it.

Source: as defined on the repository page `frobenius-polynomial-pairing.md` in the folder
`undecidability-in-function-fields/` of `graph/roadmap/NumberTheory/function-fields/`, which
credits [Jeroen Demeyer, *Recursively enumerable sets of polynomials over a finite field are
Diophantine*][demeyer2007recursively] (Section 5, pairing map, p. 662) (not read; unverified). -/
noncomputable def frobeniusPairing {F : Type*} [Field F] [_hF : Finite F] (A B : F[X]) : F[X] :=
  X * A ^ ringChar F + B ^ ringChar F

end Polynomial
