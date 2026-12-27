/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Euler's factorization for two points on a diagonal conic -/

namespace MetaMathlibExt
open MvPolynomial

/-- **A known integral point gives a difference-of-squares factorization on a diagonal conic.**
Let $a,b,x,y,z$ be integers with $x^2+ay^2=bz^2$. For any further integral solution $(u,v,w)$,
$(bzw-xu-ayv)(bzw+xu+ayv)=a(yu-xv)^2$. Moreover, as an identity of integer polynomials in
indeterminates $U,V,W$, with $L=xU+ayV$, the difference $(bzW-L)(bzW+L)-a(yU-xV)^2$
equals $bz^2(bW^2-U^2-aV^2)$.

Source: F. Lemmermeyer, [*Elementary Number Theory*](http://www.fen.bilkent.edu.tr/~franz/nth06/nth.pdf),
§1.6, the computation preceding Theorem 1.21, p. 14 (Euler's trick); the polynomial identity is
that computation before the second point's equation is imposed. -/
public theorem euler_diagonal_conic_integral_factorization (a b x y z : ℤ)
    (h : x ^ 2 + a * y ^ 2 = b * z ^ 2) :
    let U : MvPolynomial (Fin 3) ℤ := X 0
    let V : MvPolynomial (Fin 3) ℤ := X 1
    let W : MvPolynomial (Fin 3) ℤ := X 2
    let L := C x * U + C (a * y) * V
    (C (b * z) * W - L) * (C (b * z) * W + L) - C a * (C y * U - C x * V) ^ 2 =
      C (b * z ^ 2) * (C b * W ^ 2 - U ^ 2 - C a * V ^ 2) ∧
    ∀ u v w : ℤ, u ^ 2 + a * v ^ 2 = b * w ^ 2 →
      (b * z * w - (x * u + a * y * v)) * (b * z * w + (x * u + a * y * v)) =
        a * (y * u - x * v) ^ 2 := by
  dsimp only
  constructor
  · have E := congrArg (C (σ := Fin 3)) h
    simp only [map_add,map_mul,map_pow] at E ⊢
    linear_combination -(X 0 ^ 2 + C a * X 1 ^ 2) * E
  · intro u v w H
    linear_combination -(u^2+a*v^2)*h-b*z^2*H

end MetaMathlibExt
