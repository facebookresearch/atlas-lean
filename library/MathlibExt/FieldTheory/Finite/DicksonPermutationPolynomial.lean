/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Dickson
public import MathlibExt.FieldTheory.Finite.PermutationPolynomial
import MathlibExt.FieldTheory.Finite.MonomialPermutationPolynomial

/-!
# Second-kind Dickson permutation polynomials at parameter zero
-/

namespace MetaMathlibExt

open Polynomial

/-- **Permutation by a second-kind Dickson polynomial at parameter zero.** Let $p$ be prime,
$m,n \ge 1$ be integers and $q = p^m$. The second-kind Dickson polynomial $E_n(X;0)$
induces a bijection on $\mathbb F_q$ if and only if $\gcd(n,q-1) = 1$. -/
public theorem isPermutationPolynomial_dickson_two_zero_iff_coprime {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 0 < n) :
    (dickson 2 (0 : GaloisField p m) n).IsPermutationPolynomial ↔ n.Coprime (p ^ m - 1) := by
  let := Fintype.ofFinite (GaloisField p m)
  rw [dickson_two_zero, isPermutationPolynomial_X_pow_iff_coprime hn, Fintype.card_eq_nat_card,
    GaloisField.card p m hm.ne']

end MetaMathlibExt
