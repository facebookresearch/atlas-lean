/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.Polarity

/-!
# The finite-field twist

In degree $2m+1$ over the field of two elements, the $(m+1)$-fold Frobenius has square equal to
the Frobenius.
-/

@[expose] public section
namespace MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity

/-- **Odd-degree binary field.** For a natural number $m$, this is the field of order $2^{2m+1}$. -/
abbrev Fld (m : ℕ) := GaloisField 2 (2 * m + 1)

/-- **Odd-degree Frobenius twist.** On the field of order $2^{2m+1}$ this endomorphism sends $x$
to $x^{2^{m+1}}$. -/
noncomputable def twist (m : ℕ) : Fld m →+* Fld m := iterateFrobenius (Fld m) 2 (m + 1)

/-- **Square of the twist.** Two applications of the Frobenius twist on the field of order
$2^{2m+1}$ send each element to its square. -/
theorem twist_twist (m : ℕ) (a : Fld m) : twist m (twist m a) = a ^ 2 := by
  let instFieldFintype : Fintype (Fld m) := Fintype.ofFinite _
  have hc : Fintype.card (Fld m) = 2 ^ (2 * m + 1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 _ (by omega)
  change (a ^ 2 ^ (m + 1)) ^ 2 ^ (m + 1) = a ^ 2
  rw [← pow_mul, ← pow_add, show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega, pow_succ,
    ← hc, pow_mul, FiniteField.pow_card]

end MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity
