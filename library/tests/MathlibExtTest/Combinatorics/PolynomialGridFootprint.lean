/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PolynomialGridFootprint
import Mathlib.Tactic

/-!
# Rectangular equality and a nonleading support monomial

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.1, Lemma 2.4, p. 14, concerns uniform sampling on a common grid.
The unequal-axis equality example and the counterexample to an arbitrary support choice are ours.
-/

open Finset MvPolynomial MathlibExt.PolynomialGridFootprint

namespace MathlibExtTest.PolynomialGridFootprint

/-- **A supported monomial cannot replace the leading monomial.** Over the integers take
$(X_0-1)(X_1-1)(X_1-2)$ on $\{0,1,2\}×\{0,1,2,3\}$. Its leading exponent $(1,2)$ gives
exactly four nonzeros. The constant coefficient is nonzero too, but the footprint expression
using the zero exponent would demand twelve nonzeros.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.5, Problem 2.1, pp. 40–41, asks for a total-degree theorem.
This example verifies why leading status matters for the stronger rectangular product bound. -/
public theorem nonleading :
    let S : Fin 2 → Finset ℤ := ![{0, 1, 2}, {0, 1, 2, 3}]
    let T : Fin 2 → Finset ℤ := ![{1}, {1, 2}]
    let p := factors T
    lead p = ![1, 2] ∧ (hits p S).card = 4 ∧ p.coeff 0 = -2 ∧
      (hits p S).card < ∏ i, ((S i).card - (0 : Fin 2 →₀ ℕ) i) := by
  intro S T p
  have hs : ∀ i, T i ⊆ S i := by decide
  have hcount : (hits p S).card = 4 := (factors_hits S T hs).2.trans (by decide)
  refine ⟨funext fun i ↦ ((factors_lead T).2 i).trans ?_, hcount, ?_, ?_⟩
  · fin_cases i <;> decide
  · rw [← constantCoeff_eq]; simpa [p, factors, Fin.prod_univ_two, T, map_sub] using
      (map_ofNat (constantCoeff : MvPolynomial (Fin 2) ℤ →+* ℤ) 2)
  · rw [hcount]; decide

end MathlibExtTest.PolynomialGridFootprint
