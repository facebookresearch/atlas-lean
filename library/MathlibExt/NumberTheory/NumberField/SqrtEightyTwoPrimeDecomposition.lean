/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Small rational primes in the quadratic field of radicand 82

## References

* K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
  §2, Example 2.2, p. 1.
-/

namespace NumberField

open Module MetaMathlibExt

/-- **Small primes in $\mathbb Q(\sqrt{82})$.** In its ring of integers, $(2)$ is the square of
a prime ideal of norm $2$, and $(3)$ is the product of two distinct prime ideals of norm $3$.
The ideals $(5)$ and $(7)$ remain prime and have norms $25$ and $49$, respectively.

Source: K. Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf),
§2, Example 2.2, p. 1 (factorization table; the ideal norms are derived here). -/
public theorem primeDecomposition_sqrt_eightyTwo {K : Type*} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = 82) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧ Ideal.span {(2 : 𝓞 K)} = P ^ 2 ∧ P.absNorm = 2) ∧
    (∃ P Q : Ideal (𝓞 K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
      Ideal.span {(3 : 𝓞 K)} = P * Q ∧ P.absNorm = 3 ∧ Q.absNorm = 3) ∧
    (Ideal.span {(5 : 𝓞 K)}).IsPrime ∧ (Ideal.span {(5 : 𝓞 K)}).absNorm = 25 ∧
    (Ideal.span {(7 : 𝓞 K)}).IsPrime ∧ (Ideal.span {(7 : 𝓞 K)}).absNorm = 49 := by
  have sf : Squarefree (82 : ℤ) := Int.squarefree_natAbs.mp <|
    (Nat.squarefree_mul (by decide : (2 : ℕ).Coprime 41)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 41).squarefree⟩
  have hd := discr_eq_of_sq_eq hK (m := 82) (θ := θ) (by simpa using hθ) sf (by decide)
  norm_num at hd
  have sign₂ : kroneckerSym (discr K) 2 = 0 := by rw [hd, kroneckerSym_two]; rfl
  have sign₃ : kroneckerSym (discr K) 3 = 1 := by
    rw [hd, kroneckerSym_eq_jacobiSym_of_odd _ _ (by decide)]; norm_num
  have sign₅ : kroneckerSym (discr K) 5 = -1 := by
    rw [hd, kroneckerSym_eq_jacobiSym_of_odd _ _ (by decide)]; norm_num
  have sign₇ : kroneckerSym (discr K) 7 = -1 := by
    rw [hd, kroneckerSym_eq_jacobiSym_of_odd _ _ (by decide)]; norm_num
  obtain ⟨P, Q, hne, hp, hq, he, hnP, hnQ, -⟩ :=
    (primeDecomposition_kroneckerSym_discr hK Nat.prime_three).2.1 sign₃
  have h₅ := (primeDecomposition_kroneckerSym_discr hK (by decide : Nat.Prime 5)).2.2 sign₅
  have h₇ := (primeDecomposition_kroneckerSym_discr hK (by decide : Nat.Prime 7)).2.2 sign₇
  exact ⟨(primeDecomposition_kroneckerSym_discr hK Nat.prime_two).1 sign₂,
    ⟨P, Q, hne, hp, hq, he, hnP, hnQ⟩, h₅.1, h₅.2, h₇⟩

end NumberField
