/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Siegel–Walfisz theorem and the prime number theorem: statements

* `SiegelWalfiszCharacterBound`: the Siegel–Walfisz theorem for Chebyshev's function twisted by a
  non-principal Dirichlet character of small modulus, with a power-of-logarithm saving;
* `PrimeNumberTheoremLogPowerError`: the prime number theorem for Chebyshev's function with a
  power-of-logarithm saving.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapters 18 and 22)][davenport1980multiplicative]
* [A. Walfisz, *Zur additiven Zahlentheorie. II*][walfisz1936additiven]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

/-- **Siegel–Walfisz bound for character sums of the von Mangoldt function.** For all real
numbers $A > 0$ and $B > 0$ there are real numbers $C > 0$ and $X_0$ such that for every real
$x \ge X_0$, every integer $q \ge 1$ with $q \le (\log x)^B$ and every non-principal Dirichlet
character $\chi$ modulo $q$,
$$\Bigl|\sum_{n \le x} \chi(n) \Lambda(n)\Bigr| \le \frac{C x}{(\log x)^A},$$
where $\Lambda$ is the von Mangoldt function.

Sources: [A. Walfisz, *Zur additiven Zahlentheorie. II*][walfisz1936additiven];
[H. Davenport, *Multiplicative Number Theory* (Chapter 22)][davenport1980multiplicative].

Source claims: the saving there is the stronger $\exp(-c \sqrt{\log x})$, with $c > 0$ depending
on $B$, in place of $(\log x)^{-A}$. -/
def SiegelWalfiszCharacterBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → χ ≠ 1 →
      ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        C * x / Real.log x ^ A

/-- **Prime number theorem with a power-of-logarithm error.** For every real number $A > 0$
there are real numbers $C > 0$ and $X_0$ such that every real $x \ge X_0$ satisfies
$$\Bigl|\sum_{n \le x} \Lambda(n) - x\Bigr| \le \frac{C x}{(\log x)^A},$$
where $\Lambda$ is the von Mangoldt function.

Source: [H. Davenport, *Multiplicative Number Theory* (Chapter 18)][davenport1980multiplicative].

Source claims: the saving there is the stronger $\exp(-c \sqrt{\log x})$ for some $c > 0$, in
place of $(\log x)^{-A}$. -/
def PrimeNumberTheoremLogPowerError : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt n - x| ≤
      C * x / Real.log x ^ A

end MathlibExt.NumberTheory.SiegelWalfisz
