/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Characteristic polynomial at the driving exponent

For $n \ge 1$ and real or complex constants $c_0, \dots, c_{n-1}$, the monic scalar equation
$x^{(n)} + \sum_{j=0}^{n-1} c_j x^{(j)} = g$ in real time $t$ has the characteristic polynomial
$P(z) = z^n + \sum_{j=0}^{n-1} c_j z^j$, and $P(D)x$ denotes the left side, where $D = d/dt$. For
a driving term $p(t) e^{\beta t}$ with $\beta \in \mathbb{C}$, the multiplicity at the exponent
$\beta$ is the integer $a$ with $P(z) = (z - \beta)^a R(z)$ and $R(\beta) \ne 0$; it is $0$ exactly
when $P(\beta) \ne 0$.

## Main definitions

* `MathlibExt.Analysis.ODE.DrivingExponent.charPolynomial`: the characteristic polynomial $P$.
* `MathlibExt.Analysis.ODE.DrivingExponent.charOperator`: the left side $P(D)x$.
* `MathlibExt.Analysis.ODE.DrivingExponent.drivingMultiplicity`: the multiplicity $a$ at $\beta$.

## Main statements

* `MathlibExt.Analysis.ODE.DrivingExponent.exists_eq_pow_mul_iff_eq_drivingMultiplicity`: an
  exponent $a$ admits $P(z) = (z - \beta)^a R(z)$ with $R(\beta) \ne 0$ exactly when it is the
  multiplicity.
* `MathlibExt.Analysis.ODE.DrivingExponent.drivingMultiplicity_eq_zero_iff`: the multiplicity is
  $0$ exactly when $P(\beta) \ne 0$.

## Implementation notes

The constants are complex numbers: real constants are the complex numbers with imaginary part
zero, so one definition covers both cases. The unknown $x$ is a complex-valued function of real
time, and $x^{(j)}$ is its $j$-th derivative, with $x^{(0)} = x$. The multiplicity is Mathlib's
`Polynomial.rootMultiplicity`; `exists_eq_pow_mul_iff_eq_drivingMultiplicity` shows that it is the
integer of the factorization. The definitions also accept $n = 0$, where $P = 1$ and $P(D)x = x$.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
  (3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode]
  (not read; unverified)
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Analysis.ODE.DrivingExponent

/-- **Characteristic polynomial of a monic scalar equation.** For $n$ and real or complex
constants $c_0, \dots, c_{n-1}$, the characteristic polynomial of the monic scalar equation
$x^{(n)} + \sum_{j=0}^{n-1} c_j x^{(j)} = g$ is $P(z) = z^n + \sum_{j=0}^{n-1} c_j z^j$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
(3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode] (not read;
unverified). -/
noncomputable def charPolynomial {n : ℕ} (c : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ j : Fin n, C (c j) * X ^ (j : ℕ)

/-- **The left side $P(D)x$ of a monic scalar equation.** For $n$, real or complex constants
$c_0, \dots, c_{n-1}$, a complex-valued function $x$ of real time and a time $t$,
$(P(D)x)(t) = x^{(n)}(t) + \sum_{j=0}^{n-1} c_j x^{(j)}(t)$, where $D = d/dt$, $x^{(j)}$ is the
$j$-th derivative of $x$ and $x^{(0)} = x$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
(3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode] (not read;
unverified). -/
noncomputable def charOperator {n : ℕ} (c : Fin n → ℂ) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  iteratedDeriv n x t + ∑ j : Fin n, c j * iteratedDeriv j x t

/-- **Multiplicity at the driving exponent.** For $n$, real or complex constants
$c_0, \dots, c_{n-1}$ and the exponent $\beta \in \mathbb{C}$ of a driving term
$p(t) e^{\beta t}$, the multiplicity at $\beta$ is the multiplicity of $\beta$ as a root of the
characteristic polynomial $P$, that is, the integer $a$ such that $P(z) = (z - \beta)^a R(z)$ for a
polynomial $R$ with $R(\beta) \ne 0$ (proved below). In particular, $a = 0$ exactly when
$P(\beta) \ne 0$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
(3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode] (not read;
unverified). -/
noncomputable def drivingMultiplicity {n : ℕ} (c : Fin n → ℂ) (β : ℂ) : ℕ :=
  (charPolynomial c).rootMultiplicity β

/-- **The characteristic polynomial is monic.** For $n$ and complex constants
$c_0, \dots, c_{n-1}$, the characteristic polynomial $z^n + \sum_{j=0}^{n-1} c_j z^j$ is monic.

Source: derived here. -/
theorem charPolynomial_monic {n : ℕ} (c : Fin n → ℂ) : (charPolynomial c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

/-- **The multiplicity at the driving exponent is the exponent of the factorization.** For $n$,
complex constants $c_0, \dots, c_{n-1}$, $\beta \in \mathbb{C}$ and a natural number $a$, the
characteristic polynomial factors as $P(z) = (z - \beta)^a R(z)$ with a polynomial $R$ such that
$R(\beta) \ne 0$ if and only if $a$ is the multiplicity at $\beta$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
(3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode] (not read;
unverified). The proof is derived here. -/
theorem exists_eq_pow_mul_iff_eq_drivingMultiplicity {n : ℕ} (c : Fin n → ℂ) (β : ℂ) (a : ℕ) :
    (∃ R : ℂ[X], charPolynomial c = (X - C β) ^ a * R ∧ R.eval β ≠ 0) ↔
      a = drivingMultiplicity c β := by
  constructor
  · rintro ⟨R, h, hR⟩
    have hR0 : R ≠ 0 := fun h0 => hR (by simp [h0])
    unfold drivingMultiplicity
    rw [h, mul_comm, rootMultiplicity_mul_X_sub_C_pow hR0, rootMultiplicity_eq_zero hR, zero_add]
  · rintro rfl
    exact ⟨_, (pow_mul_divByMonic_rootMultiplicity_eq _ _).symm,
      eval_divByMonic_pow_rootMultiplicity_ne_zero β (charPolynomial_monic c).ne_zero⟩

/-- **The multiplicity at the driving exponent vanishes exactly off the roots.** For $n$, complex
constants $c_0, \dots, c_{n-1}$ and $\beta \in \mathbb{C}$, the multiplicity at $\beta$ is $0$ if
and only if $P(\beta) \ne 0$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§3.3, p. 74,
(3.49)–(3.53); p. 75, (3.56); p. 76, driving exponent in Lemma 3.8)][teschl2012ode] (not read;
unverified). The proof is derived here. -/
theorem drivingMultiplicity_eq_zero_iff {n : ℕ} (c : Fin n → ℂ) (β : ℂ) :
    drivingMultiplicity c β = 0 ↔ (charPolynomial c).eval β ≠ 0 := by
  unfold drivingMultiplicity
  rw [rootMultiplicity_eq_zero_iff]
  exact ⟨fun h h0 => (charPolynomial_monic c).ne_zero (h h0), fun h h0 => absurd h0 h⟩

end MathlibExt.Analysis.ODE.DrivingExponent
