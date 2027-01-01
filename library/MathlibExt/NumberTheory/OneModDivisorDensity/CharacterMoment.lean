/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.NumberTheory.OneModDivisorDensity.FiniteAverage
import Mathlib.Tactic.Linarith

/-!
# A normalized second moment for divisor characters

A prime not dividing the modulus contributes a mean factor of $1+\operatorname{Re}(\chi(p))/p$.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset

private theorem half_norm_one_add {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 + z‖ ^ 2 / 2 - 1 = z.re := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.normSq_eq_norm_sq, hz]
  simp only [one_pow, one_mul, Complex.conj_re]
  ring

/-- **Normalized divisor-character second moment.** For a finite set $S$ of primes coprime to
$m$, let $S_n$ consist of the primes in $S$ dividing $n$. For any complex Dirichlet character
$\chi$ modulo $m$ and positive multiple $Q$ of the product of $S$, the mean over $0\le n<Q$ of
$|\prod_{p\in S_n}(1+\chi(p))|^2/2^{|S_n|}$ is $\prod_{p\in S}(1+\operatorname{Re}(\chi(p))/p)$. -/
public theorem mean_divisor_character_sq {m Q : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hc : ∀ p ∈ s, p.Coprime m) (hQ : 0 < Q) (hsQ : (∏ p ∈ s, p) ∣ Q)
    (χ : DirichletCharacter ℂ m) :
    (∑ n ∈ range Q, ‖∏ p ∈ s with p ∣ n, (1 + χ p)‖ ^ 2 / 2 ^ (s.filter (· ∣ n)).card) / Q =
      ∏ p ∈ s, (1 + (χ p).re / p) := by
  let f (p : ℕ) := ‖1 + χ p‖ ^ 2 / 2
  convert mean_prod_prime_divisors hs hQ hsQ f using 1
  · congr 1
    apply sum_congr rfl
    intro n _
    simp only [f, prod_div_distrib, prod_const, prod_pow, norm_prod]
  · apply prod_congr rfl
    intro p hp
    have hz : ‖χ p‖ = 1 := by simpa using χ.unit_norm_eq_one (ZMod.unitOfCoprime p (hc p hp))
    rw [show f p - 1 = (χ p).re from half_norm_one_add hz]

end MathlibExt.NumberTheory.OneModDivisorDensity
