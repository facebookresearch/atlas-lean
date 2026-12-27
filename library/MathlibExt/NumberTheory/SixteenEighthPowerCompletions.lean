/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.NumberTheory.Padics.HilbertSymbol.OddFormula
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Sixteen as an eighth power at the rational places

## References

* J. S. Milne, *Class Field Theory*, version 4.03, Chapter VIII, Exercise 1.3.
-/

namespace Padic

private lemma from_two {R : Type*} [CommRing R] {x : R} (h : x ^ 2 = 2 ∨ x ^ 2 = -2) :
    x ^ 8 = 16 := by
  rw [show (8 : ℕ) = 2*4 by decide,pow_mul]; rcases h with h|h <;> rw [h] <;> norm_num

private lemma from_i {R : Type*} [CommRing R] {x : R} (h : x ^ 2 = -1) : (1+x)^8=16 := by
  have h₁ : (1+x)^2=2*x := by linear_combination h
  rw [show (8 : ℕ)=2*4 by decide,pow_mul,h₁,mul_pow,show (4 : ℕ)=2*2 by decide,pow_mul x,h]
  norm_num

private lemma odd_root {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2) : ∃ x : ℤ_[p], x ^ 8 = 16 := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr h
  have hn : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.prime_ne_zero p 2 h)
  have lift {n : ℤ} (hne : (n : ZMod p) ≠ 0) (hs : IsSquare (n : ZMod p)) :
      ∃ x : ℤ_[p], x ^ 2 = n := by
    obtain ⟨x,hx⟩ := PadicInt.isSquare_of_isSquare_toZMod (w := (n : ℤ_[p])) h
      (by simpa using hne) (by simpa using hs)
    exact ⟨x,by simpa [pow_two] using hx.symm⟩
  by_cases h₁ : p%8=1 ∨ p%8=7
  · obtain ⟨x,hx⟩ := lift (n := 2) (by simpa using hn)
      (by simpa using (ZMod.exists_sq_eq_two_iff h).mpr h₁)
    exact ⟨x,from_two (.inl (by simpa using hx))⟩
  by_cases h₃ : p%8=3
  · obtain ⟨x,hx⟩ := lift (n := -2) (by simpa using hn)
      (by simpa using (ZMod.exists_sq_eq_neg_two_iff h).mpr (.inr h₃))
    exact ⟨x,from_two (.inr (by simpa using hx))⟩
  obtain ⟨i,hi⟩ := lift (n := -1) (by simp)
    (by simpa using (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega))
  exact ⟨1+i,from_i (by simpa using hi)⟩

/-- **Sixteen is an eighth power at every odd prime, but not at two.**
For each odd prime $p$, there is a $p$-adic integer whose eighth power is $16$. A real eighth
root also exists. Neither the rational numbers nor the dyadic field $\mathbb Q_2$ contains
such a root.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Chapter VIII, Exercise 1.3, p. 229 (the clauses for $\mathbb R$, odd $p$ and $\mathbb Q$), with its solution in Appendix B, Solution to Exercise A-11, p. 276 (odd $p$ and $\mathbb R$) (not read; unverified); the clause for $\mathbb Q_2$ is statement (i) of §VIII.2, p. 231 (not read; unverified). The source states the odd-prime clause over $\mathbb Q_p$; the root here lies in $\mathbb Z_p$. The valuation argument for $\mathbb Q_2$ is the one in the source's proof of statement (iii) of §VIII.2, p. 232 (not read; unverified) (16 is not a norm from the unramified extension of $\mathbb Q_2$ of degree 8), applied to $x \in \mathbb Q_2$, where the norm of $x$ is $x^8$; the clause for $\mathbb Q$ follows because $\mathbb Q \subset \mathbb Q_2$. -/
public theorem sixteen_eighth_power_at_odd_primes :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ x : ℤ_[p], x ^ 8 = 16) ∧
    (∃ x : ℝ, x ^ 8 = 16) ∧ (¬ ∃ x : ℚ_[2], x ^ 8 = 16) ∧ (¬ ∃ x : ℚ, x ^ 8 = 16) := by
  have dyadic : ¬ ∃ x : ℚ_[2], x^8=16 := by
    rintro ⟨x,hx⟩; have eqn := congrArg (valuation (p := 2)) hx
    rw [show (16 : ℚ_[2])=2^4 by norm_num,valuation_pow,valuation_pow,
      show valuation (2 : ℚ_[2])=1 from valuation_p] at eqn
    omega
  refine ⟨fun _ _ h => odd_root h,⟨Real.sqrt 2,from_two (.inl (Real.sq_sqrt (by norm_num)))⟩,
    dyadic,?_⟩
  rintro ⟨x,hx⟩; apply dyadic; exact ⟨x,by exact_mod_cast hx⟩

end Padic
