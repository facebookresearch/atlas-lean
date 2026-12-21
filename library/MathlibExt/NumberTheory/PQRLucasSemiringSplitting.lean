/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PQRFibonacciPolynomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# Division-free splitting for first-kind (p,q)-Lucas polynomials

The established field splitting formula and Fibonacci recurrence imply the polynomial identity
for four independent indeterminates. Injecting natural-coefficient multivariate polynomials into
the fraction field of rational-coefficient polynomials and then evaluating proves it over every
commutative semiring, including zero parameters and rings with zero divisors.
Source: Abbad and Belbachir, INTEGERS 25 (2025), Article A38, Theorem 3(3).
-/

@[expose] public section

namespace MetaMathlibExt

private theorem pqBinomial_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p q : R) (n k : ℕ) :
    f (pqBinomial p q n k) = pqBinomial (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [pqBinomial]
  | succ n ih => cases k <;> simp [pqBinomial, ih]

private theorem pqRFibonacci_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : ℕ) (x y p q : R) (m n : ℕ) :
    f (pqRFibonacci r x y p q m n) = pqRFibonacci r (f x) (f y) (f p) (f q) m n := by
  cases n <;> simp [pqRFibonacci, pqBinomial_map]

private theorem pqRLucas_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r s : ℕ) (x y p q : R) (m n : ℕ) :
    f (pqRLucas r s x y p q m n) = pqRLucas r s (f x) (f y) (f p) (f q) m n := by
  cases n with
  | zero => simp [pqRLucas]
  | succ n =>
    simp only [pqRLucas, map_sum, map_mul, map_pow, map_add, pqBinomial_map]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp [pqBinomial_map]

private theorem pqRLucas_field_mul_add {K : Type*} [Field K] {r n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (s : ℕ) (x y p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    pqRLucas r s x y p q m n = x * pqRFibonacci r x y p q m n +
      (1 + s) * y * pqRFibonacci r x (y * q ^ m) p q m (n - r) := by
  have hV := pqRLucas_eq_pqRFibonacci_add hr hn s x y p q hp hq m
  have hU := pqRFibonacci_succ_eq_left hr hn (x / p) (y / q) p q m
  have hx : p * (x / p) = x := by rw [mul_comm, div_mul_cancel₀ _ hp]
  have hy : q * (y / q) = y := by rw [mul_comm, div_mul_cancel₀ _ hq]
  have hqy : q ^ (m + 1) * (y / q) = y * q ^ m := by
    rw [pow_succ, mul_assoc, hy, mul_comm]
  rw [hx, hy, hqy] at hU
  rw [hV, hU]
  ring

/-- **First-kind $(p,q)$-analogue of the $r$-Lucas polynomial via two $r$-Fibonacci terms.** Let
$R$ be a commutative semiring, let $r \ge 1$, $n \ge r$, $s$ and $m$ be natural numbers and let
$x, y, p, q \in R$. Write $U_j(x, y)$ for the $(p,q)$-analogue $U^{(r)}_j(x, y, p, q, m)$ of the
$r$-Fibonacci polynomial and $V_n(x, y)$ for the first-kind $(p,q)$-analogue
$V^{(r,s)}_n(x, y, p, q, m)$ of the $r$-Lucas polynomial of type $s$, with $r$, $s$, $p$, $q$
and $m$ fixed. Then
$$V_n(x, y) = x \, U_n(x, y) + (1 + s) \, y \, U_{n-r}(x, y q^m).$$

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 3, part 3 (`integers-2025-A38-thm-3`). -/
theorem pqRLucas_eq_mul_add {R : Type*} [CommSemiring R] {r n : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n) (s : ℕ) (x y p q : R) (m : ℕ) :
    pqRLucas r s x y p q m n
      = x * pqRFibonacci r x y p q m n
        + (1 + s) * y * pqRFibonacci r x (y * q ^ m) p q m (n - r) := by
  classical
  let A := MvPolynomial (Fin 4) ℕ
  let B := MvPolynomial (Fin 4) ℚ
  let K := FractionRing B
  let i : A →+* K := (algebraMap B K).comp (MvPolynomial.map (Nat.castRingHom ℚ))
  have hi : Function.Injective i :=
    (IsFractionRing.injective B K).comp
      (MvPolynomial.map_injective (Nat.castRingHom ℚ) (Nat.cast_injective))
  let z (j : Fin 4) : A := MvPolynomial.X j
  have hp' : i (z 2) ≠ 0 := by
    intro h
    have hz : z 2 = 0 := hi (by simpa only [map_zero] using h)
    exact (MvPolynomial.X_ne_zero (R := ℕ) (2 : Fin 4)) hz
  have hq' : i (z 3) ≠ 0 := by
    intro h
    have hz : z 3 = 0 := hi (by simpa only [map_zero] using h)
    exact (MvPolynomial.X_ne_zero (R := ℕ) (3 : Fin 4)) hz
  have hpoly : pqRLucas r s (z 0) (z 1) (z 2) (z 3) m n =
      z 0 * pqRFibonacci r (z 0) (z 1) (z 2) (z 3) m n +
        (1 + s) * z 1 * pqRFibonacci r (z 0) (z 1 * z 3 ^ m) (z 2) (z 3) m (n - r) := by
    apply hi
    simpa only [pqRLucas_map, pqRFibonacci_map, map_mul, map_add, map_one,
      map_natCast, map_pow] using
      pqRLucas_field_mul_add hr hn s (i (z 0)) (i (z 1)) (i (z 2)) (i (z 3)) hp' hq' m
  let eval : A →+* R := MvPolynomial.eval₂Hom (Nat.castRingHom R) ![x, y, p, q]
  have h := congrArg eval hpoly
  have hz₀ : eval (z 0) = x := by
    exact MvPolynomial.eval₂Hom_X' (Nat.castRingHom R) ![x, y, p, q] (0 : Fin 4)
  have hz₁ : eval (z 1) = y := by
    exact MvPolynomial.eval₂Hom_X' (Nat.castRingHom R) ![x, y, p, q] (1 : Fin 4)
  have hz₂ : eval (z 2) = p := by
    exact MvPolynomial.eval₂Hom_X' (Nat.castRingHom R) ![x, y, p, q] (2 : Fin 4)
  have hz₃ : eval (z 3) = q := by
    exact MvPolynomial.eval₂Hom_X' (Nat.castRingHom R) ![x, y, p, q] (3 : Fin 4)
  simpa only [pqRLucas_map, pqRFibonacci_map, map_mul, map_add, map_one,
    map_natCast, map_pow, hz₀, hz₁, hz₂, hz₃] using h

end MetaMathlibExt
