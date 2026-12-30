/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Factorial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Hasse coefficient of the one-third family

The coefficient of $(wxy)^{p-1}$ in the $(p-1)$st power of the one-third family's plane
cubic over $\mathbb F_p[\lambda]$ is a polynomial with multinomial coefficients.
-/

set_option autoImplicit false

open scoped BigOperators

namespace MetaMathlibExt

open Nat (factorial)
open MvPolynomial (C X monomial)

private theorem oneThirdFamily_multinomial_cast {p n : ℕ} [hp : Fact p.Prime]
    (hn : 3 * n ≤ p - 1) :
    (Nat.multinomial Finset.univ ![n, p - 1 - 3 * n, n, n] : ZMod p) * (-1) ^ n =
      (Nat.multinomial (Finset.univ : Finset (Fin 3)) (fun _ ↦ n) : ZMod p) := by
  have hsum : n + (p - 1 - 3 * n) + n + n = p - 1 := by omega
  have h₄ := Nat.multinomial_spec Finset.univ ![n, p - 1 - 3 * n, n, n]
  have h₃ := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) (fun _ ↦ n)
  simp only [Fin.sum_univ_four, Fin.prod_univ_four] at h₄
  change factorial n * factorial (p - 1 - 3 * n) * factorial n * factorial n *
      Nat.multinomial Finset.univ ![n, p - 1 - 3 * n, n, n] =
    factorial (n + (p - 1 - 3 * n) + n + n) at h₄
  rw [hsum] at h₄
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, show n + n + n = 3 * n by omega] at h₃
  have h₄' := congrArg (fun a : ℕ ↦ (a : ZMod p)) h₄
  have h₃' := congrArg (fun a : ℕ ↦ (a : ZMod p)) h₃
  have hd := congrArg (fun a : ℕ ↦ (a : ZMod p)) (Nat.factorial_mul_descFactorial hn)
  push_cast at h₄' h₃' hd
  rw [ZMod.cast_descFactorial (show 3 * n ≤ p by omega)] at hd
  have hfac {k : ℕ} (hk : k < p) : (factorial k : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have hsign : (-1 : ZMod p) ^ (3 * n) * (-1) ^ n = 1 := by
    rw [← pow_add, show 3 * n + n = 4 * n by omega, pow_mul]
    norm_num
  have hp_pos := hp.out.pos
  have hn' : n < p := by omega
  have hb : p - 1 - 3 * n < p := by omega
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 (hfac hn')) (hfac hb))
  calc
    _ = (factorial (p - 1) : ZMod p) * (-1) ^ n := by rw [← h₄']; ring
    _ = (factorial (p - 1 - 3 * n) : ZMod p) * factorial (3 * n) := by
      rw [← hd]
      calc
        _ = (factorial (p - 1 - 3 * n) : ZMod p) * factorial (3 * n) *
            ((-1) ^ (3 * n) * (-1) ^ n) := by ring
        _ = _ := by rw [hsign, mul_one]
    _ = _ := by rw [← h₃']; ring

/-- **Multinomial Hasse coefficient of the one-third family.** Let $p \ge 5$ be prime. In the
polynomial ring in $w,x,y$ over $\mathbb F_p[\lambda]$, set
$F_\lambda = wy^2 + \lambda wxy + \lambda^2 w^2y - x^3$. Then the coefficient of $(wxy)^{p-1}$ in
$F_\lambda^{p-1}$ is
$$\sum_{n=0}^{\lfloor p/3\rfloor} \frac{(3n)!}{(n!)^3}\lambda^{p-1-n},$$
where each multinomial coefficient is computed in the natural numbers before reduction modulo
$p$. This is a polynomial identity in $\lambda$, with no restriction on specialisation.

Source: [K. Monks, *On supersingular elliptic curves and hypergeometric functions*
(proof of Theorem 1.1, pp. 104–105) (not read; unverified)][monks2012supersingular]. -/
public theorem oneThirdFamily_hasseCoeff_eq_sum_multinomial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let w : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := X 0
    let x : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := X 1
    let y : MvPolynomial (Fin 3) (Polynomial (ZMod p)) := X 2
    let lam : Polynomial (ZMod p) := Polynomial.X
    ((w * y ^ 2 + C lam * w * x * y + C (lam ^ 2) * w ^ 2 * y - x ^ 3) ^ (p - 1)).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 ↦ p - 1)) =
        ∑ n ∈ Finset.range (p / 3 + 1),
          Polynomial.C (Nat.multinomial (Finset.univ : Finset (Fin 3)) (fun _ ↦ n) : ZMod p) *
            lam ^ (p - 1 - n) := by
  classical
  dsimp only
  let d : (Fin 4 → ℕ) → Fin 3 →₀ ℕ := fun k ↦ Finsupp.equivFunOnFinite.symm
    ![k 0 + k 1 + 2 * k 2, k 1 + 3 * k 3, 2 * k 0 + k 1 + k 2]
  let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ p - 1)
  let a : Fin 4 → Fin 3 →₀ ℕ :=
    ![Finsupp.single 0 1 + 2 • Finsupp.single 2 1,
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1,
      2 • Finsupp.single 0 1 + Finsupp.single 2 1, 3 • Finsupp.single 1 1]
  let lam : Polynomial (ZMod p) := Polynomial.X
  let c : Fin 4 → Polynomial (ZMod p) := ![1, lam, lam ^ 2, -1]
  let g : ℕ → Fin 4 → ℕ := fun n ↦ ![n, p - 1 - 3 * n, n, n]
  let s := Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (p - 1)
  have hsum (k : Fin 4 → ℕ) (hk : k ∈ s) : k 0 + k 1 + k 2 + k 3 = p - 1 :=
    Fin.sum_univ_four k ▸ (Finset.mem_piAntidiag.mp hk).1
  have hnotdiv : p % 3 ≠ 0 := by
    intro hz
    have h := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hbound (n : ℕ) : n ∈ Finset.range (p / 3 + 1) ↔ 3 * n ≤ p - 1 := by
    rw [Finset.mem_range]
    omega
  have hdegree (k : Fin 4 → ℕ) : d k = t ↔
      k 0 + k 1 + 2 * k 2 = p - 1 ∧ k 1 + 3 * k 3 = p - 1 ∧
        2 * k 0 + k 1 + k 2 = p - 1 := by
    change Finsupp.equivFunOnFinite.symm _ = Finsupp.equivFunOnFinite.symm _ ↔ _
    rw [Equiv.apply_eq_iff_eq]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h₀, h₁, h₂⟩
      funext i
      fin_cases i
      exacts [h₀, h₁, h₂]
  have hcubic : (X 0 * X 2 ^ 2 + C lam * X 0 * X 1 * X 2 + C (lam ^ 2) * X 0 ^ 2 * X 2 - X 1 ^ 3 :
      MvPolynomial (Fin 3) (Polynomial (ZMod p))) = ∑ i, monomial (a i) (c i) := by
    simp only [Fin.sum_univ_four, sub_eq_add_neg, MvPolynomial.X, ← MvPolynomial.monomial_zero',
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
      ← map_neg (monomial _), zero_add, mul_one, one_pow]
    rfl
  have hprod (k : Fin 4 → ℕ) :
      (∏ i, monomial (a i) (c i) ^ k i : MvPolynomial (Fin 3) (Polynomial (ZMod p))) =
        monomial (d k) (lam ^ (k 1 + 2 * k 2) * (-1) ^ k 3) := by
    have he : k 0 • a 0 + k 1 • a 1 + k 2 • a 2 + k 3 • a 3 = d k := by
      apply Finsupp.ext
      intro i
      fin_cases i <;>
        norm_num [a, d, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_apply,
          Matrix.cons_val_zero, Matrix.cons_val_succ] <;> omega
    simp only [Fin.prod_univ_four, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, he]
    congr 1
    change (1 : Polynomial (ZMod p)) ^ k 0 * lam ^ k 1 * (lam ^ 2) ^ k 2 * (-1) ^ k 3 = _
    rw [one_pow, one_mul, ← pow_mul, ← pow_add]
  change ((X (0 : Fin 3) * X 2 ^ 2 + C lam * X 0 * X 1 * X 2 + C (lam ^ 2) * X 0 ^ 2 * X 2 -
    X 1 ^ 3) ^ (p - 1)).coeff t = _
  rw [hcubic, Finset.sum_pow_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
  simp only [hprod, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, mul_ite, mul_zero, ← Finset.sum_filter]
  change ∑ k ∈ s.filter (fun k ↦ d k = t),
    (Nat.multinomial Finset.univ k : Polynomial (ZMod p)) *
      (lam ^ (k 1 + 2 * k 2) * (-1) ^ k 3) = _
  symm
  refine Finset.sum_bij (fun n _ ↦ g n) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := (hbound n).mp hn
    rw [Finset.mem_filter, hdegree]
    constructor
    · exact Finset.mem_piAntidiag.mpr ⟨by
        rw [Fin.sum_univ_four]
        change n + (p - 1 - 3 * n) + n + n = p - 1
        omega, by simp⟩
    · change n + (p - 1 - 3 * n) + 2 * n = p - 1 ∧
        p - 1 - 3 * n + 3 * n = p - 1 ∧ 2 * n + (p - 1 - 3 * n) + n = p - 1
      omega
  · intro n _ m _ h
    exact congrFun h 0
  · intro k hk
    obtain ⟨hks, hd⟩ := Finset.mem_filter.mp hk
    obtain ⟨h₀, h₁, h₂⟩ := (hdegree k).mp hd
    have h := hsum k hks
    refine ⟨k 0, (hbound _).mpr (by omega), ?_⟩
    funext i
    fin_cases i
    · rfl
    · change p - 1 - 3 * k 0 = k 1
      omega
    · change k 0 = k 2
      omega
    · change k 0 = k 3
      omega
  · intro n hn
    have hn' := (hbound n).mp hn
    change _ = (Nat.multinomial Finset.univ (g n) : Polynomial (ZMod p)) *
      (lam ^ (p - 1 - 3 * n + 2 * n) * (-1) ^ n)
    have hcast := congrArg (Polynomial.C (R := ZMod p)) (oneThirdFamily_multinomial_cast hn')
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hcast
    rw [show p - 1 - 3 * n + 2 * n = p - 1 - n by omega,
      mul_comm (lam ^ (p - 1 - n)) ((-1 : Polynomial (ZMod p)) ^ n), ← mul_assoc, hcast,
      map_natCast]

end MetaMathlibExt
