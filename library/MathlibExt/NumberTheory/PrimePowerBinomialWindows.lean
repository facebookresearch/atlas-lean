/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Digit-window evaluation of the unit part of a binomial coefficient
-/

namespace Nat
open Finset

/-- **Factorial omitting multiples of a prime.**
For a prime $p$, this multiplies the integers $1\le i\le n$ not divisible by $p$. It is not
in general the result of removing all powers of $p$ from $n!$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node3.html), §2, Corollary 1 and Proposition 1. -/
@[expose] public def primeOmittedFactorial (p n : ℕ) : ℕ :=
  ∏ i ∈ range n, if p ∣ i+1 then 1 else i+1

private lemma unit_factorial_rec {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ordCompl[p] n.factorial = primeOmittedFactorial p n * ordCompl[p] (n/p).factorial := by
  induction n with
  | zero => simp [primeOmittedFactorial]
  | succ n ih =>
    have step : primeOmittedFactorial p (n+1) = primeOmittedFactorial p n *
        (if p ∣ n+1 then 1 else n+1) := Finset.prod_range_succ ..
    rw [factorial_succ, ordCompl_mul, ih, step]
    by_cases hd : p ∣ n+1
    · have he : ordCompl[p] (n+1) = ordCompl[p] ((n+1)/p) := by
        calc _ = ordCompl[p] (p^1*((n+1)/p)) := by rw [pow_one, Nat.mul_div_cancel' hd]
             _ = _ := ordCompl_self_pow_mul _ _ hp
      rw [he, succ_div_of_dvd hd, factorial_succ, ordCompl_mul, ite_eq_left hd, mul_one]
      change _ = primeOmittedFactorial p n * _; ring
    · rw [succ_div_of_not_dvd hd, ite_eq_right hd,
        (ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hd)]
      change _ = (primeOmittedFactorial p n * _) * _; ring

private lemma blocks {p q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (primeOmittedFactorial p n : ZMod (p^q)) =
      (primeOmittedFactorial p (p^q) : ZMod (p^q)) ^ (n / p^q) *
        (primeOmittedFactorial p (n % p^q) : ZMod (p^q)) := by
  let P := p^q
  let f (i : ℕ) : ZMod P := if p ∣ i+1 then 1 else (i+1 : ℕ)
  have shift (i : ℕ) : f (P+i) = f i := by
    have he : p ∣ P := dvd_pow_self _ hq
    simp only [f,Nat.add_assoc, Nat.dvd_add_right he, Nat.cast_add, ZMod.natCast_self, zero_add]
  have liftF (j : ℕ) : (primeOmittedFactorial p j : ZMod P) = ∏ i ∈ range j, f i := by
    simp [primeOmittedFactorial,f, Nat.cast_prod, Nat.cast_ite]
  have whole (k r : ℕ) : ∏ i ∈ range (P*k+r), f i =
      (∏ i ∈ range P, f i)^k * ∏ i ∈ range r, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show P*(k+1)+r = P+(P*k+r) by ring, prod_range_add]
      simp_rw [shift]; rw [ih,_root_.pow_succ', mul_assoc]
  change (primeOmittedFactorial p n : ZMod P) = (primeOmittedFactorial p P : ZMod P)^(n/P) * _
  simp_rw [liftF]
  simpa only [Nat.div_add_mod] using whole (n/P) (n%P)

/-- **Factorial digit-window product.**
For $P=p^q$, let $F(t)$ denote the factorial omitting multiples of $p$. At each position $j<L$,
take $t=\lfloor n/p^j\rfloor$. Multiply $F(t\bmod P)$ by the full-block correction
$F(P)^{\lfloor t/P\rfloor}$, then multiply all these terms modulo $P$. Only the remainder
uses a partial factorial, and it is a window of at most $q$ base-$p$ digits.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node3.html), §2, Corollary 1 and Proposition 1. The full-block unit is retained as a finite product rather than replaced by its sign. -/
@[expose] public def factorialWindow (p q L n : ℕ) : ZMod (p^q) :=
  ∏ j ∈ range L, (primeOmittedFactorial p (p^q) : ZMod (p^q)) ^ (n / p^j / p^q) *
    (primeOmittedFactorial p ((n / p^j) % p^q) : ZMod (p^q))

private lemma window_eq {p q : ℕ} (hp : p.Prime) (hq : q ≠ 0) (L n : ℕ) (hn : n < p ^ L) :
    factorialWindow p q L n = ((ordCompl[p] n.factorial : ℕ) : ZMod (p^q)) := by
  have H (L n : ℕ) : ((ordCompl[p] n.factorial : ℕ) : ZMod (p^q)) =
      (∏ j ∈ range L, (primeOmittedFactorial p (n/p^j) : ZMod (p^q))) *
        ((ordCompl[p] (n/p^L).factorial : ℕ) : ZMod (p^q)) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [ih, prod_range_succ, mul_assoc]
      congr 1
      rw [unit_factorial_rec hp (n/p^L), Nat.cast_mul, Nat.div_div_eq_div_mul, ← pow_succ]
  have e := H L n
  rw [Nat.div_eq_of_lt hn, factorial_zero] at e
  simp only [factorization_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Nat.div_one,
    Nat.cast_one, mul_one] at e
  rw [e]; unfold factorialWindow
  exact prod_congr rfl fun j _ => (blocks hq _).symm

/-- **Binomial unit modulo a prime power from digit windows.**
For $p$ prime, $q>0$ and $m+r<p^L$, the unit part of $\binom{m+r}m$ modulo $p^q$ is the
window product for $m+r$ times the inverses of the window products for $m$ and $r$. The unit
part removes every factor of $p$; the two denominator products are units even when the
binomial coefficient itself is divisible by $p$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node2.html), §1, Theorem 1, and §2, Proposition 1. The equivalent block-product formulation here leaves the complete period unevaluated. -/
public theorem binomial_unit_windows {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (m r L : ℕ)
    (h : m + r < p ^ L) :
    ((ordCompl[p] ((m+r).choose m) : ℕ) : ZMod (p^q)) =
      factorialWindow p q L (m+r) * (factorialWindow p q L m)⁻¹ * (factorialWindow p q L r)⁻¹ := by
  rw [window_eq hp hq.ne' _ _ h, window_eq hp hq.ne' _ _ (by omega : m < p^L),
    window_eq hp hq.ne' _ _ (by omega : r < p^L)]
  have H := congrArg (fun n : ℕ => ordCompl[p] n) (add_choose_mul_factorial_mul_factorial r m)
  simp only [ordCompl_mul, add_comm r m] at H
  have hu (n : ℕ) : IsUnit ((ordCompl[p] n.factorial : ℕ) : ZMod (p^q)) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((coprime_ordCompl hp (factorial_ne_zero _)).symm.pow_right _)
  rw [← H]; push_cast
  rw [mul_assoc _ _ (↑(ordCompl[p] m.factorial) : ZMod (p^q))⁻¹, ZMod.mul_inv_of_unit _ (hu m),
    mul_one, mul_assoc, ZMod.mul_inv_of_unit _ (hu r), mul_one]

end Nat
