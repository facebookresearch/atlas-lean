/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Counting primes with squarefree parts

## References

* J. Kun, [*There are Infinitely Many Primes (Erdős)*](https://www.jeremykun.com/2012/11/10/there-are-infinitely-many-primes-erdos/),
  Solution, displayed counting inequality and following paragraph.
-/

namespace MetaMathlibExt

open Finset

/-- **Prime-counting bound from squarefree parts.** For every nonnegative integer $x$,
$x\le\lfloor\sqrt x\rfloor 2^{\pi(x)}$, where $\pi(x)$ counts primes at most $x$.

Source: J. Kun, [*There are Infinitely Many Primes
(Erdős)*](https://www.jeremykun.com/2012/11/10/there-are-infinitely-many-primes-erdos/), Solution,
displayed counting inequality; the version with the floor of the square root is derived here. -/
public theorem le_sqrt_mul_two_pow_primeCounting (x : ℕ) : x ≤ x.sqrt * 2^x.primeCounting := by
  classical
  let f (z : ℕ × Finset ℕ) := z.1^2 * ∏ p ∈ z.2, p
  have H : Set.SurjOn f (↑(Icc 1 x.sqrt ×ˢ x.primesLE.powerset)) (↑(Icc 1 x)) := by
    intro n hn
    obtain ⟨hn0,hnx⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn0
    have hb' : b^2 ≤ n := he ▸ Nat.le_mul_of_pos_right _ ha
    have ha' : a ≤ n := he ▸ Nat.le_mul_of_pos_left _ (pow_pos hb _)
    refine ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,Nat.le_sqrt.mpr (by
      simpa only [← sq] using hb'.trans hnx)⟩,mem_powerset.mpr ?_⟩,?_⟩
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors hp)).trans
        (ha'.trans hnx),Nat.prime_of_mem_primeFactors hp⟩
    · simpa only [f,Nat.prod_primeFactors_of_squarefree hs] using he
  simpa using card_le_card_of_surjOn f H

/-- **Logarithmic lower bound for prime counting.** At every positive integer $x$ one has
$\pi(x)\ge\frac12\log_2 x$, where $\pi(x)$ is the number of primes at most $x$.

Source: J. Kun, [*There are Infinitely Many Primes (Erdős)*](https://www.jeremykun.com/2012/11/10/there-are-infinitely-many-primes-erdos/),
Solution, paragraph after the displayed squarefree-part bound; the base-two form is derived here. -/
public theorem half_logb_two_le_primeCounting {x : ℕ} (hx : 0 < x) :
    Real.logb 2 x / 2 ≤ x.primeCounting := by
  have h := le_sqrt_mul_two_pow_primeCounting x
  have hh := Nat.pow_le_pow_left h 2
  rw [mul_pow] at hh
  have hle : x ≤ (2^x.primeCounting)^2 := Nat.le_of_mul_le_mul_left
    (by rw [← sq]; exact hh.trans (Nat.mul_le_mul_right _ (Nat.sqrt_le' x))) hx
  have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast hx) (by exact_mod_cast hle : (x:ℝ) ≤ ((2:ℝ)^x.primeCounting)^2)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at H
  norm_num at H; linarith

end MetaMathlibExt
