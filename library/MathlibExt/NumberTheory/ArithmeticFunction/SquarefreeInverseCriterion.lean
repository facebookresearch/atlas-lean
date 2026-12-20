/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Ring

/-!
# When the Dirichlet inverse is completely multiplicative

## References

* A. Hildebrand, *Introduction to Analytic Number Theory*, exercise 1.8.
-/

namespace ArithmeticFunction
open Finset
variable {R : Type*} [CommRing R]

private lemma conv_succ (f g : ArithmeticFunction R) (hg : g.IsCompletelyMultiplicative)
    (h1 : g 1 = 1) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (f*g) (p^(j+1)) = (f*g) (p^j) * g p + f (p^(j+1)) := by
  have repr (m : ℕ) : (f*g) (p^m) = ∑ i ∈ range (m+1), f (p^i)*g (p^(m-i)) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
      Nat.sum_divisors_prime_pow hp]
    apply sum_congr rfl; intro i hi; rw [Nat.pow_div (by simpa using mem_range.mp hi) hp.pos]
  rw [repr, repr, sum_range_succ, sum_mul]
  simp only [Nat.sub_self, pow_zero, h1, mul_one]
  congr 1
  apply sum_congr rfl; intro i hi
  rw [show j+1-i = (j-i)+1 by have := mem_range.mp hi; omega, pow_succ, hg]; ring

private def primeExtension (v : ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else (n.primeFactorsList.map v).prod, by simp⟩

private lemma primeExtension_mult (v : ℕ → R) : (primeExtension v).IsCompletelyMultiplicative := by
  intro m n
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [primeExtension, coe_mk, hm, hn, mul_ne_zero hm hn, ite_false]
  simpa only [List.map_append, List.prod_append] using
    ((Nat.perm_primeFactorsList_mul hm hn).map v).prod_eq

private lemma inverse_local_iff {f : ArithmeticFunction R} (hf : f.IsMultiplicative)
    (u : Invertible (f 1)) : (dirichletInverse f u).IsCompletelyMultiplicative ↔
      ∀ p j : ℕ, p.Prime → f (p^(j+2)) = 0 := by
  let g := dirichletInverse f u
  have hfg : f*g = 1 := self_mul_dirichletInverse f u
  have hg1 : g 1 = 1 := by
    have H := congrArg (fun v : ArithmeticFunction R => v 1) hfg
    simpa only [mul_apply_one, hf.map_one, one_mul, one_one] using H
  constructor
  · intro hg p j hp
    have H := conv_succ f g hg hg1 hp (j+1)
    simpa only [hfg, one_apply_ne (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt).ne',
      zero_mul, zero_add] using H.symm
  · intro h
    let G := primeExtension (fun p => -f p)
    have hG : G.IsCompletelyMultiplicative := primeExtension_mult _
    have h1 : G 1 = 1 := by simp [G, primeExtension]
    have he : f*G = 1 := by
      apply ((hf.mul (hG.isMultiplicative h1)).eq_iff_eq_on_prime_powers
        _ _ isMultiplicative_one).mpr
      intro p j hp
      induction j with
      | zero => simp [h1, hf.map_one]
      | succ j ih =>
        rw [conv_succ f G hG h1 hp j, ih,
          one_apply_ne (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt).ne']
        cases j with
        | zero => simp [G, primeExtension, hp.ne_zero, Nat.primeFactorsList_prime hp]
        | succ j => rw [one_apply_ne (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt).ne', zero_mul,
            zero_add, h p j hp]
    have heq : g = G := by calc
      g = g * (f*G) := by rw [he, mul_one]
      _ = G := by rw [← mul_assoc, mul_comm g f, hfg, one_mul]
    change g.IsCompletelyMultiplicative
    rwa [heq]

/-- **A completely multiplicative Dirichlet inverse detects squarefree support.** Let $f$ be a
multiplicative arithmetic function with values in a commutative ring. Its Dirichlet inverse is
completely multiplicative if and only if $f(n)=0$ for every nonsquarefree $n$.

Source: posed as an exercise in A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531
lecture notes, version 2013.01.07, §1.8, exercise 1.8, p. 39. -/
public theorem dirichletInverse_completelyMultiplicative_iff_squarefree_support
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) (u : Invertible (f 1)) :
    (dirichletInverse f u).IsCompletelyMultiplicative ↔ ∀ n : ℕ, ¬ Squarefree n → f n = 0 := by
  rw [inverse_local_iff hf]
  constructor
  · intro h n hn
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp
    rw [Nat.squarefree_iff_factorization_le_one hn₀] at hn
    push Not at hn
    obtain ⟨p, hp⟩ := hn
    have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [hf.multiplicative_factorization f hn₀, Finsupp.prod]
    apply prod_eq_zero hmem
    have hp' := Nat.prime_of_mem_primeFactors (n.support_factorization ▸ hmem)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n.factorization p by omega)
    rw [hj]; exact h p j hp'
  · intro h p j hp
    apply h
    intro hsq
    exact hp.prime.not_isUnit (hsq p (by rw [← sq]; exact pow_dvd_pow p (by omega)))

end ArithmeticFunction
