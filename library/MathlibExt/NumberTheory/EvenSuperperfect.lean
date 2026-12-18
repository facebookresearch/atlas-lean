/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Linarith

/-!
# Even superperfect numbers

## References

* A. Bege and K. Fogarasi, [*Generalized perfect numbers*](https://arxiv.org/abs/1008.0155),
  Definition 3, p. 75, and the first bullet on p. 76 (secondary account).
-/

namespace MetaMathlibExt

open ArithmeticFunction Finset

private lemma sigma_two_pow (a : ℕ) : sigma 1 (2 ^ a) = 2^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]; simp

private lemma self_le_sigma (n : ℕ) : n ≤ sigma 1 n := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private lemma succ_le_sigma (n : ℕ) (hn : 1 < n) : n + 1 ≤ sigma 1 n := by
  have h : 1 ≤ ∑ d ∈ n.properDivisors, d := Finset.single_le_sum (f := id)
    (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

private lemma sigma_mul_bound (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    sigma 1 u * v ≤ sigma 1 (u*v) := by
  have hh := Nat.abundancyIndex_le_of_dvd (Nat.mul_pos hu hv).ne' (dvd_mul_right u v)
  rw [Nat.abundancyIndex, Nat.abundancyIndex, ← sigma_one_apply, ← sigma_one_apply,
    div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have h : sigma 1 u * (u*v) ≤ sigma 1 (u*v) * u := by exact_mod_cast hh
  rw [mul_left_comm, mul_comm u (sigma 1 u * v)] at h
  exact Nat.le_of_mul_le_mul_right h hu

/-- **Even superperfect numbers.** A positive even integer $n$ satisfies
$\sigma(\sigma(n))=2n$ if and only if $n=2^{p-1}$ for a prime $p$ such that $2^p-1$ is prime.
Here $\sigma$ is the ordinary sum of positive divisors.

Source: A. Bege and K. Fogarasi, [*Generalized perfect numbers*](https://arxiv.org/abs/1008.0155),
Definition 3, p. 75, and the first bullet on p. 76 (secondary account). -/
public theorem even_superperfect_iff (n : ℕ) (hn : 0 < n) (he : Even n) :
    sigma 1 (sigma 1 n) = 2*n ↔ ∃ p : ℕ, p.Prime ∧ (2^p-1).Prime ∧ n = 2^(p-1) := by
  constructor
  · intro h
    obtain ⟨a,m,hm,hN⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have ha : 0 < a := by
      by_contra! h'; have : a = 0 := by omega
      simp only [this,pow_zero,one_mul] at hN; exact (Nat.not_even_iff_odd.mpr hm) (hN ▸ he)
    have hmp : 0 < m := by obtain ⟨j,hj⟩ := hm; omega
    let M := 2^(a+1)-1
    have hM : M+1 = 2*2^a := by dsimp [M]; rw [pow_succ]; have := Nat.two_pow_pos a; omega
    have hMpos : 1 < M := by have H := Nat.le_self_pow (by omega : a ≠ 0) 2; omega
    have hs : sigma 1 n = M * sigma 1 m := by
      rw [hN,isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr hm).pow_left a),
        sigma_two_pow]
    have hh := sigma_mul_bound M (sigma 1 m) (by omega) (lt_of_lt_of_le hmp (self_le_sigma _))
    rw [← hs,h,hN] at hh
    have hle : (M+1)*sigma 1 m ≤ 2*(2^a*m) :=
      (Nat.mul_le_mul_right _ (succ_le_sigma M hMpos)).trans hh
    rw [hM, ← mul_assoc] at hle
    have hm₁ : m = 1 := by
      by_contra! H
      have := succ_le_sigma m (by omega)
      have := Nat.le_of_mul_le_mul_left hle (by positivity : 0 < 2*2^a)
      omega
    subst m; simp only [mul_one] at hN
    have heq : sigma 1 M = M+1 := by
      rw [hN,sigma_two_pow] at h
      exact h.trans hM.symm
    have hpr : M.Prime := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
      exact Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega)
    exact ⟨a+1,(Nat.prime_of_pow_sub_one_prime (by omega : a+1 ≠ 1) hpr).2,hpr,by simpa using hN⟩
  · rintro ⟨p,hp,hM,rfl⟩
    have heq : p-1+1 = p := Nat.sub_add_cancel hp.pos
    rw [sigma_two_pow,heq,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hM]
    have hpos := Nat.two_pow_pos p
    have hpow : 2^p = 2^(p-1)*2 := by nth_rw 1 [← heq]; rw [pow_succ]
    omega

end MetaMathlibExt
