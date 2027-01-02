/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Irreducibility from a primitive-root divisor

For coprime natural numbers `a` and `d`, the arithmetic-progression polynomial of degree
`m` is irreducible if `d` has a divisor `p ≠ 1` of multiplicative order `m` modulo `m + 1`.
The order condition forces `m ≥ 1`, `m + 1` prime and `p` nonzero modulo `m + 1`.
Reduction modulo each prime factor `ℓ` of `p` gives a nonzero scalar multiple of a cyclotomic
polynomial, so the order of `ℓ` modulo `m + 1` divides the degree of every integer factor;
these orders combine to the order `m` of `p`.
The first two coefficients give primitivity, and the leading coefficient survives reduction.
The cited proposition (`m ≥ 2`, `m + 1` prime, `a`, `d` coprime and positive, `p` a prime
not divisible by `m + 1`) is the special case.

## References

* Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
  Arithmetic Progression*, INTEGERS 26 (2026), Article A92, pp. 1–17,
  Proposition 6, p. 11. https://math.colgate.edu/~integers/aa92/aa92.pdf
-/

open Polynomial

namespace MetaMathlibExt

/-- **Irreducibility when $d$ has a primitive-root divisor.** Let $m \ge 0$
and let $a$, $d$ be coprime nonnegative integers. Suppose $d$ has a divisor $p \ne 1$ whose
residue modulo $m + 1$ has multiplicative order $m$ (that is, $p$ is a primitive root modulo
$m + 1$). Then the polynomial
$a x^m + (a + d) x^{m-1} + \cdots + (a + (m - 1)d) x + (a + md)$ is irreducible in
$\mathbb{Z}[x]$.

The cited result, with $m \ge 2$, $m + 1$ prime, $a$, $d$ coprime positive integers and $p$ a
prime not divisible by $m + 1$, is the special case. The order condition already forces
$m \ge 1$, $m + 1$ prime and $m + 1 \nmid p$, and $p \mid d$ with $p \ne 1$ forces $a > 0$.
A composite $p$ is allowed: for $m = 6$, $p = 26 \equiv 5 \pmod 7$ is a primitive root,
although neither prime factor of $26$ is.

Source: Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive
Arithmetic Progression*, INTEGERS 26 (2026), Article A92, Proposition 6
(`integers-2026-A92-prop-6`). -/
public theorem arithProgPoly_irreducible_of_primitiveRoot {m a d p : ℕ}
    (hcop : Nat.Coprime a d) (hp : p ≠ 1) (hpd : p ∣ d)
    (hroot : orderOf (p : ZMod (m + 1)) = m) :
    Irreducible (∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have h10 : (1 : ZMod (0 + 1)) = 0 := by
        have := ZMod.natCast_self (0 + 1)
        rwa [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add] at this
      have hp1 : (p : ZMod (0 + 1)) = 1 := by
        rw [h10, ← mul_one (p : ZMod (0 + 1)), h10, mul_zero]
      have : orderOf (p : ZMod (0 + 1)) = 1 := orderOf_eq_one_iff.mpr hp1
      omega
    · exact h
  have hpow : (p : ZMod (m + 1)) ^ m = 1 := by
    have := pow_orderOf_eq_one (p : ZMod (m + 1)); rwa [hroot] at this
  have hprime : (m + 1).Prime := by
    apply lucas_primality (m + 1) (p : ZMod (m + 1))
    · simpa using hpow
    · intro q hq hqm
      simp only [Nat.add_sub_cancel] at hqm ⊢
      intro h
      have hdvd : m ∣ m / q := by
        have := orderOf_dvd_of_pow_eq_one h; rwa [hroot] at this
      have hpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq.pos
      have hlt : m / q < m := Nat.div_lt_self (by omega) hq.one_lt
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  have hpm : ¬ (m + 1) ∣ p := by
    intro h
    let : Fact (m + 1).Prime := ⟨hprime⟩
    have h0 : (p : ZMod (m + 1)) = 0 := (ZMod.natCast_eq_zero_iff p (m + 1)).mpr h
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  let : Fact (m + 1).Prime := ⟨hprime⟩
  have hp0 : p ≠ 0 := fun h ↦ hpm (h ▸ dvd_zero _)
  let f : ℤ[X] := ∑ i ∈ Finset.range (m + 1), C ((a : ℤ) + i * d) * X ^ (m - i)
  change Irreducible f
  have hcoeff (k : ℕ) (hk : k ≤ m) : f.coeff k = (a : ℤ) + (m - k : ℕ) * (d : ℤ) := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - k)]
    · rw [ite_eq_left (by omega : k = m - (m - k))]
    · intro i hi hne
      have hi' : i ≤ m := Finset.mem_range_succ_iff.mp hi
      exact ite_eq_right (by omega)
    · intro hnot
      exact (hnot (Finset.mem_range_succ_iff.mpr (Nat.sub_le ..))).elim
  have ha : a ≠ 0 := by
    rintro rfl
    have hd1 : d = 1 := (Nat.coprime_zero_left _).mp hcop
    exact hp (Nat.dvd_one.mp (hd1 ▸ hpd))
  have hfdeg : f.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le m i)
    · rw [hcoeff m le_rfl]
      simpa using ha
  have hlc : f.leadingCoeff = a := by
    rw [leadingCoeff, hfdeg, hcoeff m le_rfl]
    simp
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    have hdiv := (C_dvd_iff_dvd_coeff c f).mp hc
    have hca : c ∣ (a : ℤ) := by simpa [hcoeff m le_rfl] using hdiv m
    have hcad : c ∣ (a : ℤ) + (d : ℤ) := by
      have hm₁ : m - (m - 1) = 1 := by omega
      simpa [hcoeff (m - 1) (Nat.sub_le ..), hm₁] using hdiv (m - 1)
    exact hcop.isCoprime.isUnit_of_dvd' hca (by simpa using dvd_sub hcad hca)
  -- Over `ZMod ℓ` with `ℓ ∤ m + 1`, every divisor of `Φ_{m+1}` has degree divisible by the
  -- order of `ℓ` modulo `m + 1`.
  have hcyc (ℓ : ℕ) [Fact ℓ.Prime] (hℓq : ¬ ℓ ∣ m + 1) (P : (ZMod ℓ)[X]) :
      P ∣ cyclotomic (m + 1) (ZMod ℓ) → orderOf (ℓ : ZMod (m + 1)) ∣ P.natDegree := by
    refine UniqueFactorizationMonoid.induction_on_prime P ?_ ?_ ?_
    · intro hP
      exact absurd (zero_dvd_iff.mp hP) (cyclotomic_ne_zero _ _)
    · intro x hx _
      rw [natDegree_eq_zero_of_isUnit hx]
      exact dvd_zero _
    · intro x π hx hπ ih hP
      have hπd : π ∣ cyclotomic (m + 1) (ZMod ℓ) := dvd_of_mul_right_dvd hP
      have hxd : x ∣ cyclotomic (m + 1) (ZMod ℓ) := dvd_of_mul_left_dvd hP
      rw [natDegree_mul hπ.ne_zero hx]
      refine dvd_add ?_ (ih hxd)
      have hco : ℓ.Coprime (m + 1) :=
        (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hℓq
      have h := natDegree_of_dvd_cyclotomic_of_irreducible (f := 1) (p := ℓ)
        (by simp [ZMod.card]) hco hπd hπ.irreducible
      rw [← orderOf_units, ZMod.coe_unitOfCoprime, pow_one] at h
      rw [h]
  have hred (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ∣ p) (g : ℤ[X]) (hg : g ∣ f) :
      orderOf (ℓ : ZMod (m + 1)) ∣ g.natDegree := by
    let : Fact ℓ.Prime := ⟨hℓ⟩
    have hℓq : ¬ ℓ ∣ m + 1 := fun h ↦
      hpm ((Nat.prime_dvd_prime_iff_eq hℓ hprime).mp h ▸ hℓp)
    let ρ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
    have hℓd : ℓ ∣ d := hℓp.trans hpd
    have ha₀ : (a : ZMod ℓ) ≠ 0 := fun haz ↦
      (hℓ.coprime_iff_not_dvd.mp (hcop.symm.coprime_dvd_left hℓd))
        ((ZMod.natCast_eq_zero_iff a ℓ).mp haz)
    have hd₀ : (d : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff d ℓ).mpr hℓd
    have hmap : f.map ρ = C (a : ZMod ℓ) * cyclotomic (m + 1) (ZMod ℓ) := by
      dsimp only [f]
      rw [Polynomial.map_sum, cyclotomic_prime, Finset.mul_sum, ← Finset.sum_range_reflect
        (fun i ↦ C (a : ZMod ℓ) * X ^ i) (m + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      simp only [_root_.map_add, _root_.map_mul, _root_.map_natCast, hd₀, mul_zero, add_zero,
        Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := hg
    have hlead : ρ g.leadingCoeff ≠ 0 := by
      intro h0
      apply ha₀
      have h1 : ρ f.leadingCoeff = ρ g.leadingCoeff * ρ k.leadingCoeff := by
        rw [hk, leadingCoeff_mul, map_mul]
      rw [h0, zero_mul, hlc] at h1
      simpa [ρ] using h1
    rw [← (natDegree_map_eq_iff (f := ρ)).mpr (Or.inl hlead)]
    apply hcyc ℓ hℓq
    have hdvd : g.map ρ ∣ C (a : ZMod ℓ) * cyclotomic (m + 1) (ZMod ℓ) :=
      ⟨k.map ρ, by rw [← hmap, hk, Polynomial.map_mul]⟩
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha₀)).dvd_mul_left.mp hdvd
  have hkey (n : ℕ) : n ∣ p → ∀ g : ℤ[X], g ∣ f → orderOf (n : ZMod (m + 1)) ∣ g.natDegree := by
    refine induction_on_primes (motive := fun n ↦ n ∣ p → ∀ g : ℤ[X], g ∣ f →
      orderOf (n : ZMod (m + 1)) ∣ g.natDegree) ?_ ?_ ?_ n
    · intro h0
      exact absurd (Nat.eq_zero_of_zero_dvd h0) hp0
    · intro _ g _
      simp
    · intro ℓ n hℓ ih hdiv g hg
      push_cast
      exact ((Commute.all _ _).orderOf_mul_dvd_lcm).trans (Nat.lcm_dvd
        (hred ℓ hℓ (dvd_of_mul_right_dvd hdiv) g hg) (ih (dvd_of_mul_left_dvd hdiv) g hg))
  have unitOf (q : ℤ[X]) (hq : q ∣ f) (hq0 : q.natDegree = 0) : IsUnit q := by
    rw [eq_C_of_natDegree_eq_zero hq0] at hq ⊢
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hq)
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hfdeg
      omega
    have hg0 : g ≠ 0 := by rintro rfl; simp [hgh] at hf0
    have hh0 : h ≠ 0 := by rintro rfl; simp [hgh] at hf0
    have hsum : g.natDegree + h.natDegree = m := by
      rw [← hfdeg, hgh, natDegree_mul hg0 hh0]
    have hdg := hkey p dvd_rfl g (hgh ▸ dvd_mul_right _ _)
    rw [hroot] at hdg
    rcases Nat.eq_zero_or_pos g.natDegree with h0 | hpos
    · exact Or.inl (unitOf g (hgh ▸ dvd_mul_right _ _) h0)
    · have := Nat.le_of_dvd hpos hdg
      exact Or.inr (unitOf h (hgh ▸ dvd_mul_left _ _) (by omega))

end MetaMathlibExt
