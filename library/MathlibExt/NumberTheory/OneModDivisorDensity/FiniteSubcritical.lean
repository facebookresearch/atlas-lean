/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.Harmonic
public import MathlibExt.NumberTheory.OneModDivisorDensity.SiftedOmega
import MathlibExt.NumberTheory.OneModDivisorDensity.MarkedDivisor
import MathlibExt.NumberTheory.OneModDivisorDensity.PrimeReciprocals
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Finite upper bound for the density below the threshold

After discarding integers with too many prime factors in the cutoff, a divisor either is
small or has a prime factor above the fourth power of the modulus. In the latter case, remove
that prime before summing over the possible divisors of the remaining integer.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real ArithmeticFunction OneModDivisorDensityErdosProblem697Wanted

private def choices (L K n : ℕ) := if cardFactors (n.gcd L) ≤ K then (n.gcd L).divisors else ∅

private theorem choices_card {L : ℕ} (hL : 0 < L) (K n : ℕ) : (choices L K n).card ≤ 2 ^ K := by
  unfold choices
  split_ifs with h
  · apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [Nat.card_divisors (Nat.gcd_pos_of_pos_right n hL).ne', cardFactors_eq_sum_factorization,
      Finsupp.sum, Nat.support_factorization, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun p _ ↦ Nat.lt_two_pow_self
  · simp

private theorem omega_le_of_dvd {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) : cardFactors d ≤
    cardFactors n :=
  (Nat.primeFactorsList_sublist_of_dvd h hn).length_le

private theorem split_divisor {m X L n d K : ℕ} (hm : 2 ≤ m) (hL : 0 < L) (hd : 1 < d)
    (hX : d ≤ X) (hdL : d ∣ L) (hdn : d ∣ n) (hc : d ≡ 1 [MOD m])
    (hg : cardFactors (n.gcd L) ≤ K) : d ≤ (m ^ 4) ^ K ∨
      ∃ p ∈ (Ioc (m ^ 4) X).filter Nat.Prime, p ∣ n ∧ ∃ u ∈ choices L K (n / p),
        u * p ≡ 1 [MOD m] := by
  by_cases hsmall : ∀ p ∈ d.primeFactorsList, p ≤ m ^ 4
  · left
    have hcount := omega_le_of_dvd (Nat.dvd_gcd hdn hdL) (Nat.gcd_pos_of_pos_right n hL).ne'
    have hprod := d.primeFactorsList.prod_le_pow_length (m ^ 4) hsmall
    rw [Nat.prod_primeFactorsList (by omega)] at hprod
    exact hprod.trans (Nat.pow_le_pow_right (by positivity) (hcount.trans hg))
  · push Not at hsmall
    obtain ⟨p, hp, hlarge⟩ := hsmall
    obtain ⟨hp', hpd⟩ := (Nat.mem_primeFactorsList (by omega : d ≠ 0)).mp hp
    have hpn := hpd.trans hdn
    have hpl := Nat.le_of_dvd (by omega : 0 < d) hpd
    right
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlarge, hpl.trans hX⟩, hp'⟩, hpn, d / p, ?_, ?_⟩
    · have hder := Nat.gcd_dvd_gcd_of_dvd_left L (Nat.div_dvd_of_dvd hpn)
      simp only [choices, (omega_le_of_dvd hder (Nat.gcd_pos_of_pos_right n hL).ne').trans hg,
        ite_true]
      apply Nat.mem_divisors.mpr ⟨Nat.dvd_gcd _ ((Nat.div_dvd_of_dvd hpd).trans hdL),
        (Nat.gcd_pos_of_pos_right _ hL).ne'⟩
      obtain ⟨r, hr⟩ := hdn
      obtain ⟨u, he⟩ := hpd
      subst d
      subst n
      simp [Nat.mul_assoc, hp'.pos]
    · rwa [Nat.div_mul_cancel hpd]

private theorem inverse_class_bound {m : ℕ} (hm : 2 ≤ m) {X : ℝ} (hX : (m : ℝ) ^ 4 ≤ X) (u : ℕ) :
    (∑ p ∈ ((Ioc (m ^ 4) ⌊X⌋₊).filter Nat.Prime).filter (fun p ↦ u * p ≡ 1 [MOD m]), (p : ℝ)⁻¹) ≤
      4 / (m.totient : ℝ) * (1 + log (log X / log ((m : ℝ) ^ 4))) := by
  simpa only [← Nat.cast_pow, Nat.floor_natCast] using
    sum_inverse_prime_reciprocals_le hm (u := (m : ℝ) ^ 4) le_rfl hX u

open scoped Classical in
private theorem density_as_count (m Q : ℕ) (γ : ℝ) (hQ : 0 < Q)
    (hdQ : ∀ d : ℕ, 1 < d → (d : ℝ) < exp ((m : ℝ) ^ γ) → d ∣ Q) :
    oneModDensity m γ = ((range Q).filter (fun n ↦ n ∈ oneModDivisible m γ)).card / (Q : ℝ) := by
  rw [oneModDensity_eq_period hQ (fun d _ ↦ hdQ d)]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- **A finite subcritical bound.** Put $X=\exp(m^\alpha)$, $Z=\exp(m^\beta)$,
$K=\max(0,\lfloor u+v\rfloor)$, and $\mu=\sum_{p\le X}1/p$ over primes. If $m\ge2$,
$m^4\le X$, $m^{4K}<Z\le X$, and $t,v>0$, then $\delta(m,\alpha)$ is at most
$\delta(m,\beta)+\exp((e^t-1)\mu-tu)+1/v+
2^K (4/\varphi(m))(1+\log(\log X/\log(m^4)))$. -/
public theorem subcritical_finite_bound {m : ℕ} (hm : 2 ≤ m) (α β u : ℝ) {v t : ℝ}
    (hv : 0 < v) (ht : 0 < t)
    (hX : (m : ℝ) ^ 4 ≤ exp ((m : ℝ) ^ α)) (hβ : exp ((m : ℝ) ^ β) ≤ exp ((m : ℝ) ^ α))
    (hsmall : (((m ^ 4) ^ ⌊u + v⌋₊ : ℕ) : ℝ) < exp ((m : ℝ) ^ β)) :
    let X := exp ((m : ℝ) ^ α)
    oneModDensity m α ≤ oneModDensity m β +
      (exp ((exp t - 1) * (∑ p ∈ (⌊X⌋₊).primesLE, (p : ℝ)⁻¹) - t * u) + 1 / v) +
      (2 : ℝ) ^ ⌊u + v⌋₊ * (4 / (m.totient : ℝ) * (1 + log (log X / log ((m : ℝ) ^ 4)))) := by
  classical
  intro X
  let L := (⌊X⌋₊).factorial
  let Q := L * L
  let K := ⌊u + v⌋₊
  let s := (Ioc (m ^ 4) ⌊X⌋₊).filter Nat.Prime
  let M := 4 / (m.totient : ℝ) * (1 + log (log X / log ((m : ℝ) ^ 4)))
  let C (γ : ℝ) := (range Q).filter (fun n ↦ n ∈ oneModDivisible m γ)
  let E := (range Q).filter (fun n ↦ u + v < (cardFactors (n.gcd L) : ℝ))
  let F := (range Q).filter (fun n ↦ ∃ p ∈ s, p ∣ n ∧ ∃ a ∈ choices L K (n / p), a * p ≡ 1 [MOD m])
  have hL : 0 < L := Nat.factorial_pos _
  have hQ : 0 < Q := Nat.mul_pos hL hL
  have hLQ : L ∣ Q := dvd_mul_right ..
  have hfac {d : ℕ} (hd : 1 < d) (hx : (d : ℝ) < X) : d ∣ L :=
    Nat.dvd_factorial (by omega) (Nat.le_floor hx.le)
  have hδ (γ : ℝ) (hg : exp ((m : ℝ) ^ γ) ≤ X) : oneModDensity m γ = (C γ).card / (Q : ℝ) :=
    density_as_count m Q γ hQ (fun _ hd hx ↦ (hfac hd (hx.trans_le hg)).trans hLQ)
  have hsub : C α ⊆ (C β ∪ E) ∪ F := by
    intro n hn
    obtain ⟨hN, d, hc, hd, hx, hdn⟩ := mem_filter.mp hn
    by_cases he : u + v < (cardFactors (n.gcd L) : ℝ)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hN, he⟩))
    obtain h | h := split_divisor hm hL hd (Nat.le_floor hx.le) (hfac hd hx) hdn hc
      (Nat.le_floor (le_of_not_gt he))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hN, d, hc, hd, (Nat.cast_le.mpr h).trans_lt hsmall, hdn⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hN, h⟩)
  have hc : (C α).card ≤ (C β).card + E.card + F.card := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hpr : L.primeFactors = (⌊X⌋₊).primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hpd, _⟩ ↦ ⟨hp.dvd_factorial.mp hpd, hp⟩,
      fun ⟨hp, hp'⟩ ↦ ⟨hp', hp'.dvd_factorial.mpr hp, hL.ne'⟩⟩
  have he := gcd_factor_count_tail hL hQ hLQ u hv ht
  rw [hpr] at he
  have hm0 : 0 ≤ M := (sum_nonneg (fun p _ ↦ inv_nonneg.mpr (Nat.cast_nonneg p))).trans
    (sum_prime_reciprocals_mod_le hm (Nat.coprime_one_left m) le_rfl hX)
  have hf : (F.card : ℝ) / Q ≤ (2 : ℝ) ^ K * M := by
    apply marked_fraction_le hQ hL s _ (choices L K) _ _ hm0 (fun _ a _ ↦
      inverse_class_bound hm hX a)
    · intro p hp
      obtain ⟨hi, hp'⟩ := mem_filter.mp hp
      exact ⟨hp'.pos, mul_dvd_mul_right (hp'.dvd_factorial.mpr (mem_Ioc.mp hi).2 : p ∣ L) L⟩
    · intro n
      simp only [choices, ← Nat.gcd_rec L n, Nat.gcd_comm L n]
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hL)]
      calc
        _ ≤ ∑ _ ∈ range L, (2 : ℝ) ^ K := sum_le_sum fun n _ ↦ by exact_mod_cast choices_card hL K n
        _ = _ := by simp [mul_comm]
  rw [hδ α le_rfl, hδ β hβ]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg Q : 0 ≤ (Q : ℝ))).trans
  simp only [Nat.cast_add, add_div]
  exact add_le_add (add_le_add le_rfl he) hf

end MathlibExt.NumberTheory.OneModDivisorDensity
