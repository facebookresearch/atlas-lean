/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.TopPrime
import MathlibExt.NumberTheory.OneModDivisorDensity.PrimeReciprocals
import MathlibExt.NumberTheory.OneModDivisorDensity.MarkedDivisor
import MathlibExt.NumberTheory.OneModDivisorDensity.Concentration
import MathlibExt.NumberTheory.OneModDivisorDensity.Periodic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith

/-!
# Finite lower bound for one-modulus divisor density

Failure requires an atypical small-prime count, absence of a top prime, or a top prime in an
uncovered class. The last contribution uses the mean number of uncovered classes.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset Real OneModDivisorDensityErdosProblem697Wanted

/-- **Primes in a real interval.** The primes $p$ satisfying $Y<p\le Z$ form a finite set. -/
@[expose] public noncomputable def intervalPrimes (Y Z : ℝ) := (Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime

private theorem prime_prod_dvd_fac {s : Finset ℕ} {N : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    (∏ p ∈ s, p) ∣ N.factorial :=
  Finset.prod_primes_dvd N.factorial (fun p hp ↦ (hs p hp).1.prime)
    (fun p hp ↦ (hs p hp).1.dvd_factorial.mpr (hs p hp).2)

/-- **Finite bound for missing one-modulus divisors.** Let $m\ge2$, $m^4\le Y\le Z\le X$
where $X=\exp(m^\alpha)$, and suppose $ZY^v<X$. Let $\mu$ sum $1/p$ over primes $p\le Y$
coprime to $m$, and $\nu$ sum $1/q$ over primes $Y<q\le Z$. For real $u$ and $t<0$, the
failure density $1-\delta(m,\alpha)$ is at most the sum of the two bounds
$\exp((e^t-1)\mu-tu)$ and $\exp((e-1)\mu-v)$, plus $\exp((e^{-1}-1)\nu)$ and
$4\varphi(m)e^{10}(2+\log m)(1+\log(\log Z/\log Y))/2^u$. -/
public theorem supercritical_finite_bound {m : ℕ} (hm : 2 ≤ m) {α Y Z u v t : ℝ} (ht : t < 0)
    (hY : (m : ℝ) ^ 4 ≤ Y) (hYZ : Y ≤ Z) (hZ : Z ≤ exp ((m : ℝ) ^ α))
    (hsize : Z * Y ^ v < exp ((m : ℝ) ^ α)) :
    let μ := ∑ p ∈ reducedPrimes m Y, (p : ℝ)⁻¹
    let ν := ∑ p ∈ intervalPrimes Y Z, (p : ℝ)⁻¹
    1 - oneModDensity m α ≤ exp ((exp t - 1) * μ - t * u) + exp ((exp 1 - 1) * μ - v) +
      exp ((exp (-1) - 1) * ν) + 4 * m.totient * exp 10 * (2 + log m) *
        (1 + log (log Z / log Y)) / exp (u * log 2) := by
  classical
  intro μ ν
  let X := exp ((m : ℝ) ^ α)
  let L := (⌊X⌋₊).factorial
  let Q := L * L
  let s := reducedPrimes m Y
  let T := intervalPrimes Y Z
  let H := exp (u * log 2)
  let U := missingAbove m s H
  let k (n : ℕ) : ℝ := (s.filter (· ∣ n)).card
  let j (n : ℕ) : ℝ := (T.filter (· ∣ n)).card
  let C := (range Q).filter (fun n ↦ n ∈ oneModDivisible m α)
  let A := (range Q).filter (fun n ↦ t * u ≤ k n * t)
  let B := (range Q).filter (fun n ↦ 1 * v ≤ k n * 1)
  let E := (range Q).filter (fun n ↦ 0 ≤ j n * (-1))
  let F := (range Q).filter (fun n ↦ ∃ q ∈ T, q ∣ n ∧ ∃ a ∈ U (n / q), a * q ≡ 1 [MOD m])
  have hL : 0 < L := Nat.factorial_pos _
  have hQ : 0 < Q := Nat.mul_pos hL hL
  have hLQ : L ∣ Q := dvd_mul_right ..
  have hH : 0 < H := exp_pos _
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) m)
  have hY3 : 3 ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm2 4]
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ≤ ⌊X⌋₊ := by
    obtain ⟨h, _⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE h, (Nat.mem_primesLE.mp h).1.trans (Nat.floor_le_floor
      (hYZ.trans hZ))⟩
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≤ ⌊X⌋₊ := by
    obtain ⟨hi, h⟩ := mem_filter.mp hp
    exact ⟨h, (mem_Ioc.mp hi).2.trans (Nat.floor_le_floor hZ)⟩
  have hsL : (∏ p ∈ s, p) ∣ L := prime_prod_dvd_fac hs
  have hTL : (∏ p ∈ T, p) ∣ L := prime_prod_dvd_fac hT
  have hδ : oneModDensity m α = C.card / (Q : ℝ) := by
    rw [oneModDensity_eq_period hQ (fun d _ hd hx ↦
      (Nat.dvd_factorial (by omega) (Nat.le_floor hx.le)).trans hLQ)]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [C, and_comm]
  have hsub : (range Q) \ C ⊆ ((A ∪ B) ∪ E) ∪ F := by
    intro n hn
    obtain ⟨hN, hn'⟩ := mem_sdiff.mp hn
    by_cases ha : t * u ≤ k n * t
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hN, ha⟩)))
    by_cases hb : 1 * v ≤ k n * 1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hN, hb⟩)))
    by_cases he : 0 ≤ j n * (-1)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hN, he⟩))
    have hne : (T.filter (· ∣ n)).Nonempty := by
      by_contra h
      have h0 : j n = 0 := by simp [j, not_nonempty_iff_eq_empty.mp h]
      simp [h0] at he
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hqT, hd⟩ := mem_filter.mp hq
    obtain ⟨hi, hpr⟩ := mem_filter.mp hqT
    have hlo := (Nat.floor_lt (show 0 ≤ Y by linarith)).mp (mem_Ioc.mp hi).1
    have hhi := (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans (Nat.floor_le (by linarith : 0 ≤ Z))
    have hu : u ≤ k n := by nlinarith [lt_of_not_ge ha]
    have heH : H ≤ (2 : ℝ) ^ (s.filter (· ∣ n)).card := by
      calc
        H ≤ exp (k n * log 2) :=
          exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (log_pos one_lt_two).le)
        _ = _ := by rw [show k n = ((s.filter (· ∣ n)).card : ℝ) from rfl, exp_nat_mul,
          exp_log (by norm_num)]
    refine mem_union_right _ (mem_filter.mpr ⟨hN, q, hqT, hd, ?_⟩)
    exact exists_missing_of_top hm (hpow.trans hY) hpr hlo hhi hd
      (by simpa using (lt_of_not_ge hb).le) heH
      hsize (fun h ↦ hn' (mem_filter.mpr ⟨hN, h⟩))
  have hcards := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le A B) _)) _))
  have hA := prime_divisor_count_tail (fun p hp ↦ (hs p hp).1) hQ (hsL.trans hLQ) (t * u) t
  have hB := prime_divisor_count_tail (fun p hp ↦ (hs p hp).1) hQ (hsL.trans hLQ) (1 * v) 1
  have hE := prime_divisor_count_tail (fun p hp ↦ (hT p hp).1) hQ (hTL.trans hLQ) 0 (-1)
  let M := 4 / (m.totient : ℝ) * (1 + log (log Z / log Y))
  have hM : 0 ≤ M := (sum_nonneg (fun p _ ↦ inv_nonneg.mpr (Nat.cast_nonneg p))).trans
    (sum_prime_reciprocals_mod_le hm (Nat.coprime_one_left m) hY hYZ)
  have hF : (F.card : ℝ) / Q ≤ ((m.totient : ℝ) ^ 2 * exp 10 * (2 + log m) / H) * M := by
    apply marked_fraction_le hQ hL T _ U _ (mean_missingAbove_le hm hL hY3 hH hsL) hM
      (fun _ a _ ↦ sum_inverse_prime_reciprocals_le hm hY hYZ a)
    · intro p hp
      exact ⟨(hT p hp).1.pos, mul_dvd_mul_right (Nat.dvd_factorial (hT p hp).1.pos
        (hT p hp).2 : p ∣ L) L⟩
    · intro n
      have hf : s.filter (· ∣ n % L) = s.filter (· ∣ n) := by
        apply filter_congr
        intro p hp
        exact (Nat.mod_modEq n L).dvd_iff (Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2)
      simp only [U, missingAbove, hf]
  have hfrac : 1 - oneModDensity m α ≤ A.card / (Q : ℝ) + B.card / (Q : ℝ) + E.card /
    (Q : ℝ) + F.card / (Q : ℝ) := by
    rw [hδ, ← add_div, ← add_div, ← add_div, sub_le_iff_le_add, ← add_div,
      le_div_iff₀ (Nat.cast_pos.mpr hQ), one_mul]
    have he := card_sdiff_add_card_eq_card (filter_subset (fun n ↦
      n ∈ oneModDivisible m α) (range Q))
    rw [card_range] at he
    change ((range Q) \ C).card + C.card = Q at he
    exact_mod_cast (show Q ≤ A.card + B.card + E.card + F.card + C.card by omega)
  apply hfrac.trans
  apply add_le_add (add_le_add (add_le_add hA (by simpa only [one_mul, B, k, μ, s] using hB))
    (by simpa only [sub_zero, E, j, ν, T] using hE))
  apply hF.trans_eq
  dsimp only [M, H]
  have hφ : (m.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  field_simp [hφ]

end MathlibExt.NumberTheory.OneModDivisorDensity
