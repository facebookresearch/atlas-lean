/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.DyadicBlocks
public import MathlibExt.NumberTheory.ErdosProblem851.Average
import Mathlib.Tactic

/-! # Sifting one or two shifts by powers of two -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun

/-- **Sieve primes.** For natural numbers $y,J$, these are the primes $y<p\le 2^{2^J}$. -/
@[expose] public def sievePrimes (y J : ℕ) : Finset ℕ := (Nat.primesLE (cutoff J)).filter (y < ·)

/-- **One-shift sieve density.** For the primes $y<p\le 2^{2^J}$, take the product of $1-1/p$. -/
@[expose] public noncomputable def volume (y J : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes y J, (1 - (p : ℝ)⁻¹)

/-- **Shift survivors.** Among $0\le m<N$, keep those not congruent to $a$ modulo any prime
$y<p\le 2^{2^J}$. No order relation between $m$ and $a$ is required. -/
@[expose] public def sift (N y J a : ℕ) : Finset ℕ :=
  (range N).filter fun m ↦ ∀ p ∈ sievePrimes y J, ¬ m ≡ a [MOD p]

/-- **One-shift bounds.** With $y\ge2$, $Z=2^{2^J}$, $E=Z^{8(b+2)}$, and
$\delta=e^{288}/2^b\le1$, the number of shift survivors lies between
$N(1-\delta-2\delta e^\delta)V-(2J+1)E$ and $Ne^\delta V+E$, uniformly in the shift. -/
public theorem card_sift_bounds (N J b y a : ℕ) (hy : 2 ≤ y) (hδ : Real.exp 288 / 2 ^ b ≤ 1) :
    let δ := Real.exp 288 / 2 ^ b
    let E := (cutoff J : ℝ) ^ (8 * (b + 2))
    N * (1 - δ - 2 * δ * Real.exp δ) * volume y J - (2 * (J : ℝ) + 1) * E ≤
      ((sift N y J a).card : ℝ) ∧ ((sift N y J a).card : ℝ) ≤ N * Real.exp δ * volume y J + E := by
  have h := dyadic_sieve_bounds N J b y hy (fun p ↦ {(a : ZMod p)}) (by simp) hδ
  simpa [sift, volume, sievePrimes, one_div, ZMod.natCast_eq_natCast_iff] using h

private theorem shift_eq_iff {p l k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hlk : l < k) :
    ((2 ^ l : ℕ) : ZMod p) = ((2 ^ k : ℕ) : ZMod p) ↔ p ∣ 2 ^ (k - l) - 1 := by
  have he : (2 : ℕ) ^ k = 2 ^ l * 2 ^ (k - l) := by rw [← pow_add, Nat.add_sub_of_le hlk.le]
  have hcop : p.Coprime (2 ^ l) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right _
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) hlk.le), he,
    ← Nat.mul_sub_one, hcop.dvd_mul_left]

private theorem local_product_le {y J l k : ℕ} (hy : 2 ≤ y) (hlk : l < k) :
    (∏ p ∈ sievePrimes y J,
      (1 - (({((2 ^ l : ℕ) : ZMod p), ((2 ^ k : ℕ) : ZMod p)} : Finset _).card : ℝ) / p)) ≤
      volume y J ^ 2 * correction y (2 ^ (k - l) - 1) := by
  classical
  let m := 2 ^ (k - l) - 1
  have hm : m ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))).ne'
  let c (p : ℕ) : ℝ := if p ∣ m then 1 + (((p - 1 : ℕ) : ℝ)⁻¹) else 1
  have hp {p : ℕ} (h : p ∈ sievePrimes y J) := Nat.prime_of_mem_primesLE (mem_filter.mp h).1
  have hcor : ∏ p ∈ sievePrimes y J, c p ≤ correction y m := by
    simp only [c, ← prod_filter, correction]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p h
      obtain ⟨hh, hd⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp hh, hd, hm⟩, (mem_filter.mp hh).2⟩
    · intro p _; positivity
    · intro p _ _; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (p - 1))]
  calc
    _ ≤ ∏ p ∈ sievePrimes y J, ((1 - (p : ℝ)⁻¹) ^ 2 * c p) := by
      apply prod_le_prod₀
      · intro p hh
        have he : 2 < p := hy.trans_lt (mem_filter.mp hh).2
        have hcard : ({((2 ^ l : ℕ) : ZMod p), ((2 ^ k : ℕ) : ZMod p)} : Finset _).card ≤ 2 :=
          card_le_two
        have hr : (2 : ℝ) ≤ p := by exact_mod_cast he.le
        exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < p)).mpr
          ((Nat.cast_le.mpr hcard).trans hr))
      · intro p hh
        have he : 2 < p := hy.trans_lt (mem_filter.mp hh).2
        have hreal : (2 : ℝ) < p := by exact_mod_cast he
        have heq := shift_eq_iff (hp hh) he hlk
        by_cases hd : p ∣ m
        · simp only [heq.mpr hd, insert_eq_of_mem, mem_singleton, card_singleton, Nat.cast_one,
            c, hd, ite_true, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          have hpos : 0 < (p : ℝ) - 1 := by linarith
          apply le_of_eq
          field_simp [hpos.ne', (show (0 : ℝ) < p by linarith).ne']
          ring
        · simp only [card_pair (mt heq.mp hd), Nat.cast_ofNat, c, hd, ite_false,
            mul_one, div_eq_mul_inv]
          nlinarith [sq_nonneg (p : ℝ)⁻¹]
    _ = volume y J ^ 2 * ∏ p ∈ sievePrimes y J, c p := by rw [prod_mul_distrib, prod_pow, volume]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcor (sq_nonneg _)

/-- **Two-shift upper bound.** For $l<k$ and the same sieve cutoffs $y\ge2$, $Z=2^{2^J}$,
$\delta=e^{288}/2^b\le1$, the number surviving both shifts $2^l,2^k$ is at most
$Ne^\delta V^2\prod_{p\mid 2^{k-l}-1,\ p>y}(1+1/(p-1))+Z^{8(b+2)}$. -/
public theorem card_sift_inter_le (N J b y : ℕ) {l k : ℕ} (hy : 2 ≤ y) (hlk : l < k)
    (hδ : Real.exp 288 / 2 ^ b ≤ 1) :
    (((sift N y J (2 ^ l)) ∩ (sift N y J (2 ^ k))).card : ℝ) ≤
      N * Real.exp (Real.exp 288 / 2 ^ b) * (volume y J ^ 2 * correction y (2 ^ (k - l) - 1)) +
        (cutoff J : ℝ) ^ (8 * (b + 2)) := by
  let A (p : ℕ) : Finset (ZMod p) := {((2 ^ l : ℕ) : ZMod p), ((2 ^ k : ℕ) : ZMod p)}
  have hs := (dyadic_sieve_bounds N J b y hy A (fun _ _ ↦ card_le_two) hδ).2
  have he : ((sift N y J (2 ^ l)) ∩ (sift N y J (2 ^ k))) = (range N).filter
      (fun n : ℕ ↦ ∀ p ∈ sievePrimes y J, (n : ZMod p) ∉ A p) := by
    ext n
    simp only [sift, A, mem_inter, mem_filter, mem_insert, mem_singleton, not_or,
      ZMod.natCast_eq_natCast_iff]
    grind
  rw [he]
  apply hs.trans
  gcongr
  exact local_product_le hy hlk

end MathlibExt.NumberTheory.Romanoff
