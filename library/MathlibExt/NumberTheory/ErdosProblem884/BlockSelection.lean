/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import MathlibExt.NumberTheory.ErdosProblem884.PrimeSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short blocks of separated primes

Choose a dyadic block size and pigeonhole by the quotient on division by the window length.
The all-pairs energy allowance stays positive while the consecutive-gap cost can be made small.
-/

namespace MathlibExt.NumberTheory.ReciprocalDivisorGaps
open Finset

private theorem short_window {A : Finset ℕ} {L X r : ℕ} (hL : 0 < L) (hLX : L ≤ X)
    (ha : ∀ p ∈ A, p ≤ X) (hc : 2 * X * r ≤ A.card * L) :
    ∃ S ⊆ A, S.card = r ∧ ∀ p ∈ S, ∀ q ∈ S, q ≤ p + L := by
  let f := fun p : ℕ ↦ p / L
  have hm (p : ℕ) (hp : p ∈ A) : f p ∈ range (X / L + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha p hp)))
  have hmul : (X / L + 1) * L ≤ 2 * X := by
    rw [add_mul, one_mul]
    have h := Nat.div_mul_le_self X L
    omega
  have hcount : (X / L + 1) * r ≤ A.card := by
    apply (Nat.mul_le_mul_right_iff hL).mp
    calc
      _ = ((X / L + 1) * L) * r := by ac_rfl
      _ ≤ _ := (Nat.mul_le_mul_right r hmul).trans hc
  obtain ⟨k, _, hk⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hm
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ (by simpa using hcount)
  obtain ⟨S, hs, hr⟩ := exists_subset_card_eq hk
  refine ⟨S, hs.trans (filter_subset _ _), hr, fun p hp q hq ↦ ?_⟩
  have hp' := (mem_filter.mp (hs hp)).2
  have hq' := (mem_filter.mp (hs hq)).2
  change p / L = k at hp'
  change q / L = k at hq'
  have hpdiv := Nat.div_add_mod p L
  have hqdiv := Nat.div_add_mod q L
  rw [hp'] at hpdiv
  rw [hq'] at hqdiv
  have hrem := Nat.mod_lt q hL
  omega

/-- With a small total exponent, the binomial series is bounded by twice its linear term. -/
private theorem pow_one_add_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hn' : 2 * n * x ≤ 1 := by linarith
    have h := mul_le_mul_of_nonneg_right (ih hn') (show 0 ≤ 1 + x by linarith)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn' hx]


/-- A polynomial-size window around the primes has negligible width even after multiplying
`2*k` offsets and an old cofactor. -/
private theorem block_sizes {a k y t B M : ℕ} (hta : t ≤ a) (ha : 1 ≤ a) (hk : k = 2 ^ a)
    (hy : y = 2 ^ (a * k)) (hB : B ≤ t) (hM : 2 * M ≤ t) :
    t ≤ y ∧ B * a * k ^ 2 ≤ y ^ 512 ∧ 2 * M ≤ y ^ 256 ∧ 2 * (t * k) ≤ y ^ 256 ∧
      2 * (M * (B * a * k ^ 2) ^ (2 * k)) ≤ y ^ 256 := by
  have hak : a ≤ k := hk ▸ a.lt_two_pow_self.le
  have hk1 : 1 ≤ k := hk ▸ Nat.one_le_two_pow
  have hak' : a ≤ a * k := by simpa using Nat.mul_le_mul_left a hk1
  have hky : k ≤ y := by rw [hk, hy]; exact Nat.pow_le_pow_right (by decide) hak'
  have hakY : a * k ≤ y := hy ▸ (a * k).lt_two_pow_self.le
  have hy2 : 2 ≤ y := by
    rw [hy]
    change 2 ^ 1 ≤ 2 ^ (a * k)
    exact Nat.pow_le_pow_right (by decide) (ha.trans hak')
  have hty := hta.trans (hak.trans hky)
  have hwidth : B * a * k ^ 2 ≤ k ^ 4 := by
    calc _ ≤ (k * k) * k ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (hB.trans (hta.trans hak)) hak)
         _ = _ := by ring
  have hpow : (k ^ 4) ^ (2 * k) = y ^ 8 := by rw [hy, hk]; simp only [← pow_mul]; congr 1; ring
  have hm : 2 * M ≤ y := hM.trans hty
  have hden : t * k ≤ y := (Nat.mul_le_mul_right _ hta).trans hakY
  have hyp (i j : ℕ) (hij : i ≤ j) : y ^ i ≤ y ^ j := Nat.pow_le_pow_right (by omega) hij
  have hw4 : B * a * k ^ 2 ≤ y ^ 4 := hwidth.trans (Nat.pow_le_pow_left hky _)
  refine ⟨hty, hw4.trans (hyp 4 512 (by decide)), hm.trans (Nat.le_self_pow (by decide) _), ?_, ?_⟩
  · calc 2 * (t * k) ≤ y * y := Nat.mul_le_mul hy2 hden
         _ = y ^ 2 := by ring
         _ ≤ y ^ 256 := Nat.pow_le_pow_right (by omega) (by decide)
  · calc 2 * (M * (B * a * k ^ 2) ^ (2 * k)) = (2 * M) * (B * a * k ^ 2) ^ (2 * k) := by ac_rfl
         _ ≤ y * (k ^ 4) ^ (2 * k) := Nat.mul_le_mul hm (Nat.pow_le_pow_left hwidth _)
         _ = y ^ 9 := by rw [hpow]; ring
         _ ≤ y ^ 256 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem small_budget {k t K η : ℝ} (hk : 0 < k) (ht : 4 ≤ t) (hK : 0 ≤ K)
    (hη : 4 * K ≤ η * t) (r : ℕ) (hr : (r : ℝ) = 2 * k) :
    K * ((1 + (t * k)⁻¹) ^ r - 1) ≤ η := by
  have ht' : 0 < t := by linarith
  have hx : 2 * (r : ℝ) * (t * k)⁻¹ ≤ 1 := by rw [hr]; field_simp; nlinarith
  have hh := pow_one_add_le (by positivity) r hx
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_right hh 1) hK
  apply hb.trans
  rw [hr]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hη hk.le]


/-- Data used when adjoining a group of new primes to `M`. -/
public structure PrimeBlock (M : ℕ) where
  /-- The primes adjoined to the old integer. -/
  primes : Finset ℕ
  /-- Half the number of primes in this block. -/
  k : ℕ
  /-- Lower bound on the gap between distinct primes in the block. -/
  D : ℕ
  /-- Upper bound on the diameter of the block. -/
  L : ℕ
  /-- The half-size is positive. -/
  hk : 0 < k
  /-- The minimum spacing is positive. -/
  hD : 0 < D
  /-- The width bound is positive. -/
  hL : 0 < L
  /-- The block has twice its half-size many elements. -/
  card : primes.card = 2 * k
  /-- Each selected factor is prime. -/
  prime : ∀ p ∈ primes, p.Prime
  /-- The primes dominate the old integer, twice the spacing, and the centered-residue bound. -/
  large : ∀ p ∈ primes, 2 * M < p ∧ 2 * D ≤ p ∧ 2 * (M * L ^ primes.card) ≤ p
  /-- Positive differences between selected primes lie between the spacing and the width bound. -/
  mesh : ∀ p ∈ primes, ∀ q ∈ primes, p < q → D ≤ q - p ∧ q - p ≤ L

private theorem dense_arith {X c N a k B : ℝ} (hc : 4 ≤ c * B) (hX : 0 ≤ X) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hN : 0 ≤ N) (hd : c * X ≤ N * (a * k * Real.log 2)) :
    2 * X * (2 * k) ≤ N * (B * a * k ^ 2) := by
  have h1 := mul_le_mul_of_nonneg_right hd (mul_nonneg hB hk)
  have h2 := mul_le_mul_of_nonneg_right hc (mul_nonneg hX hk)
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)))
    (mul_nonneg hN (mul_nonneg hB (mul_nonneg ha (sq_nonneg k))))
  linarith

/-- There is a fixed positive lower bound on `k² log(k)/L`. For any old integer `M` and
nonnegative multiplier `K`, the block can simultaneously make its multiplied gap budget
at most any prescribed positive `η`. -/
public theorem prime_blocks : ∃ γ : ℝ, 0 < γ ∧ ∀ (M : ℕ) (K η : ℝ), 0 ≤ K → 0 < η →
    ∃ P : PrimeBlock M, γ ≤ (P.k : ℝ) ^ 2 * Real.log P.k / P.L ∧
      K * ((1 + (P.D : ℝ)⁻¹) ^ P.primes.card - 1) ≤ η := by
  obtain ⟨ε, c, hε, hc, Y, hsup⟩ := separated_supply
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  obtain ⟨B, hB⟩ := exists_nat_gt (4 / c)
  have hb' := (div_lt_iff₀ (mul_pos hε hl2)).mp hb
  have hB' := (div_lt_iff₀ hc).mp hB
  have hb1 : 0 < b := Nat.cast_pos.mp ((by positivity : 0 < 1 / (ε * Real.log 2)).trans hb)
  have hB1 : 0 < B := Nat.cast_pos.mp ((by positivity : 0 < 4 / c).trans hB)
  refine ⟨Real.log 2 / B, div_pos hl2 (Nat.cast_pos.mpr hB1), fun M K η hK hη ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (4 * K / η)
  let t := 4 + 2 * M + B + Y + T
  have ht4 : 4 ≤ t := by dsimp [t]; omega
  have ht : 0 < t := by omega
  have hTt : T ≤ t := by dsimp [t]; omega
  let a := b * t
  let k := 2 ^ a
  let y := 2 ^ (a * k)
  let L := B * a * k ^ 2
  let D := t * k
  let X := y ^ 512
  have hta : t ≤ a := by dsimp [a]; simpa using Nat.mul_le_mul_right t hb1
  have ha : 0 < a := lt_of_lt_of_le ht hta
  have hk : 0 < k := Nat.two_pow_pos _
  have hy1 : 0 < y := Nat.two_pow_pos _
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hB1 ha) (pow_pos hk _)
  obtain ⟨hty, hLX, hm, hD', hsize⟩ := block_sizes (y := y) (M := M) hta ha (show k=2 ^ a from rfl)
    rfl (show B ≤ t by dsimp [t]; omega) (by dsimp [t]; omega)
  have hlog : Real.log y = a * k * Real.log 2 := by
    dsimp only [y]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  have hDε : (D : ℝ) ≤ ε * Real.log y := by
    rw [hlog]
    dsimp only [D, a]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right hb'.le (show 0 ≤ (t : ℝ) * k by positivity)]
  let A := separated (y ^ 256) X D (y ^ 64)
  have hY : Y ≤ y := (show Y ≤ t by dsimp [t]; omega).trans hty
  have hN := hsup y hY D hDε
  change c * (y : ℝ) ^ 512 ≤ (A.card : ℝ) * Real.log y at hN
  rw [hlog] at hN
  have hcount : 2 * X * (2 * k) ≤ A.card * L := by
    dsimp only [X, L]
    exact_mod_cast dense_arith (by linarith : 4 ≤ c * (B : ℝ))
      (show 0 ≤ (y : ℝ) ^ 512 by positivity)
      (Nat.cast_nonneg k) (Nat.cast_nonneg B) (Nat.cast_nonneg a) (Nat.cast_nonneg A.card) hN
  obtain ⟨S, hS, hcard, hwin⟩ :=
    short_window hL hLX (fun p (hp : p ∈ A) ↦ (separated_spec hp).2.2) hcount
  let P : PrimeBlock M := {
    primes := S, k := k, D := D, L := L, hk := hk, hD := Nat.mul_pos ht hk, hL := hL,
    card := hcard, prime := fun p hp ↦ (separated_spec (hS hp)).1,
    large := fun p hp ↦ by
      have hp' := (separated_spec (hS hp)).2.1
      rw [hcard]
      exact ⟨hm.trans_lt hp', hD'.trans hp'.le, hsize.trans hp'.le⟩,
    mesh := fun p hp q hq hpq ↦ ⟨(separated_gap (Nat.pow_le_pow_right hy1 (by decide : 64 ≤ 256))
      (hS hp) (hS hq) hpq).le, Nat.sub_le_iff_le_add'.mpr (hwin p hp q hq)⟩ }
  refine ⟨P, ?_, ?_⟩
  · change _ ≤ (k : ℝ) ^ 2 * Real.log (2 ^ a : ℕ) / (B * a * k ^ 2 : ℕ)
    push_cast; rw [Real.log_pow]
    have h1 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have h2 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    have h3 : 0 < (B : ℝ) := Nat.cast_pos.mpr hB1
    field_simp
    exact le_rfl
  · change K * ((1 + ((t * k : ℕ) : ℝ)⁻¹) ^ S.card - 1) ≤ η
    rw [hcard]; push_cast
    have hη' := (div_lt_iff₀ hη).mp hT
    have hT' : (T : ℝ) ≤ t := by exact_mod_cast hTt
    apply small_budget (Nat.cast_pos.mpr hk) (by exact_mod_cast ht4) hK _ _ (by push_cast; rfl)
    nlinarith [mul_le_mul_of_nonneg_left hT' hη.le]

end MathlibExt.NumberTheory.ReciprocalDivisorGaps
