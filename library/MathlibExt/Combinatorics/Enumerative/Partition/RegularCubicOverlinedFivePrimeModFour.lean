/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedF3F5QuotientsTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Prime-power congruences modulo four for the regular cubic Euler quotient at level five

For primes at least five with Legendre symbol `(-15/p) = -1`, one family of
progressions has a generating series congruent to twice an Euler product times a
triangular series modulo four. The translated progressions vanish modulo four.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

namespace regularCubicOverlinedCount_five_prime_mod_four

noncomputable section

local notation "R" => ZMod 4
local notation "π₄" => PowerSeries.map (Int.castRingHom R)
local notation "π₂" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "E₂" => expand 2 two_ne_zero
local notation "E₄" => expand 4 (by decide)
local notation "E₅" => expand 5 (by decide)
local notation "signedSquares" => positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)

private abbrev f (k : ℕ) := π₄ (𝔣 k)
private def θ := 1 + 2 * π₄ signedSquares
private def oddTheta : ℤ⟦X⟧ := X * expand 8 (by decide) triangularThetaSeries

private lemma coeff_oddTheta (n : ℕ) :
    coeff n oddTheta = if Odd n ∧ IsSquare n then 1 else 0 := by
  have index (m : ℕ) : 8 * (m * (m + 1) / 2) + 1 = (2 * m + 1) ^ 2 := by
    have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    nlinarith
  cases n with
  | zero => simp [oddTheta]
  | succ n =>
    rw [oddTheta, X_mul, coeff_succ_mul_X, coeff_expand, coeff_triangularThetaSeries,
      ← ite_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨hd, hm⟩
      obtain ⟨m, _, he⟩ := Finset.mem_image.mp hm
      have hi := index m
      rw [he, Nat.mul_div_cancel' hd] at hi
      exact ⟨by rw [Nat.odd_iff]; omega, ⟨2 * m + 1, hi.trans (sq _)⟩⟩
    · rintro ⟨ho, hs⟩
      obtain ⟨a, ha⟩ := hs.exists_sq
      rw [ha, Nat.odd_pow_iff (by decide : 2 ≠ 0)] at ho
      obtain ⟨m, rfl⟩ := ho
      rw [← index] at ha
      have hn : n = 8 * (m * (m + 1) / 2) := by omega
      rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
      refine ⟨dvd_mul_right _ _, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, rfl⟩⟩
      have : m ≤ m * m := Nat.le_self_pow (by decide : 2 ≠ 0) m |>.trans_eq (sq m)
      rw [mul_add, mul_one]
      omega

private lemma unit_f (k : ℕ) (hk : 1 ≤ k := by decide) : IsUnit (f k) := by
  apply IsUnit.map π₄
  simp [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]

private lemma expand_f (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0 := by decide) :
    expand a ha (f b) = f (a * b) := by
  rw [f, ← map_expand, expand_qEulerProduct a b ha hb, f]

private lemma four_zero : (4 : R⟦X⟧) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C : R →+* R⟦X⟧) (show (4 : R) = 0 by decide)

private lemma theta_sq : θ ^ 2 = 1 := by
  unfold θ
  linear_combination (π₄ signedSquares + (π₄ signedSquares) ^ 2) * four_zero

private lemma theta_double : 2 * θ = 2 := by
  unfold θ
  linear_combination π₄ signedSquares * four_zero

private lemma euler_sq : f 1 ^ 2 = f 2 * θ := by
  rw [f, ← map_pow, qEulerProduct_square_theta_identity.1, qEulerProduct_square_theta_identity.2,
    map_mul, map_add, map_one, map_mul, map_ofNat]
  rfl

private lemma square_coeff (n : ℕ) :
    coeff n (2 * π₄ signedSquares) = if n ≠ 0 ∧ IsSquare n then 2 else 0 := by
  rw [coeff_ofNat_mul, coeff_map, coeff_positiveUnilateralSeries]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h.2.exists_sq
    have hm : m ≠ 0 := by rintro rfl; simp at h
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, map_pow, map_neg, map_one]
      rcases Nat.even_or_odd m with he | ho
      · rw [he.neg_one_pow, mul_one]
      · rw [ho.neg_one_pow]; decide
    · intro i _ hi
      exact ite_eq_right fun e => hi (by nlinarith)
    · intro hn
      exact (hn (Finset.mem_Icc.mpr ⟨by omega, Nat.le_self_pow (by decide) _⟩)).elim
  · rw [Finset.sum_eq_zero, map_zero, mul_zero]
    intro m hm
    have := (Finset.mem_Icc.mp hm).1
    exact ite_eq_right fun e => h ⟨by nlinarith, ⟨m, by rw [← e, sq]⟩⟩

private lemma theta_split : θ = E₄ θ + 2 * π₄ oddTheta := by
  unfold θ
  rw [map_add, map_one, add_assoc]
  congr 1
  ext n
  rw [map_add, square_coeff, coeff_ofNat_mul, coeff_map, coeff_oddTheta]
  by_cases hd : 4 ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have he : IsSquare (4 * m) ↔ IsSquare m := by
      constructor
      · rintro ⟨x, hx⟩
        have h2 : 2 ∣ x * x := by omega
        obtain ⟨y, rfl⟩ := (Nat.prime_two.dvd_mul.mp h2).elim id id
        exact ⟨y, by nlinarith⟩
      · rintro ⟨x, rfl⟩
        exact ⟨2 * x, by ring⟩
    rw [coeff_expand_mul, square_coeff]
    simp [he, show ¬Odd (4 * m) by rw [Nat.odd_iff]; omega]
  rw [coeff_expand_of_not_dvd _ _ _ hd, zero_add]
  by_cases hs : IsSquare n
  · have ho : Odd n := by
      obtain ⟨x, rfl⟩ := hs
      rcases Nat.even_or_odd x with ⟨m, rfl⟩ | h
      · exact (hd ⟨m * m, by ring⟩).elim
      exact h.mul h
    simp [ho, hs, show n ≠ 0 by omega]
  simp [hs]

-- Extract degrees divisible by d after clearing a denominator supported on those degrees.
private lemma extract_mul (d : ℕ) (hd : d ≠ 0) (D A : R⟦X⟧) (n : ℕ) :
    coeff n (D * mk fun m => coeff (d * m) A) = coeff (d * n) (expand d hd D * A) := by
  rw [← coeff_expand_mul d hd _ n, map_mul, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hs : i + j = d * n := Finset.mem_antidiagonal.mp hij
  by_cases hi : d ∣ i
  · have hj := (Nat.dvd_add_right hi).mp (hs.symm ▸ dvd_mul_right d n : d ∣ i + j)
    obtain ⟨m, rfl⟩ := hj
    simp only [coeff_expand_mul, coeff_mk]
  · simp only [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

private lemma odd_zero (B : R⟦X⟧) (n : ℕ) : coeff (2 * n) (E₂ B * X) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, coeff_succ_mul_X]
    exact coeff_expand_of_not_dvd _ _ _ (by omega)

private abbrev A := π₄ (mk (regularCubicOverlinedCount 5))
private abbrev A₄ := mk fun m => coeff (4 * m) A
private abbrev A₈ := mk fun m => coeff (2 * m) A₄

private lemma fifth_sq : f 5 ^ 2 = f 10 * E₅ θ := by
  have h := congrArg E₅ euler_sq
  rw [map_pow, map_mul, expand_f 5 1 (by decide), expand_f 5 2 (by decide)] at h
  exact h

private lemma series_eq : f 4 * A = f 20 * (θ * E₅ θ) := by
  have hg := congrArg π₄ (regularCubicOverlinedCount_generatingFunction (l := 5) (by decide))
  simp only [Nat.reduceMul, map_mul, map_pow] at hg
  change f 1 ^ 2 * f 4 * f 10 * A = f 2 * f 5 ^ 2 * f 20 at hg
  rw [euler_sq, fifth_sq] at hg
  apply ((unit_f 2).mul (unit_f 10)).mul_left_cancel
  linear_combination θ * hg - f 2 * f 4 * f 10 * A * theta_sq

private lemma fourth_eq : f 2 * f 5 * A₄ = f 1 * f 10 := by
  have hs : θ * E₅ θ = E₄ (θ * E₅ θ) + 2 * (π₄ oddTheta + E₅ (π₄ oddTheta)) := by
    have h5 := congrArg E₅ theta_split
    rw [map_add, map_mul, map_ofNat, ← expand_mul, expand_mul 4 (by decide) 5 (by decide)] at h5
    have ht := congrArg E₄ theta_double
    have ht' := congrArg E₅ theta_double
    simp only [map_mul, map_ofNat] at ht ht'
    rw [map_mul E₄]
    linear_combination E₅ θ * theta_split + E₄ θ * h5 + π₄ oddTheta * ht' +
      E₅ (π₄ oddTheta) * ht
  have ha : f 1 * A₄ = f 5 * (θ * E₅ θ) := by
    ext n
    rw [A₄, extract_mul 4 (by decide), show E₄ (f 1) = f 4 from expand_f 4 1 (by decide),
      series_eq, hs,
      ← show E₄ (f 5) = f 20 from expand_f 4 5 (by decide), mul_add, ← map_mul,
      map_add, coeff_expand_mul, ← hs, add_eq_left]
    have ho : π₄ oddTheta + E₅ (π₄ oddTheta) =
        E₂ (expand 4 (by decide) (π₄ triangularThetaSeries) +
          expand 20 (by decide) (π₄ triangularThetaSeries) * X ^ 2) * X := by
      rw [oddTheta, map_mul, map_X, map_expand, map_mul, expand_X, ← expand_mul,
        map_add, map_mul, map_pow, expand_X, ← expand_mul, ← expand_mul]
      norm_num
      ring
    rw [ho, show E₄ (f 5) = E₂ (E₂ (f 5)) from expand_mul 2 two_ne_zero 2 two_ne_zero _]
    rw [← mul_assoc, ← mul_assoc, ← show E₂ (2 : R⟦X⟧) = 2 by rw [map_ofNat],
      ← map_mul, ← map_mul, show 4 * n = 2 * (2 * n) by omega, odd_zero]
  have h5' := congrArg E₅ theta_sq
  rw [map_pow, map_one] at h5'
  apply (unit_f 1).mul_left_cancel
  linear_combination f 2 * f 5 * ha + f 2 * θ * E₅ θ * fifth_sq + f 2 * θ * f 10 * h5' -
    f 10 * euler_sq

-- In the dissection of f₁/f₅ the term carrying X contributes nothing in even degree.
private lemma eighth_eq : f 2 * f 20 * A₈ = f 4 * f 10 ^ 2 * E₅ θ := by
  have hd := congrArg π₄ f3_f5_quotients_two_dissection.2.2.2
  simp only [map_mul, map_pow, map_sub, map_X] at hd
  have h : E₂ (f 1 * f 2 * f 4 * f 5 ^ 2 * f 20) * A₄ =
      E₂ (f 1 * f 4 ^ 2 * f 10 ^ 3) - E₂ (f 2 ^ 3 * f 5 * f 20 ^ 2) * X := by
    simp only [map_mul, map_pow, expand_f 2 1 two_ne_zero, expand_f 2 2 two_ne_zero,
      expand_f 2 4 two_ne_zero, expand_f 2 5 two_ne_zero, expand_f 2 10 two_ne_zero,
      expand_f 2 20 two_ne_zero, Nat.reduceMul]
    apply (unit_f 5).mul_left_cancel
    linear_combination f 4 * f 8 * f 10 ^ 2 * f 40 * fourth_eq + hd
  have he : f 1 * f 2 * f 4 * f 5 ^ 2 * f 20 * A₈ = f 1 * f 4 ^ 2 * f 10 ^ 3 := by
    ext n
    rw [A₈, extract_mul 2 two_ne_zero, h, map_sub, coeff_expand_mul, odd_zero, sub_zero]
  rw [fifth_sq] at he
  have hs := congrArg E₅ theta_sq
  rw [map_pow, map_one] at hs
  apply (((unit_f 1).mul (unit_f 4)).mul (unit_f 10)).mul_left_cancel
  linear_combination E₅ θ * he - f 1 * f 2 * f 4 * f 10 * f 20 * A₈ * hs

private abbrev B := 𝔣 1 * expand 20 (by decide) triangularThetaSeries

private lemma odd_part : ∃ G : R⟦X⟧, A₈ = E₂ G + E₂ (2 * π₄ B) * X ^ 5 := by
  have hs := congrArg E₅ theta_split
  rw [map_add, map_mul, map_ofNat, ← expand_mul, oddTheta, map_mul, map_X,
    map_expand, map_mul, expand_X, ← expand_mul] at hs
  have h (k : ℕ) (hk : k ≠ 0) : 2 * f k ^ 2 = 2 * f (k * 2) := by
    have h1 : 2 * f 1 ^ 2 = 2 * f 2 := by rw [euler_sq, mul_left_comm, theta_double, mul_comm]
    have h2 := congrArg (expand k hk) h1
    rwa [map_mul, map_ofNat, map_pow, expand_f k 1 hk, mul_one, map_mul, map_ofNat,
      expand_f k 2 hk] at h2
  have h₂ : 2 * f 2 ^ 2 = 2 * f 4 := h 2 two_ne_zero
  have h₁₀ : 2 * f 10 ^ 2 = 2 * f 20 := h 10 (by decide)
  obtain ⟨U, hU⟩ := ((unit_f 1).mul (unit_f 10)).exists_right_inv
  refine ⟨U * (f 2 * f 5 ^ 2 * expand 10 (by decide) θ), ?_⟩
  apply ((unit_f 2).mul (unit_f 20)).mul_left_cancel
  have hu := congrArg E₂ hU
  rw [map_mul, map_mul, map_one, expand_f 2 1 two_ne_zero, expand_f 2 10 two_ne_zero] at hu
  rw [eighth_eq, hs, B, map_mul π₄, map_expand]
  simp only [map_mul, map_ofNat, map_pow, expand_f 2 2 two_ne_zero, expand_f 2 5 two_ne_zero,
    show E₂ (π₄ (𝔣 1)) = f 2 from expand_f 2 1 two_ne_zero, ← expand_mul, Nat.reduceMul] at hu ⊢
  linear_combination -f 4 * f 10 ^ 2 * expand 20 (by decide) θ * hu +
    expand 40 (by decide) (π₄ triangularThetaSeries) * X ^ 5 * (f 4 * h₁₀ - f 20 * h₂)

private lemma base_congruence (m : ℕ) :
    regularCubicOverlinedCount 5 (16 * m + 40) ≡ 2 * coeff m B [ZMOD 4] := by
  obtain ⟨G, hG⟩ := odd_part
  have h := congrArg (coeff (2 * m + 5)) hG
  rw [map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add, coeff_mul_X_pow,
    coeff_expand_mul, coeff_ofNat_mul] at h
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  simp only [A₈, A₄, A, coeff_mk, coeff_map, Int.coe_castRingHom,
    show 4 * (2 * (2 * m + 5)) = 16 * m + 40 by omega] at h
  rw [Int.cast_mul, Int.cast_ofNat, h]

-- The overall factor two lets us count representations in characteristic two.
private def squaresIn (d : ℕ) : (ZMod 2)⟦X⟧ :=
  mk fun n => if n % d = 1 ∧ IsSquare n then 1 else 0

private lemma pent_indicator : expand 24 (by decide) (π₂ (𝔣 1)) * X = squaresIn 24 := by
  have index (z : ℤ) : 24 * (pentagonal z : ℤ) + 1 = (6 * z - 1) ^ 2 := by
    linear_combination 12 * two_mul_natCast_pentagonal z
  ext n
  rw [squaresIn, coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X]
    by_cases h : 24 ∣ n
    · obtain ⟨m, rfl⟩ := h
      rw [coeff_expand_mul, coeff_map, qEulerProduct_one, Int.coe_castRingHom]
      by_cases hm : m ∈ Set.range pentagonal
      · obtain ⟨z, rfl⟩ := hm
        have hs : IsSquare (24 * pentagonal z + 1) := by
          rw [← Int.isSquare_natCast_iff]
          push_cast
          rw [index]
          exact IsSquare.sq _
        simp [hs, show (-1 : ZMod 2) = 1 by decide]
      · simp only [coeff_pentagonalSeries_eq_zero ℤ hm, Int.cast_zero]
        symm
        apply ite_eq_right
        rintro ⟨_, hs⟩
        rw [← Int.isSquare_natCast_iff] at hs
        obtain ⟨x, hx⟩ := hs.exists_sq
        push_cast at hx
        have h6 : x % 6 = 1 ∨ x % 6 = 5 := by
          have hsq : (x % 6) * (x % 6) % 6 = 1 := by rw [← Int.mul_emod, ← sq, ← hx]; omega
          have hlt := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
          have hn := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
          generalize x % 6 = a at *
          interval_cases a <;> norm_num at *
        apply hm
        let z := if x % 6 = 1 then (1 - x) / 6 else (1 + x) / 6
        have hz : (6 * z - 1) ^ 2 = x ^ 2 := by
          unfold z
          split
          · rw [show 6 * ((1 - x) / 6) - 1 = -x by omega, neg_sq]
          · rw [show 6 * ((1 + x) / 6) - 1 = x by omega]
        exact ⟨z, Int.natCast_inj.mp (by linarith [index z])⟩
    · rw [coeff_expand_of_not_dvd _ _ _ h, ite_eq_right (by omega)]

private abbrev normSeries := squaresIn 24 * expand 60 (by decide) (squaresIn 2)

private lemma norm_parity (m : ℕ) :
    coeff (24 * m + 61) normSeries = ((coeff m B : ℤ) : ZMod 2) := by
  have ho : squaresIn 2 = π₂ oddTheta := by
    ext n
    simp only [squaresIn, coeff_mk, coeff_map, coeff_oddTheta, Nat.odd_iff]
    split_ifs <;> simp
  have he : normSeries = expand 24 (by decide) (π₂ B) * X ^ 61 := by
    rw [normSeries, ← pent_indicator, ho, B, oddTheta, map_mul π₂, map_mul π₂,
      map_expand, map_expand, map_X, map_mul, expand_X, ← expand_mul, map_mul, ← expand_mul]
    norm_num
    ring
  rw [he, coeff_mul_X_pow, coeff_expand_mul, coeff_map, Int.coe_castRingHom]

private lemma descend_norm {p : ℕ} [Fact p.Prime] (h24 : p ^ 2 ≡ 1 [MOD 24])
    (hl : legendreSym p (-60) = -1) (k : ℕ) (hk : p ∣ k) :
    coeff k normSeries = coeff k (expand (p ^ 2) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      normSeries) := by
  have hp := (Fact.out : p.Prime).pos
  have scale (d : ℕ) (hd : d ∣ 24) (n : ℕ) :
      coeff (p ^ 2 * n) (squaresIn d) = coeff n (squaresIn d) := by
    have hm : p ^ 2 * n % d = n % d := by simpa [Nat.ModEq] using (h24.of_dvd hd).mul_right n
    have hs : IsSquare (p ^ 2 * n) ↔ IsSquare n := by
      rw [mul_comm]
      exact ⟨fun h => IsSquare.of_mul_right (by positivity) h (IsSquare.sq p),
        fun h => h.mul (IsSquare.sq p)⟩
    simp only [squaresIn, coeff_mk, hm, hs]
  have hc : p.Coprime 60 := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro h
    have hz : (60 : ZMod p) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 60 p).mpr h
    have := (legendreSym.eq_zero_iff p (-60)).mpr (by simp [hz])
    omega
  have scale60 (j : ℕ) : coeff (p ^ 2 * j) (expand 60 (by decide) (squaresIn 2)) =
      coeff j (expand 60 (by decide) (squaresIn 2)) := by
    by_cases hj : 60 ∣ j
    · obtain ⟨m, rfl⟩ := hj
      rw [mul_left_comm, coeff_expand_mul, coeff_expand_mul, scale 2 (by decide)]
    · have hn := mt (hc.symm.pow_right 2).dvd_of_dvd_mul_left hj
      rw [coeff_expand_of_not_dvd _ _ _ hn, coeff_expand_of_not_dvd _ _ _ hj]
  have support {d n : ℕ} (h : coeff n (squaresIn d) ≠ 0) : ∃ x : ℕ, n = x ^ 2 := by
    simp only [squaresIn, coeff_mk] at h
    exact (of_not_not fun hn => h (ite_eq_right hn) : n % d = 1 ∧ IsSquare n).2.exists_sq
  rw [normSeries, map_mul (expand (p ^ 2) _), coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  by_cases h : p ^ 2 ∣ i ∧ p ^ 2 ∣ j
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, scale 24 dvd_rfl, scale60]
  have hs : i + j = k := Finset.mem_antidiagonal.mp hij
  have hz : coeff i (squaresIn 24) * coeff j (expand 60 (by decide) (squaresIn 2)) = 0 := by
    by_contra hn
    obtain ⟨x, rfl⟩ := support (left_ne_zero_of_mul hn)
    have hj := right_ne_zero_of_mul hn
    obtain ⟨b, rfl⟩ : 60 ∣ j := by_contra fun hd => hj (coeff_expand_of_not_dvd _ _ _ hd)
    rw [coeff_expand_mul] at hj
    obtain ⟨y, rfl⟩ := support hj
    rw [← hs] at hk
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    push_cast at he
    have hy : (y : ZMod p) = 0 := by
      by_contra hny
      apply (legendreSym.eq_neg_one_iff p).mp hl
      refine ⟨(x : ZMod p) / y, ?_⟩
      push_cast
      field_simp
      linear_combination -he
    have hx : (x : ZMod p) = 0 := by simpa [hy] using he
    exact h ⟨pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hx) 2,
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hy) 2) _⟩
  rw [hz]
  rcases not_and_or.mp h with hi | hj
  · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero]

private lemma scale_norm {p : ℕ} [Fact p.Prime] (h24 : p ^ 2 ≡ 1 [MOD 24])
    (hl : legendreSym p (-60) = -1) (δ m : ℕ) :
    coeff (p ^ (2 * δ) * m) normSeries = coeff m normSeries := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [Nat.mul_succ, pow_add, mul_comm _ (p ^ 2), mul_assoc,
      descend_norm h24 hl _ (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _),
      coeff_expand_mul, ih]

-- Both progressions have the same shift. The second has an extra translation by 16k.
private lemma transfer (P n k : ℕ) (hP : P % 24 = 1) (a : ℤ)
    (ha : coeff (P * (24 * n + 61) + 24 * k) normSeries = (a : ZMod 2)) :
    regularCubicOverlinedCount 5 (16 * P * n + 16 * k + (122 * P - 2) / 3) ≡
      2 * a [ZMOD 4] := by
  let m := P * n + k + 61 * (P / 24)
  have hi : 16 * P * n + 16 * k + (122 * P - 2) / 3 = 16 * m + 40 := by
    unfold m
    rw [mul_assoc]
    omega
  have hj : P * (24 * n + 61) + 24 * k = 24 * m + 61 := by
    unfold m
    rw [mul_add P, mul_left_comm P 24, mul_comm P 61]
    omega
  rw [hj, norm_parity, ZMod.intCast_eq_intCast_iff] at ha
  rw [hi]
  exact (base_congruence m).trans (ha.mul_left' (c := 2))

private lemma clear_denominator (g : ℕ → ℤ) (a : ℤ)
    (h : ∀ m, g m ≡ a * coeff m B [ZMOD 4]) (n : ℕ) :
    coeff n (𝔣 20 * mk g) ≡ a * coeff n (𝔣 1 * 𝔣 40 ^ 2) [ZMOD 4] := by
  have hb : 𝔣 20 * B = 𝔣 1 * 𝔣 40 ^ 2 := by
    have ht := triangularThetaSeries_mul_pentagonal
    rw [← qEulerProduct_eq_expand 2 two_ne_zero, ← qEulerProduct_one] at ht
    have he := congrArg (expand 20 (by decide)) ht
    rw [map_mul, map_pow, expand_qEulerProduct 20 1 (by decide) one_ne_zero,
      expand_qEulerProduct 20 2 (by decide) two_ne_zero] at he
    rw [B, mul_left_comm, mul_comm (𝔣 20)]
    exact congrArg (𝔣 1 * ·) he
  have hg : π₄ (mk g) = π₄ (C a * B) := by
    ext i
    rw [coeff_map, coeff_map, coeff_mk, coeff_C_mul]
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (h i)
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  rw [← hb, ← coeff_C_mul, mul_left_comm (C a)]
  change (Int.castRingHom R) _ = (Int.castRingHom R) _
  rw [← coeff_map, ← coeff_map, map_mul, hg, ← map_mul]

end
end regularCubicOverlinedCount_five_prime_mod_four

open regularCubicOverlinedCount_five_prime_mod_four

/-- **Congruences modulo 4 for 5-regular cubic partitions with odd parts overlined.** Write
$f_k = \prod_{m \ge 1} (1 - q^{km})$ for the Euler products in the ring of integer power series
in $q$, and $a_5(n)$ for the $n$th coefficient of $f_2 f_5^2 f_{20} / (f_1^2 f_4 f_{10})$, the
number of $5$-regular cubic partitions of $n$ with odd parts overlined. Let $p \ge 5$ be a prime
with Legendre symbol $\left(\frac{-15}{p}\right) = -1$, let $s = (p - 1)/6$ if
$p \equiv 1 \pmod 6$ and $s = (-p - 1)/6$ otherwise, and let $\delta \ge 0$. Then, comparing
coefficients of power series in $q$,
$$
f_{20} \sum_{n \ge 0} a_5\left(16p^{2\delta+2} n + \frac{122p^{2\delta+2} - 2}{3}\right) q^n
\equiv 2 (-1)^{(\delta+1) s} f_1 f_{40}^2 \pmod{4},
$$
and for all $n \ge 0$ and $1 \le t \le p - 1$,
$$
a_5\left(16p^{2\delta+2} n + 16p^{2\delta+1} t + \frac{122p^{2\delta+2} - 2}{3}\right) \equiv 0
\pmod{4}.
$$

The divisions by $3$ are exact. With $\psi(q^{20}) = f_{40}^2 / f_{20}$, the first congruence is
the paper's $\sum_n a_5(\ldots) q^n \equiv 2 (-1)^{(\delta+1) s} f_1 \psi(q^{20}) \pmod{4}$
multiplied by $f_{20}$.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 10,
eqs. (80), (81) (`integers-2024-A101-thm-10`). -/
public theorem regularCubicOverlinedCount_five_prime_mod_four (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-15) = -1)
    (s : ℤ) (hs : s = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) (δ : ℕ) :
    (∀ n : ℕ, coeff n (𝔣 20 * PowerSeries.mk fun m =>
          regularCubicOverlinedCount 5
            (16 * p ^ (2 * δ + 2) * m + (122 * p ^ (2 * δ + 2) - 2) / 3)) ≡
        2 * (-1) ^ (((δ : ℤ) + 1) * s).natAbs * coeff n (𝔣 1 * 𝔣 40 ^ 2) [ZMOD 4]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 5 (16 * p ^ (2 * δ + 2) * n + 16 * p ^ (2 * δ + 1) * t +
          (122 * p ^ (2 * δ + 2) - 2) / 3) ≡ 0 [ZMOD 4] := by
  have h24 : p ^ 2 ≡ 1 [MOD 24] := by
    have hprime : p.Prime := Fact.out
    have h2 : ¬ 2 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 2 h; omega
    have h3 : ¬ 3 ∣ p := fun h => by have := hprime.eq_one_or_self_of_dvd 3 h; omega
    have hr : p % 6 = 1 ∨ p % 6 = 5 := by omega
    have hi : (p : ℤ) ^ 2 = (6 * s + 1) ^ 2 := by
      split at hs
      · rw [show 6 * s + 1 = (p : ℤ) by omega]
      · rw [show 6 * s + 1 = -(p : ℤ) by omega, neg_sq]
    have he : p ^ 2 = 24 * pentagonal (-s) + 1 := by
      apply Int.natCast_inj.mp
      push_cast
      rw [hi]
      linear_combination -12 * two_mul_natCast_pentagonal (-s)
    simp [he, Nat.ModEq]
  have hP : p ^ (2 * δ + 2) % 24 = 1 := by
    have h : p ^ (2 * (δ + 1)) ≡ 1 [MOD 24] := by
      simpa only [pow_mul, one_pow] using h24.pow (δ + 1)
    rw [Nat.mul_succ] at h
    exact h
  have h60 : legendreSym p (-(60 : ℤ)) = -1 := by
    have hn : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.cast_natCast, ne_eq,
        ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    rw [show -(60 : ℤ) = -15 * 2 ^ 2 by norm_num, legendreSym.mul,
      legendreSym.sq_one' p hn, hleg, mul_one]
  constructor
  · apply clear_denominator
    intro m
    rw [mul_assoc (2 : ℤ)]
    have he := scale_norm h24 h60 (δ + 1) (24 * m + 61)
    rw [Nat.mul_succ 2 δ] at he
    have ht := transfer _ m 0 hP ((-1) ^ (((δ : ℤ) + 1) * s).natAbs * coeff m B)
      (by simp only [mul_zero, add_zero, he, norm_parity, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul])
    simpa only [mul_zero, add_zero] using ht
  · intro n t ht htp
    let u := p * (24 * n + 61) + 24 * t
    have hnd : ¬ p ^ 2 ∣ p * u := by
      rw [sq, Nat.mul_dvd_mul_iff_left (show 0 < p by omega)]
      intro hu
      have h24' : ¬ p ∣ 24 := by
        intro hd
        have hm : p ^ 2 ≡ 1 [MOD p] := h24.of_dvd hd
        have hzero := (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p (by decide : 2 ≠ 0)))
        have := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans hzero)
        exact (Fact.out : p.Prime).not_dvd_one this
      have hd := (Nat.dvd_add_right (dvd_mul_right p (24 * n + 61))).mp hu
      have := Nat.le_of_dvd ht (((Fact.out : p.Prime).dvd_mul.mp hd).resolve_left h24')
      omega
    have hz : coeff (p * u) normSeries = 0 := by
      rw [descend_norm h24 h60 _ (dvd_mul_right p u), coeff_expand_of_not_dvd _ _ _ hnd]
    have hi : p ^ (2 * δ + 2) * (24 * n + 61) + 24 * (p ^ (2 * δ + 1) * t) =
        p ^ (2 * δ) * (p * u) := by
      unfold u
      rw [pow_add, pow_add]
      ring
    rw [mul_assoc 16 (p ^ (2 * δ + 1)) t]
    simpa only [mul_zero] using transfer _ n (p ^ (2 * δ + 1) * t) hP 0
      (by rw [hi, scale_norm h24 h60, hz, Int.cast_zero])

end MetaMathlibExt
