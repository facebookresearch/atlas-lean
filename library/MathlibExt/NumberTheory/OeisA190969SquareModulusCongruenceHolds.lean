/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
NOTICE.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers the new proof, integration, and adaptation changes.
Original upstream statement declarations retain their original notice and license above.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The square-modulus sum for OEIS A190969

For each odd prime `p`, `squareModulusCongruence_holds` proves that the weighted sum
`modularSum p 2` vanishes modulo `p²`. The recurrence comes from powers of a root of
`ω² = 5ω - 8`. A double coefficient extraction writes an auxiliary sum in the quadratic algebra
as the square of a shifted Legendre polynomial, with `modularSum p 2` as its
`ω`-coefficient (`sum_eq_im`). Landen's transformation at two conjugate arguments
shows that this square is fixed by conjugation, forcing its `ω`-coefficient to vanish.

Mathematical source: https://oeis.org/A190969.
OEIS entry credits: _Vladimir Joseph Stephan Orlovsky_, May 24 2011.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA190969Wanted

/-- a(0) = 0, a(1) = 1 and a(n + 2) = 5a(n + 1) − 8a(n): the sequence OEIS A190969. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 5 * a (n + 1) - 8 * a n

/-- ∑_{k<p} a(4k) C(2k,k)³ ((−4096)^k)⁻¹ in `ZMod (p^e)`, with `ZMod`'s inverse. For an odd prime p
the power is a unit (`denominator_isUnit`), so this is the reduction modulo p^e of the rational sum
∑_{k<p} a(4k) C(2k,k)³/(−4096)^k. -/
def modularSum (p e : ℕ) : ZMod (p ^ e) :=
  ∑ k ∈ Finset.range p,
    (a (4 * k) : ZMod (p ^ e)) * (Nat.choose (2 * k) k : ZMod (p ^ e)) ^ 3 *
      (((-4096 : ℤ) : ZMod (p ^ e)) ^ k)⁻¹

/-- For a prime p ≠ 2 and all e and k, (−4096)^k is a unit in `ZMod (p^e)`. -/
theorem denominator_isUnit (p e k : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    IsUnit (((-4096 : ℤ) : ZMod (p ^ e)) ^ k) := by
  have htwo : ¬ p ∣ 2 := fun h =>
    hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hcop : Nat.Coprime 4096 (p ^ e) := by
    simpa using (hp.coprime_pow_of_not_dvd htwo).pow_left 12
  have hunit : IsUnit ((4096 : ℕ) : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime 4096 (p ^ e)).mpr hcop
  have hneg : IsUnit ((-4096 : ℤ) : ZMod (p ^ e)) := by
    simpa using hunit.neg
  exact hneg.pow k

/-- Zhi-Wei Sun, March 13, 2013: the first, modulo-square, claim: for every odd prime p,
`modularSum p 2 = 0`, that is, ∑_{k<p} a(4k) C(2k,k)³/(−4096)^k ≡ 0 (mod p²). -/
def squareModulusCongruence : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → modularSum p 2 = 0

private theorem sum_to_midpoint (p : ℕ) (hp : p.Prime) :
    modularSum p 2 = ∑ k ∈ Finset.range (p / 2 + 1),
      (a (4 * k) : ZMod (p ^ 2)) * (Nat.choose (2 * k) k : ZMod (p ^ 2)) ^ 3 *
        (((-4096 : ℤ) : ZMod (p ^ 2)) ^ k)⁻¹ := by
  unfold modularSum
  symm
  have htwo := hp.two_le
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k hk hlarge
  simp only [Finset.mem_range] at hk hlarge
  have hdiv : p ∣ Nat.choose (2 * k) k :=
    hp.dvd_choose (by omega) (by omega) (by omega)
  have hcube : (Nat.choose (2 * k) k : ZMod (p ^ 2)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hdiv 3)
  rw [hcube, mul_zero, zero_mul]

private theorem im_algebraMap_mul {R : Type*} [CommRing R] {u v : R}
    (r : R) (z : QuadraticAlgebra R u v) :
    (algebraMap R (QuadraticAlgebra R u v) r * z).im = r * z.im := by
  rw [← Algebra.smul_def, QuadraticAlgebra.im_smul, smul_eq_mul]

open scoped QuadraticAlgebra in
private theorem im_omega_pow (R : Type*) [CommRing R] (n : ℕ) :
    ((ω : QuadraticAlgebra R (-8) 5) ^ n).im = (a n : R) := by
  let A := QuadraticAlgebra R (-8) 5
  let w : A := QuadraticAlgebra.omega
  let C := algebraMap R A
  have hw : w ^ 2 = C 5 * w - C 8 := by
    ext <;> simp [A, w, C, pow_two]
  change (w ^ n).im = (a n : R)
  induction n using Nat.twoStepInduction with
  | zero => simp [a]
  | one => simp [a, w]
  | more n ih₀ ih₁ =>
    have he : w ^ (n + 2) = C 5 * w ^ (n + 1) - C 8 * w ^ n := by
      rw [pow_add w n 2, hw, mul_sub, pow_succ w n]
      ring
    have him (r : R) (z : A) : (C r * z).im = r * z.im :=
      im_algebraMap_mul (u := (-8 : R)) (v := (5 : R)) r z
    rw [he, QuadraticAlgebra.im_sub, him, him, ih₁, ih₀]
    change _ = ((5 * a (n + 1) - 8 * a n : ℤ) : R)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

open scoped QuadraticAlgebra in
private theorem sum_eq_im (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    modularSum p 2 =
      (∑ k ∈ Finset.range (p / 2 + 1),
        (Nat.choose (2 * k) k : QuadraticAlgebra (ZMod (p ^ 2)) (-8) 5) ^ 3 *
          ((ω : QuadraticAlgebra (ZMod (p ^ 2)) (-8) 5) ^ 4 *
            algebraMap (ZMod (p ^ 2)) _ (((-4096 : ℤ) : ZMod (p ^ 2))⁻¹)) ^ k).im := by
  let R := ZMod (p ^ 2)
  let A := QuadraticAlgebra R (-8) 5
  let C := algebraMap R A
  let w : A := QuadraticAlgebra.omega
  let d := ((-4096 : ℤ) : R)
  rw [sum_to_midpoint p hp, ← QuadraticAlgebra.imₗ_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd : (d ^ k)⁻¹ = d⁻¹ ^ k := by
    have hu : IsUnit d := by
      simpa only [pow_one] using denominator_isUnit p 2 1 hp hodd
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_pow, ZMod.mul_inv_of_unit d hu, one_pow]
  rw [hd, QuadraticAlgebra.imₗ_apply, mul_pow, ← pow_mul, ← map_pow]
  change (a (4 * k) : R) * (Nat.choose (2 * k) k : R) ^ 3 * d⁻¹ ^ k =
    ((Nat.choose (2 * k) k : A) ^ 3 * (w ^ (4 * k) * C (d⁻¹ ^ k))).im
  rw [← map_natCast C, ← map_pow]
  have him (r : R) (z : A) : (C r * z).im = r * z.im :=
    im_algebraMap_mul (u := (-8 : R)) (v := (5 : R)) r z
  have hw : (w ^ (4 * k)).im = (a (4 * k) : R) := im_omega_pow R (4 * k)
  rw [mul_comm (w ^ (4 * k)), him, him, hw]
  ring

open Finset Polynomial

section Polynomials

variable {R : Type*} [CommRing R]

private def diagonal (n : ℕ) (u v : R) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) ^ 2 * u ^ (n - k) * v ^ k

private theorem diagonal_scale (n : ℕ) (c u v : R) :
    diagonal n (c * u) (c * v) = c ^ n * diagonal n u v := by
  unfold diagonal
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk))
  simp only [mul_pow]
  rw [show c ^ n = c ^ (n - k) * c ^ k by rw [← pow_add, h]]
  ring

private theorem diagonal_comm (n : ℕ) (u v : R) : diagonal n u v = diagonal n v u := by
  unfold diagonal
  rw [← sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [Nat.add_sub_cancel, Nat.choose_symm h, Nat.sub_sub_self h]
  ring

private theorem linear_coeff (a b : R) (n k : ℕ) :
    ((C a * X + C b) ^ n).coeff k = a ^ k * b ^ (n - k) * n.choose k := by
  have h := comp_C_mul_X_coeff (p := (X + C b) ^ n) (r := a) (n := k)
  rw [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow] at h
  rw [h]
  ring

private theorem middle_coeff (n : ℕ) (a b c d : R) :
    (((C a * X + C b) * (C c * X + C d)) ^ n).coeff n = diagonal n (b * c) (a * d) := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [linear_coeff, Nat.sub_sub_self h, Nat.choose_symm h, mul_pow]
  ring

private theorem diagonal_shift (n : ℕ) (d b : R) :
    diagonal n (d + b) b =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (n + k).choose k * b ^ k * d ^ (n - k) := by
  have h := middle_coeff n (1 : R) 1 (d + b) b
  simp only [map_one, one_mul] at h
  rw [← h]
  have hbase : C (d + b) * X + C b = C b * (X + 1) + C d * X := by
    rw [map_add]
    ring
  rw [hbase, mul_pow, add_pow (C b * (X + 1)), mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (X + 1) ^ n * ((C b * (X + 1)) ^ k * (C d * X) ^ (n - k) * (n.choose k : R[X])) =
      C (b ^ k * d ^ (n - k) * n.choose k) * (X ^ (n - k) * (X + 1) ^ (n + k)) := by
    simp only [map_mul, map_natCast, map_pow, pow_add, mul_pow]
    ring
  rw [he, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le ..), Nat.sub_sub_self hkn,
    coeff_X_add_one_pow]
  ring

private theorem swap_coeffs (f : R[X][X]) (j k : ℕ) :
    ((Bivariate.swap f).coeff j).coeff k = (f.coeff k).coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial i c =>
    induction c using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial l r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : i = k <;> by_cases hl : l = j <;> simp [coeff_monomial, hi, hl]

-- The middle coefficient in each of two variables may be taken in either order.
private theorem diagonal_square (n : ℕ) (b : R) :
    diagonal n (1 + b) b ^ 2 =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (n + k).choose k *
        (2 * k).choose k * (b * (1 + b)) ^ k := by
  let d := 1 + b
  let U : R[X] := X + 1
  let V : R[X] := C b * X + C d
  let F : R[X][X] := ((C U * X + C V) * (C (C b * U) * X + C (C d * V))) ^ n
  have h₁ : (F.coeff n).coeff n = diagonal n d b ^ 2 := by
    dsimp only [F]
    rw [middle_coeff, show V * (C b * U) = (U * V) * C b by ring,
      show U * (C d * V) = (U * V) * C d by ring, diagonal_scale]
    have hlift : diagonal n (C b) (C d) = C (diagonal n b d) := by
      simp [diagonal]
    rw [hlift, coeff_mul_C, diagonal_comm n b d]
    have hmid := middle_coeff n (1 : R) 1 b d
    simp only [map_one, one_mul] at hmid
    change (((X + 1) * (C b * X + C d)) ^ n).coeff n * _ = _
    rw [hmid, diagonal_comm n b d, pow_two]
  let A : R[X] := X + C b
  let B : R[X] := X + C d
  let D : R[X] := C b * X + C d ^ 2
  have hswap : Bivariate.swap F =
      ((C A * X + C B) * (C (C b * B) * X + C D)) ^ n := by
    dsimp [F, U, V, A, B, D]
    simp only [map_pow, map_mul, map_add, map_one, Bivariate.swap_C_C,
      Bivariate.swap_X, Bivariate.swap_Y]
    ring
  have had : A * D = X + B * (C b * B) := by
    dsimp [A, B, D, d]
    simp only [map_add, map_one]
    ring
  rw [← h₁, ← swap_coeffs, hswap, middle_coeff, diagonal_comm, had, diagonal_shift,
    finsetSum_coeff]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (n.choose k : R[X]) * ((n + k).choose k : R[X]) * (B * (C b * B)) ^ k * X ^ (n - k) =
      C ((n.choose k : R) * (n + k).choose k * b ^ k) * (X ^ (n - k) * B ^ (2 * k)) := by
    simp only [map_mul, map_pow, map_natCast, mul_pow, two_mul, pow_add]
    ring
  rw [he, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le ..), Nat.sub_sub_self hkn,
    coeff_X_add_C_pow, show 2 * k - k = k by omega, mul_pow]
  ring

end Polynomials

section Midpoint

variable {R : Type*} [CommRing R]

private def center (q : R) (k : ℕ) : R := (Nat.centralBinom k : R) * q ^ k

private def reflected (R : Type*) [CommRing R] (n k : ℕ) : R :=
  (-1 : R) ^ k * (n + k).choose k

-- The two terminating coefficients are opposite first-order perturbations of the central one.
private theorem coefficient_pair (n : ℕ) (q P : R) (hq : 4 * q = -1)
    (hP : P = 2 * n + 1) (hzero : P ^ 2 = 0)
    (hu : ∀ k < n, IsUnit (2 * ((k : R) + 1))) (k : ℕ) (hk : k ≤ n) :
    ∃ z : R, (n.choose k : R) = center q k + P * z ∧
      reflected R n k = center q k - P * z := by
  induction k with
  | zero => exact ⟨0, by simp [center], by simp [center, reflected]⟩
  | succ k ih =>
    obtain ⟨z, hz, hz'⟩ := ih (by omega)
    let u : R := 2 * ((k : R) + 1)
    obtain ⟨v, hv⟩ := (hu k (by omega)).exists_right_inv
    change u * v = 1 at hv
    let r : R := -1 - 2 * k
    have hc : u * center q (k + 1) = r * center q k := by
      have h : ((k : R) + 1) * (Nat.centralBinom (k + 1) : R) =
          2 * (2 * k + 1) * (Nat.centralBinom k : R) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
          congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
      dsimp [u, r, center]
      rw [pow_succ]
      linear_combination 2 * q ^ k * q * h +
        (2 * (k : R) + 1) * (Nat.centralBinom k : R) * q ^ k * hq
    have hleft : u * (n.choose (k + 1) : R) = (r + P) * (n.choose k : R) := by
      have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n k)
      push_cast [Nat.cast_sub (show k ≤ n by omega)] at h
      dsimp [u, r]
      rw [hP]
      linear_combination 2 * h
    have hright : u * reflected R n (k + 1) = (r - P) * reflected R n k := by
      have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (n + k) k)
      push_cast at h
      dsimp [u, r, reflected]
      rw [hP, pow_succ, ← Nat.add_assoc]
      linear_combination 2 * (-1 : R) ^ k * h
    refine ⟨v * (r * z + center q k), ?_, ?_⟩
    · apply (hu k (by omega)).mul_left_cancel
      change u * _ = u * _
      rw [hleft, hz]
      linear_combination -hc - P * (r * z + center q k) * hv + z * hzero
    · apply (hu k (by omega)).mul_left_cancel
      change u * _ = u * _
      rw [hright, hz']
      linear_combination -hc + P * (r * z + center q k) * hv + z * hzero

-- The shifted Legendre polynomial evaluated at x is Pₙ(1 - 2x).
private def leg (n : ℕ) (x : R) : R := diagonal n (1 - x) (-x)

-- At n = (p - 1)/2 this is the Deuring polynomial of the Legendre family.
private def hasse (n : ℕ) (x : R) : R := diagonal n 1 x

private def mixed (n : ℕ) (q x : R) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) * center q k * x ^ k

private theorem leg_sum (n : ℕ) (x : R) :
    leg n x = ∑ k ∈ range (n + 1), (n.choose k : R) * reflected R n k * x ^ k := by
  unfold leg
  rw [sub_eq_add_neg, diagonal_shift]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, mul_one, reflected, neg_eq_neg_one_mul x, mul_pow]
  ring

private theorem hasse_sum (n : ℕ) (x : R) :
    hasse n x = ∑ k ∈ range (n + 1), (n.choose k : R) ^ 2 * x ^ k := by
  simp [hasse, diagonal]

private theorem leg_reflect (n : ℕ) (x : R) : leg n (1 - x) = (-1) ^ n * leg n x := by
  unfold leg
  rw [← diagonal_scale, diagonal_comm]
  congr 1 <;> ring

private theorem hasse_recip (n : ℕ) (x y : R) (h : x * y = 1) :
    hasse n x = x ^ n * hasse n y := by
  unfold hasse
  rw [← diagonal_scale, h, mul_one, diagonal_comm]

private theorem leg_to_hasse (n : ℕ) (x y : R) (h : (1 - x) * y = -x) :
    leg n x = (1 - x) ^ n * hasse n y := by
  rw [hasse, ← diagonal_scale, mul_one, h, leg]

private theorem mixed_landen (n : ℕ) (s q z : R) (hz : (1 + s) ^ 2 * z * q = -s) :
    hasse n (s ^ 2) = ((1 + s) ^ 2) ^ n * mixed n q z := by
  have h := middle_coeff n (1 : R) s s 1
  simp only [map_one, one_mul, ← sq, diagonal_comm n (s ^ 2), one_pow] at h
  rw [hasse, ← h]
  have hb : (X + C s) * (C s * X + 1) =
      C s * (X + C (-1 : R)) ^ 2 + C ((1 + s) ^ 2) * X := by
    simp only [map_pow, map_add, map_neg, map_one]
    ring
  rw [hb, add_pow, finsetSum_coeff, mixed, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (C s * (X + C (-1 : R)) ^ 2) ^ k * (C ((1 + s) ^ 2) * X) ^ (n - k) *
      (n.choose k : R[X]) = C (s ^ k * ((1 + s) ^ 2) ^ (n - k) * n.choose k) *
        (X ^ (n - k) * (X + C (-1 : R)) ^ (2 * k)) := by
    simp only [map_mul, map_pow, map_natCast, mul_pow, pow_mul]
    ring
  rw [he, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le ..), Nat.sub_sub_self hkn,
    coeff_X_add_C_pow, show 2 * k - k = k by omega]
  have hp : ((1 + s) ^ 2) ^ k * z ^ k * q ^ k = (-s) ^ k := by
    simpa only [mul_pow] using congrArg (fun v : R ↦ v ^ k) hz
  unfold center
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = ((1 + s) ^ 2) ^ (n - k) * (n.choose k : R) * (2 * k).choose k * (-s) ^ k := by
      rw [neg_eq_neg_one_mul s, mul_pow]
      ring
    _ = _ := by
      rw [← hp]
      rw [show ((1 + s) ^ 2) ^ n = ((1 + s) ^ 2) ^ (n - k) * ((1 + s) ^ 2) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkn]]
      ring

end Midpoint

section Comparison

variable {R : Type*} [CommRing R] {n : ℕ} {q P : R}

private def Perturbations (n : ℕ) (q P : R) : Prop :=
  ∀ k ≤ n, ∃ z : R, (n.choose k : R) = center q k + P * z ∧
    reflected R n k = center q k - P * z

private theorem mixed_twice (h : Perturbations n q P) (x : R) :
    2 * mixed n q x = hasse n x + leg n x := by
  rw [mixed, hasse_sum, leg_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨z, ha, hb⟩ := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [ha, hb]
  ring

private theorem dvd_hasse_sub_leg (h : Perturbations n q P) (x : R) :
    P ∣ hasse n x - leg n x := by
  rw [hasse_sum, leg_sum, ← sum_sub_distrib]
  refine dvd_sum fun k hk ↦ ?_
  obtain ⟨z, ha, hb⟩ := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  refine ⟨2 * z * (n.choose k : R) * x ^ k, ?_⟩
  rw [ha, hb]
  ring

private theorem squared_leg (h : Perturbations n q P) (hP : P ^ 2 = 0) (x : R) :
    leg n x ^ 2 = ∑ k ∈ range (n + 1), ((2 * k).choose k : R) ^ 3 *
      (q ^ 2 * x * (1 - x)) ^ k := by
  unfold leg
  rw [sub_eq_add_neg, diagonal_square]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨z, ha, hb⟩ := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  have hprod : (n.choose k : R) * reflected R n k = center q k ^ 2 := by
    rw [ha, hb]
    linear_combination -(z ^ 2) * hP
  unfold reflected center at hprod
  rw [Nat.centralBinom_eq_two_mul_choose] at hprod
  simp only [neg_eq_neg_one_mul x, ← pow_mul, mul_pow]
  linear_combination ((2 * k).choose k : R) * x ^ k * (1 + -1 * x) ^ k * hprod

-- Landen's transformation at a pair of mutually conjugate arguments.
private theorem hasse_complement (h : Perturbations n q P) (s t : R)
    (huv : (1 - s ^ 2) * (1 - t ^ 2) = 1)
    (hland : (1 + s) ^ 2 * (1 - t ^ 2) * q = -s)
    (hscale : (1 + s) ^ 2 * t = 1 - s ^ 2) :
    hasse n (1 - t ^ 2) = (2 * t ^ n - (-1) ^ n) * leg n (t ^ 2) := by
  let u := 1 - s ^ 2
  let v := 1 - t ^ 2
  have hv : v * s ^ 2 = -(t ^ 2) := by
    dsimp [v]
    linear_combination -huv
  have huv' : u ^ n * v ^ n = 1 := by rw [← mul_pow, huv, one_pow]
  have hpf := leg_to_hasse n (t ^ 2) (s ^ 2) hv
  have hs : u ^ n * leg n (t ^ 2) = hasse n (s ^ 2) := by
    rw [hpf, ← mul_assoc, huv', one_mul]
  have hla := mixed_landen n s q v hland
  have hsc : ((1 + s) ^ 2) ^ n * t ^ n = u ^ n := by rw [← mul_pow, hscale]
  have hmx := mixed_twice h v
  rw [leg_reflect] at hmx
  apply (IsUnit.of_mul_eq_one _ huv').mul_left_cancel
  change u ^ n * _ = u ^ n * _
  calc
    u ^ n * hasse n v = u ^ n * (2 * mixed n q v - (-1) ^ n * leg n (t ^ 2)) := by
      rw [hmx]
      ring
    _ = 2 * t ^ n * hasse n (s ^ 2) - u ^ n * (-1) ^ n * leg n (t ^ 2) := by
      rw [hla]
      linear_combination -(2 * mixed n q v) * hsc
    _ = _ := by rw [← hs]; ring

private theorem hasse_square (h : Perturbations n q P) (hP : P ^ 2 = 0) (hq : 4 * q = -1)
    (x a : R) (ha : hasse n (1 - x) = (2 * a - (-1) ^ n) * leg n x) :
    hasse n (1 - x) ^ 2 = a ^ 4 * leg n x ^ 2 := by
  let e : R := (-1) ^ n
  have he : e ^ 2 = 1 := by
    dsimp [e]
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  let L := leg n x
  obtain ⟨z, hz⟩ := dvd_hasse_sub_leg h (1 - x)
  rw [ha, leg_reflect] at hz
  change (2 * a - e) * L - e * L = P * z at hz
  -- The congruence between the two polynomials makes (a - e)L a multiple of P.
  have hnil : ((a - e) * L) ^ 2 = 0 := by
    have hfactor : (a - e) * L = P * (-(2 * q) * z) := by
      linear_combination -(2 * q) * hz + (a - e) * L * hq
    rw [hfactor, mul_pow, hP, zero_mul]
  rw [ha]
  change ((2 * a - e) * L) ^ 2 = a ^ 4 * L ^ 2
  linear_combination -(a ^ 2 + 2 * a * e - 1) * hnil +
    ((2 * a * e - 3 * a ^ 2) * L ^ 2) * he

end Comparison

private theorem leg_square_eq {R : Type*} [CommRing R] {n : ℕ} {q P : R}
    (h : Perturbations n q P) (hP : P ^ 2 = 0) (hq : 4 * q = -1)
    (s t : R) (hprod : 4 * s * t = 1) (hsum : s + t + s * t = 1) :
    leg n (s ^ 2) ^ 2 = leg n (t ^ 2) ^ 2 := by
  have hs : IsUnit s := .of_mul_eq_one (4 * t) (by linear_combination hprod)
  have hr : (1 - s ^ 2) * t ^ 2 = -(s ^ 2) := by
    linear_combination (s + t - s * t + 1) * hsum - hprod
  have huv : (1 - s ^ 2) * (1 - t ^ 2) = 1 := by linear_combination -hr
  have hm : (1 + s) ^ 2 * t = 1 - s ^ 2 := by linear_combination (1 + s) * hsum
  have hm' : (1 + t) ^ 2 * s = 1 - t ^ 2 := by linear_combination (1 + t) * hsum
  have htwo : (1 + s) * (1 + t) = 2 := by linear_combination hsum
  have hl : (1 + s) ^ 2 * (1 - t ^ 2) * q = -s := by
    rw [← hm', ← mul_assoc, ← mul_pow, htwo]
    linear_combination s * hq
  have hl' : (1 + t) ^ 2 * (1 - s ^ 2) * q = -t := by
    rw [← hm, ← mul_assoc, ← mul_pow, mul_comm (1 + t), htwo]
    linear_combination t * hq
  have hA := hasse_square h hP hq _ _ (hasse_complement h t s (by rwa [mul_comm]) hl' hm')
  have hB := hasse_square h hP hq _ _ (hasse_complement h s t huv hl hm)
  have hc := hasse_recip n _ _ huv
  have hpow : ((1 - s ^ 2) ^ n) ^ 2 * (t ^ n) ^ 4 = (s ^ n) ^ 4 := by
    calc
      _ = (((1 - s ^ 2) * t ^ 2) ^ 2) ^ n := by
        simp only [mul_pow, ← pow_mul]
        congr 1 <;> congr 1 <;> omega
      _ = _ := by rw [hr, neg_sq]; ring
  apply ((hs.pow n).pow 4).mul_left_cancel
  rw [← hA, hc, mul_pow, hB, ← mul_assoc, hpow]

open scoped QuadraticAlgebra in
/-- Zhi-Wei Sun, March 13, 2013: the first, modulo-square, claim: for every odd prime p,
`modularSum p 2 = 0`, that is, ∑_{k<p} a(4k) C(2k,k)³/(−4096)^k ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA190969`. -/
public theorem squareModulusCongruence_holds : squareModulusCongruence := by
  intro p hp hodd
  let R := ZMod (p ^ 2)
  let A := QuadraticAlgebra R (-8) 5
  let f := algebraMap R A
  let w : A := QuadraticAlgebra.omega
  let n := p / 2
  have hn : p = 2 * n + 1 := by
    have := hp.mod_two_eq_one_iff_ne_two.mpr hodd
    dsimp [n]
    omega
  have htwo : IsUnit (2 : R) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)
    (a := 2)).mpr fun h ↦ hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hfour : IsUnit (4 : R) := by
    convert htwo.pow 2 using 1
    norm_num
  obtain ⟨j, hj⟩ := hfour.exists_right_inv
  let q := f (-j)
  let s : A := ⟨1, -j⟩
  let t : A := ⟨-j, j⟩
  have hq : 4 * q = -1 := by
    have hj' : 4 * (-j) = -1 := by linear_combination -hj
    change 4 * f (-j) = -1
    rw [← (show f 4 = 4 from map_natCast f 4), ← map_mul, hj', map_neg, map_one]
  have hbase : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hP : (p : A) ^ 2 = 0 := by simpa [f] using congrArg f hbase
  have h : Perturbations n q (p : A) := by
    intro k hk
    have hn' : (p : A) = 2 * n + 1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → A) hn
    refine coefficient_pair n q p hq hn' hP ?_ k hk
    intro i hi
    have hip : i + 1 < p := by omega
    have hiu : IsUnit ((i + 1 : ℕ) : R) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hip)
    have hum := (htwo.mul hiu).map f
    rwa [map_mul, show f 2 = 2 from map_natCast f 2, map_natCast, Nat.cast_succ] at hum
  -- The conjugate arguments s = (4 - ω)/4 and t = (ω - 1)/4 obey the Landen relation.
  have hprod : 4 * s * t = 1 := by
    ext <;> simp [A, s, t]
    · linear_combination (1 + 8 * j) * hj
    · linear_combination -(4 * j) * hj
  have hsum : s + t + s * t = 1 := by
    ext <;> simp [A, s, t]
    · linear_combination (2 * j) * hj
    · linear_combination -j * hj
  have he := leg_square_eq h hP hq s t hprod hsum
  let g := QuadraticAlgebra.starAlgEquiv (R := R) (a := (-8 : R)) (b := (5 : R))
  have hstar : g s = t := by
    ext <;> simp [g, s, t]
    linear_combination -hj
  have hfix : g (leg n (s ^ 2) ^ 2) = leg n (s ^ 2) ^ 2 := by
    calc
      _ = leg n ((g s) ^ 2) ^ 2 := by simp [leg, diagonal]
      _ = _ := by rw [hstar, ← he]
  have him : (leg n (s ^ 2) ^ 2).im = 0 := by
    have hneg := congrArg QuadraticAlgebra.im hfix
    change -(leg n (s ^ 2) ^ 2).im = _ at hneg
    apply htwo.mul_left_cancel
    rw [mul_zero]
    linear_combination -hneg
  have hd : (((-4096 : ℤ) : R)⁻¹) = -(j ^ 6) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have hh := congrArg (fun r : R ↦ r ^ 6) hj
    norm_num [mul_pow] at hh ⊢
    exact hh
  have harg : q ^ 2 * s ^ 2 * (1 - s ^ 2) = w ^ 4 * f (((-4096 : ℤ) : R)⁻¹) := by
    rw [hd]
    ext <;> simp [A, s, q, f, w, pow_succ]
    · linear_combination -(40 * j ^ 4) * hj
    · linear_combination (17 * j ^ 4 - 2 * j ^ 3) * hj
  have hsum := squared_leg h hP (s ^ 2)
  rw [harg] at hsum
  rw [sum_eq_im p hp hodd, ← hsum, him]

end MathlibExt.NumberTheory.OeisA190969Wanted
