/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CentralBinomialCube.Internal.Wronskian
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import MathlibExt.NumberTheory.OeisA179537
import MathlibExt.NumberTheory.WilsonFermatQuotient
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.LinearCombination

/-!
# The shifted Legendre polynomial of degree `(p² - 1)/2` at an inert point

Let `p = 2m + 1` be a prime with `(-7)^m ≡ -1 (mod p)`, and let `ω` be the generator
`QuadraticAlgebra.omega` of `QuadraticAlgebra (ZMod (p²)) (-4) 3`, so `ω² = 3ω - 4`. The value of
the shifted Legendre polynomial of degree `pm + m` at `ω²` is `(-1)^m p` there.
-/

namespace MathlibExt.NumberTheory.CentralBinomialCubeInternal

open Polynomial Finset

variable {p m : ℕ} [Fact p.Prime]

private lemma isUnit_two_of {R : Type*} [CommRing R] [Algebra (ZMod p) R] (h : 2 * m + 1 = p) :
    IsUnit (2 : R) := by
  have ho : Odd p := ⟨m, h.symm⟩
  simpa only [map_ofNat, Nat.cast_ofNat] using
    ((ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left).map (algebraMap (ZMod p) R)

-- For a prime `p = 2m + 1` with `(-7)^m = -1` in `ZMod p` and `r² = 3r - 4` in a nontrivial
-- commutative `ZMod p`-algebra, the `p`th power of `r²` is `1 - r²`.
private lemma frob_lambda {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod p) R]
    (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) {r : R} (hr : r ^ 2 = 3 * r - 4) :
    (r ^ 2) ^ p = 1 - r ^ 2 := by
  have hp := (Fact.out : p.Prime).two_le
  have : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) R) p (by omega)
  have hu : IsUnit (2 : R) := isUnit_two_of h
  have hd : (3 - 2 * r) ^ (2 * m) = -1 := by
    rw [pow_mul, show (3 - 2 * r) ^ 2 = -7 by linear_combination 4 * hr]
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg (algebraMap (ZMod p) R) hn
  have hf : 3 - 2 * r ^ p = -(3 - 2 * r) := by
    calc
      _ = frobenius R p (3 - 2 * r) := by
        rw [map_sub, map_mul, map_ofNat, map_ofNat, frobenius_def]
      _ = -(3 - 2 * r) := by rw [frobenius_def, ← h, pow_succ, hd, neg_one_mul]
  have hrp : r ^ p = 3 - r := by
    apply hu.mul_left_cancel
    linear_combination -hf
  rw [← pow_mul, mul_comm, pow_mul, hrp]
  linear_combination 2 * hr

private lemma aeval_legendreModP {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    aeval x (legendreModP p m) = aeval x (shiftedLegendre m) := by
  rw [legendreModP, ← algebraMap_int_eq, aeval_map_algebraMap]

private lemma aeval_derivative_legendreModP {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (x : R) :
    aeval x (derivative (legendreModP p m)) = aeval x (derivative (shiftedLegendre m)) := by
  rw [legendreModP, derivative_map, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] in
private lemma derivative_symm {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval (1 - x) (derivative (shiftedLegendre n)) =
      (-1) ^ (n + 1) * aeval x (derivative (shiftedLegendre n)) := by
  have he := congrArg derivative (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n)
  rw [derivative_mul, derivative_comp] at he
  have := congrArg (aeval x) he
  simp only [derivative_pow, derivative_one, neg_zero, mul_zero, zero_mul,
    zero_add, derivative_X, zero_sub, map_mul, map_pow, map_neg, map_one,
    aeval_comp, map_sub, aeval_X, neg_one_mul] at this
  rw [← this, pow_succ]
  have hs : ((-1 : R) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-aeval (1 - x) (derivative (shiftedLegendre n))) * hs

-- Under the hypotheses of `frob_lambda`, with `λ = r²`, `S` the shifted Legendre polynomial of
-- degree `m` and `U` its logarithmic companion: `λ^p S'(λ^p) U(λ) = (-1)^m`.
theorem lift_core {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod p) R]
    (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) {r : R} (hr : r ^ 2 = 3 * r - 4) :
    (r ^ 2) ^ p * aeval ((r ^ 2) ^ p) (derivative (shiftedLegendre m)) *
      aeval (r ^ 2) (logCompanion p m) = (-1) ^ m := by
  have hz : aeval (r ^ 2) (shiftedLegendre m) = 0 := OeisA179537Wanted.legendre_zero h hn hr
  have hlp : (r ^ 2) ^ p = 1 - r ^ 2 := frob_lambda h hn hr
  have h16 : r ^ 2 * (1 - r ^ 2) = 16 := by linear_combination -(r ^ 2 + 3 * r + 4) * hr
  have hu : IsUnit (16 : R) := by
    have := (isUnit_two_of (R := R) h).pow 4
    norm_num at this
    exact this
  have hw := congrArg (aeval (r ^ 2)) (legendre_wronskian (p := p) (m := m) h)
  simp only [map_mul, map_sub, map_one, map_add, map_pow, aeval_X, aeval_legendreModP,
    aeval_derivative_legendreModP, hz] at hw
  set D := aeval (r ^ 2) (derivative (shiftedLegendre m))
  set V := aeval (r ^ 2) (logCompanion p m)
  have hDV : (1 - r ^ 2) * D * V = -1 := by
    apply hu.mul_left_cancel
    rw [hlp] at hw
    linear_combination (-(1 - r ^ 2)) * hw - ((1 - r ^ 2) * D * V + 1) * h16
  rw [hlp, derivative_symm]
  have hs : ((-1 : R) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ (-1 : R) m]
  linear_combination (-(-1 : R) ^ m) * hDV

/-! ### Coefficients modulo `p²` -/

omit [Fact p.Prime] in
private lemma digit_mod {a b : ℕ} (hb : b < p) : (p * a + b) % p = b := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

omit [Fact p.Prime] in
private lemma digit_div {a b : ℕ} (hb : b < p) : (p * a + b) / p = a := by
  have hp : 0 < p := by omega
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hb, add_zero]

-- Lucas's theorem for one digit, as an equality in `ZMod p`.
private lemma choose_digit {a b c d : ℕ} (hb : b < p) (hd : d < p) :
    ((p * a + b).choose (p * c + d) : ZMod p) = (b.choose d : ZMod p) * (a.choose c : ZMod p) := by
  have := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * a + b)
    (k := p * c + d))
  rw [digit_mod hb, digit_mod hd, digit_div hb, digit_div hd] at this
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr this

omit [Fact p.Prime] in
-- The exact recurrence of the coefficients across a block of `r` consecutive indices.
private lemma coeff_block (n k r : ℕ) :
    (shiftedLegendre n).coeff (k + r) * ∏ s ∈ range r, ((k + s + 1 : ℕ) : ℤ) ^ 2 =
      (shiftedLegendre n).coeff k *
        ∏ s ∈ range r, (((k + s : ℕ) : ℤ) * ((k + s + 1 : ℕ) : ℤ) - n * (n + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs := Polynomial.LegendreSquare.coeff_step n (k + r)
    rw [prod_range_succ, prod_range_succ, ← add_assoc]
    push_cast at hs ih ⊢
    linear_combination (∏ s ∈ range r, ((k : ℤ) + s + 1) ^ 2) * hs +
      (((k : ℤ) + r) * ((k : ℤ) + r + 1) - n * (n + 1)) * ih

omit [Fact p.Prime] in
-- A product of first-order perturbations of units, when `ε² = 0`.
private lemma prod_first_order {R : Type*} [CommRing R] {ε : R} (hε : ε ^ 2 = 0)
    (x y x' : ℕ → R) (n : ℕ) (hx : ∀ s < n, x s * x' s = 1) :
    ∏ s ∈ range n, (x s + ε * y s) =
      (∏ s ∈ range n, x s) * (1 + ε * ∑ s ∈ range n, y s * x' s) := by
  rw [← WilsonFaulhaberWanted.prod_one_add_mul_of_square_zero ε (by rw [← sq]; exact hε),
    ← prod_mul_distrib]
  refine prod_congr rfl fun s hs => ?_
  linear_combination (-(ε * y s)) * hx s (mem_range.mp hs)

private lemma natCast_mul_inv {n : ℕ} (hn0 : n ≠ 0) (hnp : n < p) :
    (n : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one n ((Nat.coprime_of_lt_prime hn0 hnp Fact.out).symm.pow_right 2)

private lemma natCast_mul_mul_inv {a b : ℕ} (ha0 : a ≠ 0) (hap : a < p) (hb0 : b ≠ 0)
    (hbp : b < p) : ((a * b : ℕ) : ZMod (p ^ 2)) * ((a * b : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ (Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_of_lt_prime ha0 hap Fact.out).symm.pow_right 2,
      (Nat.coprime_of_lt_prime hb0 hbp Fact.out).symm.pow_right 2⟩)

-- The inverse in `ZMod (p²)` of the natural number `(m - s)(m + s + 1)`; for `s < m` and a prime
-- `p = 2m + 1` the argument of the inverse is a unit, equal to `m(m + 1) - s(s + 1)`.
private def legInv (p m s : ℕ) : ZMod (p ^ 2) := (((m - s) * (m + s + 1) : ℕ) : ZMod (p ^ 2))⁻¹

-- The coefficient of the block index in the first-order correction.
private def blockWeight (p m r : ℕ) : ZMod (p ^ 2) :=
  ∑ s ∈ range r, (-(2 * (s : ZMod (p ^ 2)) + 1) * legInv p m s - 2 * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹)

-- The part of the first-order correction independent of the block index.
private def offsetWeight (p m r : ℕ) : ZMod (p ^ 2) :=
  m * (2 * m + 1) * ∑ s ∈ range r, legInv p m s


private lemma coeff_digit (h : 2 * m + 1 = p) {j r : ℕ} (hr : r ≤ m) :
    ((shiftedLegendre (p * m + m)).coeff (p * j + r) : ZMod (p ^ 2)) =
      ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) *
        ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) *
          (1 + p * (j * blockWeight p m r + offsetWeight p m r)) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have e1 := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (coeff_block (p * m + m) (p * j) r)
  have e0 := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (coeff_block m 0 r)
  simp only [Nat.zero_add] at e0
  push_cast at e1 e0
  have hc0 : ((shiftedLegendre m).coeff 0 : ZMod (p ^ 2)) = 1 := by
    simp [coeff_shiftedLegendre]
  rw [hc0, one_mul] at e0
  set cMk := ((shiftedLegendre (p * m + m)).coeff (p * j + r) : ZMod (p ^ 2))
  set cMj := ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2))
  set cmr := ((shiftedLegendre m).coeff r : ZMod (p ^ 2))
  set I : ℕ → ZMod (p ^ 2) := fun s => ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ with hI
  have hu (s : ℕ) (hs : s < r) : ((s : ZMod (p ^ 2)) + 1) * I s = 1 := by
    have := natCast_mul_inv (p := p) (n := s + 1) (by omega) (by omega)
    rw [← Nat.cast_succ]; exact this
  have hx1 : ∀ s < r, ((s : ZMod (p ^ 2)) + 1) ^ 2 * I s ^ 2 = 1 := fun s hs => by
    rw [← mul_pow, hu s hs, one_pow]
  have hx2 : ∀ s < r, ((s : ZMod (p ^ 2)) * (s + 1) - m * (m + 1)) * -legInv p m s = 1 :=
    fun s hs => by
      have := natCast_mul_mul_inv (p := p) (a := m - s) (b := m + s + 1) (by omega) (by omega)
        (by omega) (by omega)
      rw [legInv]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : s ≤ m)] at this ⊢
      push_cast at this ⊢
      linear_combination this
  have hP1 : ∏ s ∈ range r, ((p : ZMod (p ^ 2)) * j + s + 1) ^ 2 =
      ∏ s ∈ range r, (((s : ZMod (p ^ 2)) + 1) ^ 2 + p * (2 * j * (s + 1))) :=
    prod_congr rfl fun s _ => by linear_combination (j : ZMod (p ^ 2)) ^ 2 * hp2
  have hP2 : ∏ s ∈ range r, (((p : ZMod (p ^ 2)) * j + s) * (p * j + s + 1) -
      (p * m + m) * (p * m + m + 1)) =
      ∏ s ∈ range r, (((s : ZMod (p ^ 2)) * (s + 1) - m * (m + 1)) +
        p * (j * (2 * s + 1) - m * (2 * m + 1))) :=
    prod_congr rfl fun s _ => by
      linear_combination ((j : ZMod (p ^ 2)) ^ 2 - (m : ZMod (p ^ 2)) ^ 2) * hp2
  rw [hP1, hP2, prod_first_order hp2 _ _ (fun s => I s ^ 2) r hx1,
    prod_first_order hp2 _ _ (fun s => -legInv p m s) r hx2, ← e0] at e1
  set P2 := ∏ s ∈ range r, ((s : ZMod (p ^ 2)) + 1) ^ 2
  set A := ∑ s ∈ range r, 2 * (j : ZMod (p ^ 2)) * (s + 1) * I s ^ 2
  set B := ∑ s ∈ range r, ((j : ZMod (p ^ 2)) * (2 * s + 1) - m * (2 * m + 1)) * -legInv p m s
  have hPQ : P2 * ∏ s ∈ range r, I s ^ 2 = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun s hs => hx1 s (mem_range.mp hs)
  have h1 : cMk * (1 + p * A) = cMj * cmr * (1 + p * B) := by
    linear_combination (∏ s ∈ range r, I s ^ 2) * e1 -
      (cMk * (1 + p * A) - cMj * cmr * (1 + p * B)) * hPQ
  have hBA : B - A = j * blockWeight p m r + offsetWeight p m r := by
    rw [blockWeight, offsetWeight, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs => ?_
    have h' := hu s (mem_range.mp hs)
    simp only [hI] at h' ⊢
    linear_combination (-2 * (j : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹) * h'
  rw [← hBA]
  linear_combination (1 - p * A) * h1 + (cMk * A ^ 2 - cMj * cmr * A * B) * hp2

-- The coefficient at the start of a block, modulo `p`.
private lemma coeff_start (h : 2 * m + 1 = p) (j : ℕ) :
    ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod p) =
      ((shiftedLegendre m).coeff j : ZMod p) := by
  have hm : m < p := by omega
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
  push_cast
  have h1 : ((p * m + m).choose (p * j) : ZMod p) = (m.choose j : ZMod p) := by
    have := choose_digit (p := p) (a := m) (b := m) (c := j) (d := 0) hm (by omega)
    simpa using this
  have h2 : ((p * m + m + p * j).choose (p * m + m) : ZMod p) = ((m + j).choose m : ZMod p) := by
    have := choose_digit (p := p) (a := m + j) (b := m) (c := m) (d := m) hm hm
    rw [show p * (m + j) + m = p * m + m + p * j by ring] at this
    simpa using this
  rw [h1, h2, pow_mul, (show Odd p from ⟨m, h.symm⟩).neg_one_pow]

-- A carry in the last digit makes the coefficient vanish modulo `p²`.
private lemma coeff_carry (h : 2 * m + 1 = p) (j : ℕ) {r : ℕ} (hr : m < r) (hrp : r < p) :
    ((shiftedLegendre (p * m + m)).coeff (p * j + r) : ZMod (p ^ 2)) = 0 := by
  have hm : m < p := by omega
  have d1 : p ∣ (p * m + m).choose (p * j + r) := by
    have := choose_digit (p := p) (a := m) (b := m) (c := j) (d := r) hm hrp
    rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨t, ht⟩ : ∃ t, m + r = p + t := ⟨m + r - p, by omega⟩
  have d2 : p ∣ (p * m + m + (p * j + r)).choose (p * m + m) := by
    have := choose_digit (p := p) (a := m + j + 1) (b := t) (c := m) (d := m) (by omega) hm
    have he : p * (m + j + 1) + t = p * m + m + (p * j + r) := by
      calc
        _ = p * m + p * j + (p + t) := by ring
        _ = _ := by rw [← ht]; ring
    rw [he, Nat.choose_eq_zero_of_lt (by omega : t < m), Nat.cast_zero, zero_mul] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  obtain ⟨a, ha⟩ := d1
  obtain ⟨b, hb⟩ := d2
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [coeff_shiftedLegendre]
  push_cast [ha, hb]
  linear_combination ((-1 : ZMod (p ^ 2)) ^ (p * j + r) * a * b) * hp2

omit [Fact p.Prime] in
private lemma sum_range_mul_eq {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ∑ k ∈ range (p * n), f k = ∑ j ∈ range n, ∑ r ∈ range p, f (p * j + r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

omit [Fact p.Prime] in
-- For `p = 2m + 1`, the sum over `k ≤ pm + m` equals the sum over `k = pj + r` with `j, r ≤ m`,
-- provided `f (pj + r) = 0` whenever `j ≤ m` and `m < r < p`.
public lemma sum_digits {β : Type*} [AddCommMonoid β] (h : 2 * m + 1 = p) (f : ℕ → β)
    (hf : ∀ j r, j ≤ m → m < r → r < p → f (p * j + r) = 0) :
    ∑ k ∈ range (p * m + m + 1), f k =
      ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1), f (p * j + r) := by
  have hp : (m + 1) + m = p := by omega
  have h1 : ∑ k ∈ range (p * (m + 1)), f k = ∑ k ∈ range (p * m + m + 1), f k := by
    rw [show p * (m + 1) = (p * m + m + 1) + m by rw [Nat.mul_succ]; omega, sum_range_add,
      sum_eq_zero (s := range m), add_zero]
    intro r hr
    rw [mem_range] at hr
    rw [show p * m + m + 1 + r = p * m + (m + 1 + r) by ring]
    exact hf m _ le_rfl (by omega) (by omega)
  have hsplit (g : ℕ → β) :
      ∑ r ∈ range p, g r = ∑ r ∈ range (m + 1), g r + ∑ r ∈ range m, g (m + 1 + r) := by
    rw [← sum_range_add, hp]
  rw [← h1, sum_range_mul_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [hsplit, sum_eq_zero (s := range m), add_zero]
  intro r hr
  rw [mem_range] at hr hj
  exact hf j _ (by omega) (by omega) (by omega)

/-! ### The value at the inert point modulo `p²` -/

private lemma castHom_natCast_inv {n : ℕ} (hn : Nat.Coprime n p) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) ((n : ZMod (p ^ 2))⁻¹) =
      ((n : ZMod p))⁻¹ := by
  have h1 : (n : ZMod (p ^ 2)) * (n : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one n (hn.pow_right 2)
  have := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) h1
  rw [map_mul, map_natCast, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

-- For a prime `p = 2m + 1` and `r ≤ m`, modulo `p` the block weight is the weight of the
-- logarithmic companion.
private lemma castHom_blockWeight (h : 2 * m + 1 = p) {r : ℕ} (hr : r ≤ m) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (blockWeight p m r) = logWeight p r := by
  rw [blockWeight, logWeight, map_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.mp hs
  have hc1 : Nat.Coprime ((m - s) * (m + s + 1)) p := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out).symm,
      (Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out).symm⟩
  have hc2 : Nat.Coprime (s + 1) p := (Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out).symm
  rw [map_sub, map_mul, map_mul, map_neg, legInv, castHom_natCast_inv hc1,
    castHom_natCast_inv hc2]
  have hm : (2 * (m : ZMod p) + 1) = 0 := by
    exact_mod_cast (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [h, ZMod.natCast_self])
  have hT : ((2 * s + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hN : (((m - s) * (m + s + 1) : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc1.symm hd)
  have h4 : 4 * (((m - s) * (m + s + 1) : ℕ) : ZMod p) = -((2 * s + 1 : ℕ) : ZMod p) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : s ≤ m)]
    push_cast
    linear_combination (2 * (m : ZMod p) + 1) * hm
  simp only [map_natCast, map_ofNat, map_add, map_mul, map_one]
  have e : -(2 * (s : ZMod p) + 1) * ((((m - s) * (m + s + 1) : ℕ) : ZMod p))⁻¹ =
      4 * ((2 * s + 1 : ℕ) : ZMod p)⁻¹ := by
    field_simp
    push_cast at h4 hT ⊢
    linear_combination -h4
  rw [e]

omit [Fact p.Prime] in
private lemma coeff_X_mul_derivative_int (q : ℤ[X]) (k : ℕ) :
    (X * derivative q).coeff k = k * q.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

omit [Fact p.Prime] in
private lemma aeval_shiftedLegendre_eq {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    aeval x (shiftedLegendre n) =
      ∑ k ∈ range (n + 1), ((shiftedLegendre n).coeff k : R) * x ^ k := by
  rw [aeval_eq_sum_range, natDegree_shiftedLegendre]
  simp only [zsmul_eq_mul]

omit [Fact p.Prime] in
private lemma aeval_X_mul_derivative_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (x : R) :
    x * aeval x (derivative (shiftedLegendre n)) =
      ∑ k ∈ range (n + 1), ((k : ℤ) * (shiftedLegendre n).coeff k : ℤ) * x ^ k := by
  have hd : (X * derivative (shiftedLegendre n)).natDegree < n + 1 := by
    have := natDegree_derivative_le (shiftedLegendre n)
    rw [natDegree_shiftedLegendre] at this
    have h2 := natDegree_mul_le (p := (X : ℤ[X])) (q := derivative (shiftedLegendre n))
    have h3 := natDegree_X_le (R := ℤ)
    omega
  have hx : aeval x (X * derivative (shiftedLegendre n)) =
      x * aeval x (derivative (shiftedLegendre n)) := by rw [map_mul, aeval_X]
  rw [← hx, aeval_eq_sum_range' hd]
  simp only [zsmul_eq_mul, coeff_X_mul_derivative_int]

private lemma aeval_logCompanion_eq {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    aeval x (logCompanion p m) = ∑ k ∈ range (m + 1),
      algebraMap (ZMod p) R (((shiftedLegendre m).coeff k : ZMod p) * logWeight p k) * x ^ k := by
  simp only [logCompanion, map_sum, map_mul, aeval_C, map_pow, aeval_X]

-- Reduction modulo `p` of the quadratic algebra over `ZMod (p²)`.
private noncomputable abbrev red (a b : ZMod (p ^ 2)) : QuadraticAlgebra (ZMod (p ^ 2)) a b →+*
    QuadraticAlgebra (ZMod p) (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) a)
      (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) b) :=
  QuadraticAlgebra.mapRingHom (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) a b

variable {a b : ZMod (p ^ 2)}

private lemma red_algebraMap (c : ZMod (p ^ 2)) :
    red a b (algebraMap (ZMod (p ^ 2)) (QuadraticAlgebra (ZMod (p ^ 2)) a b) c) =
      algebraMap (ZMod p) _ (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) c) := by
  ext
  · rfl
  · exact map_zero (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))

omit [Fact p.Prime] in
private lemma p_sq_zero : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ 2)) (QuadraticAlgebra (ZMod (p ^ 2))
    a b)), ZMod.natCast_self, map_zero]

private lemma ker_red (x : QuadraticAlgebra (ZMod (p ^ 2)) a b) (hx : red a b x = 0) :
    ∃ y, x = (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * y := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hz (t : ZMod (p ^ 2)) (ht : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) t = 0) :
      ∃ u : ZMod (p ^ 2), t = (p : ZMod (p ^ 2)) * u := by
    have h0 : ((t.val : ℕ) : ZMod p) = 0 := by
      rw [← ht, ZMod.castHom_apply, ZMod.cast_eq_val]
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact ⟨q, by rw [← ZMod.natCast_zmod_val t, hq]; push_cast; ring⟩
  obtain ⟨u, hu⟩ := hz x.re (congrArg QuadraticAlgebra.re hx)
  obtain ⟨v, hv⟩ := hz x.im (congrArg QuadraticAlgebra.im hx)
  exact ⟨⟨u, v⟩, by ext <;> simp [hu, hv]⟩

private lemma mul_eq_zero_of_red {x y : QuadraticAlgebra (ZMod (p ^ 2)) a b} (hx : red a b x = 0)
    (hy : red a b y = 0) : x * y = 0 := by
  obtain ⟨x', rfl⟩ := ker_red x hx
  obtain ⟨y', rfl⟩ := ker_red y hy
  linear_combination (x' * y') * p_sq_zero (p := p) (a := a) (b := b)

private lemma p_mul_eq_zero_of_red {x : QuadraticAlgebra (ZMod (p ^ 2)) a b}
    (hx : red a b x = 0) : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * x = 0 := by
  obtain ⟨x', rfl⟩ := ker_red x hx
  linear_combination x' * p_sq_zero (p := p) (a := a) (b := b)

private lemma p_mul_eq_of_red {x y : QuadraticAlgebra (ZMod (p ^ 2)) a b}
    (hxy : red a b x = red a b y) :
    (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * x = p * y := by
  have := p_mul_eq_zero_of_red (x := x - y) (by rw [map_sub, hxy, sub_self])
  linear_combination this

-- In `QuadraticAlgebra (ZMod (p²)) a b` with `a = -4`, `b = 3` and `ω = QuadraticAlgebra.omega`,
-- the shifted Legendre polynomial of degree `pm + m` takes the value `(-1)^m p` at `ω²`, for a
-- prime `p = 2m + 1` with `(-7)^m = -1` in `ZMod p`.
public theorem legendre_lift (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) (ha : a = -4)
    (hb : b = 3) :
    aeval ((QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ 2)) a b) ^ 2)
      (shiftedLegendre (p * m + m)) =
        (-1) ^ m * (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) := by
  have hm1 : 1 ≤ m := by have := (Fact.out : p.Prime).two_le; omega
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ 2)) a b) ^ 2 =
      3 * QuadraticAlgebra.omega - 4 := by
    rw [pow_two (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ 2)) a b),
      QuadraticAlgebra.omega_mul_omega_eq_algebraMap, ha, hb]
    rw [map_neg, map_ofNat, map_ofNat]; ring
  have hρ : (red a b QuadraticAlgebra.omega) ^ 2 = 3 * red a b QuadraticAlgebra.omega - 4 := by
    simpa only [map_pow, map_sub, map_mul, map_ofNat] using congrArg (red a b) hω
  set ω : QuadraticAlgebra (ZMod (p ^ 2)) a b := QuadraticAlgebra.omega
  set l := ω ^ 2 with hl
  set ι := algebraMap (ZMod (p ^ 2)) (QuadraticAlgebra (ZMod (p ^ 2)) a b) with hι
  set f := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) with hf
  set l₁ := (red a b ω) ^ 2 with hl₁
  have hredl : red a b l = l₁ := by rw [hl, map_pow]
  -- Expand by digits.
  set G := ∑ j ∈ range (m + 1),
    ι ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) * (l ^ p) ^ j
  set P := ∑ r ∈ range (m + 1), ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * l ^ r
  set G₁ := ∑ j ∈ range (m + 1),
    (j : QuadraticAlgebra (ZMod (p ^ 2)) a b) *
      ι ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) * (l ^ p) ^ j
  set Uh := ∑ r ∈ range (m + 1),
    ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * ι (blockWeight p m r) * l ^ r
  set Ug := ∑ r ∈ range (m + 1),
    ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * ι (offsetWeight p m r) * l ^ r
  have hexp : aeval l (shiftedLegendre (p * m + m)) =
      G * P + p * (G₁ * Uh) + p * (G * Ug) := by
    rw [aeval_shiftedLegendre_eq]
    simp_rw [← map_intCast ι]
    rw [sum_digits h (fun k => ι ((shiftedLegendre (p * m + m)).coeff k : ZMod (p ^ 2)) * l ^ k)
      (fun j r _ hr hrp => by rw [coeff_carry h j hr hrp, map_zero, zero_mul])]
    have e1 : G * P = ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1),
        ι ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) * (l ^ p) ^ j *
          (ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * l ^ r) := Finset.sum_mul_sum _ _ _ _
    have e2 : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * (G₁ * Uh) =
        ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1), (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) *
          ((j : QuadraticAlgebra (ZMod (p ^ 2)) a b) *
            ι ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) * (l ^ p) ^ j *
          (ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * ι (blockWeight p m r) * l ^ r)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    have e3 : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * (G * Ug) =
        ∑ j ∈ range (m + 1), ∑ r ∈ range (m + 1), (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) *
          (ι ((shiftedLegendre (p * m + m)).coeff (p * j) : ZMod (p ^ 2)) * (l ^ p) ^ j *
          (ι ((shiftedLegendre m).coeff r : ZMod (p ^ 2)) * ι (offsetWeight p m r) * l ^ r)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    rw [e1, e2, e3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [coeff_digit h (Nat.lt_succ_iff.mp (mem_range.mp hr))]
    simp only [map_mul, map_add, map_one, map_natCast, pow_add, pow_mul]
    ring
  -- Reduce modulo `p`.
  have hz₁ : aeval l₁ (shiftedLegendre m) = 0 := OeisA179537Wanted.legendre_zero h hn hρ
  have hlp : l₁ ^ p = 1 - l₁ := frob_lambda h hn hρ
  have hz₂ : aeval (l₁ ^ p) (shiftedLegendre m) = 0 := by
    rw [hlp, shiftedLegendre_eval_symm, sub_sub_cancel, hz₁, mul_zero]
  have hredι (c : ℤ) : red a b (ι (c : ZMod (p ^ 2))) = (c : _) := by
    rw [hι, red_algebraMap, map_intCast, map_intCast]
  have hG : red a b G = 0 := by
    rw [← hz₂, aeval_shiftedLegendre_eq, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_pow, hredl, hι, red_algebraMap, map_intCast,
      coeff_start h j, map_intCast]
  have hP : red a b P = 0 := by
    rw [← hz₁, aeval_shiftedLegendre_eq, map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, hredl, hredι]
  have hG₁ : red a b G₁ = l₁ ^ p * aeval (l₁ ^ p) (derivative (shiftedLegendre m)) := by
    rw [aeval_X_mul_derivative_eq hm1, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hredl, map_natCast, hι, red_algebraMap,
      map_intCast, coeff_start h j, map_intCast]
    push_cast; ring
  have hUh : red a b Uh = aeval l₁ (logCompanion p m) := by
    rw [aeval_logCompanion_eq, map_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [map_mul, map_mul, map_pow, hredl, hι, red_algebraMap, red_algebraMap,
      castHom_blockWeight h (Nat.lt_succ_iff.mp (mem_range.mp hr)), map_mul, map_intCast]
  have h1 : G * P = 0 := mul_eq_zero_of_red hG hP
  have h2 : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * (G * Ug) = 0 :=
    p_mul_eq_zero_of_red (by rw [map_mul, hG, zero_mul])
  have h3 : (p : QuadraticAlgebra (ZMod (p ^ 2)) a b) * (G₁ * Uh) = p * (-1) ^ m :=
    p_mul_eq_of_red (by
      rw [map_mul, hG₁, hUh, map_pow, map_neg (red a b) 1, map_one]
      exact lift_core h hn hρ)
  rw [hexp, h1, h2, h3]
  ring

end MathlibExt.NumberTheory.CentralBinomialCubeInternal
