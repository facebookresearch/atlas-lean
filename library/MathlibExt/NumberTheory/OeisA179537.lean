/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`OpenConjectures/NumberTheory/OeisA179537` (Formal Conjectures), for the definitions and statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare

/-!
# The inert-prime congruence for OEIS A179537

Write `p = 2m + 1`. Pairing opposite terms in each binomial column replaces a square
by a product modulo `p²`. An alternating convolution and the square identity for shifted
Legendre polynomials turn the sum into `Pₘ(r²)²`, where `r² = 3r - 4`. Modulo `p`,
a second binomial expansion shows that `Pₘ(r²)` is fixed by multiplication by
`(1-r)^(p-1)`. When `p` is inert, Frobenius exchanges `r` and `3-r`, forcing this
Legendre value to vanish.

The formulation and credits follow `library/WantedExt/NumberTheory/OeisA179537Wanted.lean`,
Zhi-Wei Sun, OEIS A179537, clause 2 (not read; unverified). The proof is derived here.
-/

namespace MathlibExt.NumberTheory.OeisA179537Wanted

@[expose] public section

/-- a(n) = ∑_{k=0}^{n} C(n,k)² C(n−k,k)² (−16)^k, the sequence OEIS A179537. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k

/-- Zhi-Wei Sun, July 17, 2010. Source clause 2: for every prime p with (p/7) = −1, ∑_{k<p} (−1)^k
a(k) ≡ 0 (mod p²). -/
def inertPrimeCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ (_h_leg : legendreSym 7 p = -1),
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (p : ℤ) ^ 2]

end

open Finset

variable {p m : ℕ} [Fact p.Prime]

-- Reflect the top index about the ends of the column, using rising and falling products.
private lemma reflect_choose {x y k : ℕ} (h : x + y + 1 = p) (hk : k < p) :
    ((y + k).choose k : ZMod p) = (-1) ^ k * (x.choose k : ZMod p) := by
  have hx : -(x : ZMod p) = ↑(y + 1 : ℕ) := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, show x + (y + 1) = p by omega, ZMod.natCast_self]
  have hf : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
    exact hk.not_ge
  have he := ascPochhammer_eval_neg_eq_descPochhammer (ZMod p) x k
  rw [hx, ascPochhammer_nat_eq_natCast_ascFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.descFactorial_eq_factorial_mul_choose,
    show y + 1 + k - 1 = y + k by omega, Nat.cast_mul, Nat.cast_mul] at he
  exact mul_left_cancel₀ hf (by rwa [mul_left_comm _ ((-1 : ZMod p) ^ k)])

open PowerSeries in
-- Multiplying the expansions of `(1 + X)^(-j-1)` and `(1 - X)^(-j-1)` leaves only even powers.
private lemma alternating_convolution (j d : ℕ) :
    (∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (j + i).choose j * (j + (2 * d - i)).choose j) =
      (j + d).choose j := by
  let f : PowerSeries ℤ := mk fun n => ((j + n).choose j : ℤ)
  have hf : f * (1 - X) ^ (j + 1) = 1 := mk_add_choose_mul_one_sub_pow_eq_one ℤ j
  let e := expand (R := ℤ) 2 (by decide)
  have he : e f * (1 - X ^ 2) ^ (j + 1) = 1 := by
    simpa [e] using congrArg e hf
  have hr : rescale (-1) f * (1 + X) ^ (j + 1) = 1 := by
    simpa [rescale_X] using congrArg (rescale (-1 : ℤ)) hf
  have hprod : rescale (-1) f * f = e f := by
    have h : rescale (-1) f * f * (1 - X ^ 2) ^ (j + 1) = 1 := by
      rw [show 1 - (X : PowerSeries ℤ) ^ 2 = (1 + X) * (1 - X) by ring, mul_pow,
        mul_mul_mul_comm, hr, hf, one_mul]
    exact left_inv_eq_right_inv h (by rw [mul_comm, he])
  have hc := congrArg (coeff (2 * d)) hprod
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => coeff i (rescale (-1) f) * coeff l f)] at hc
  simpa only [e, coeff_expand_mul, coeff_rescale, f, coeff_mk] using hc

-- If the two ends agree modulo `p`, the error from replacing their squares by their
-- product is a multiple of `p²`. The signs agree because the column has odd length.
private lemma column_pair (k d : ℕ) (h : 2 * k + 2 * d + 1 = p) :
    (∑ i ∈ range (2 * d + 1), (-1 : ZMod (p ^ 2)) ^ i *
      ((2 * k + i).choose (2 * k) : ZMod (p ^ 2)) ^ 2) =
      ((2 * k + d).choose (2 * k) : ZMod (p ^ 2)) := by
  let u (i : ℕ) : ℤ := (2 * k + i).choose (2 * k)
  let f (i : ℕ) := (-1 : ZMod (p ^ 2)) ^ i * ((2 * k + i).choose (2 * k) : ZMod (p ^ 2)) ^ 2
  have hu : IsUnit (2 : ZMod (p ^ 2)) := by
    have ho : Odd p := ⟨k + d, by omega⟩
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 (p ^ 2)).mpr
      (ho.coprime_two_left.pow_right 2)
  apply hu.mul_right_inj.mp
  change 2 * (∑ i ∈ range (2 * d + 1), f i) = _
  have hc := congrArg (Int.castRingHom (ZMod (p ^ 2))) (alternating_convolution (2 * k) d)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hc
  rw [← hc, two_mul]
  conv_lhs => lhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hil := mem_range_succ_iff.mp hi
  let j := 2 * d - i
  have hs : (-1 : ZMod (p ^ 2)) ^ j = (-1) ^ i := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two i,
      show j % 2 = i % 2 by dsimp [j]; omega]
  have hr := reflect_choose (p := p) (x := 2 * k + j) (y := i) (k := 2 * k)
    (by dsimp [j]; omega) (by omega)
  rw [Nat.add_comm i, pow_mul, neg_one_sq, one_pow, one_mul] at hr
  have hd : (p : ℤ) ∣ u i - u j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simpa only [u, Int.cast_natCast] using hr
  have hz : ((u i : ZMod (p ^ 2)) - u j) ^ 2 = 0 := by
    rw [← Int.cast_sub, ← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    exact pow_dvd_pow_of_dvd hd 2
  dsimp only [j] at hs
  simp only [Nat.add_sub_cancel, f, hs]
  dsimp only [u] at hz
  push_cast at hz
  linear_combination (-1 : ZMod (p ^ 2)) ^ i * hz

private lemma choose_pair (n k : ℕ) :
    n.choose k * (n - k).choose k = n.choose (2 * k) * k.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_mul (by omega : k ≤ 2 * k),
    show 2 * k - k = k by omega]

private lemma row_sum {n : ℕ} (hn : n ≤ 2 * m) :
    a n = ∑ k ∈ range (m + 1), (n.choose (2 * k) : ℤ) ^ 2 *
      ((k.centralBinom : ℤ) ^ 2 * (-16) ^ k) := by
  let f (k : ℕ) := (n.choose (2 * k) : ℤ) ^ 2 * ((k.centralBinom : ℤ) ^ 2 * (-16) ^ k)
  have he (r : ℕ) (hr : n < 2 * r) :
      (∑ k ∈ range r, f k) = ∑ k ∈ range (n / 2 + 1), f k := by
    symm
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    rw [mem_range] at hi
    simp [f, Nat.choose_eq_zero_of_lt (by omega : n < 2 * i)]
  refine Eq.trans ?_ ((he (n + 1) (by omega)).trans (he (m + 1) (by omega)).symm)
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_pow, ← Nat.cast_mul, choose_pair, Nat.cast_mul, mul_pow, mul_assoc]

private lemma column_sum (h : 2 * m + 1 = p) {k : ℕ} (hk : k ≤ m) :
    (∑ n ∈ range p, (-1 : ZMod (p ^ 2)) ^ n * (n.choose (2 * k) : ZMod (p ^ 2)) ^ 2) =
      ((m + k).choose (2 * k) : ZMod (p ^ 2)) := by
  have hp : 2 * k + (2 * (m - k) + 1) = p := by omega
  conv_lhs => arg 1; rw [← hp]
  rw [sum_range_add, sum_eq_zero (s := range (2 * k)) (by
    intro i hi; simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add]
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [column_pair k (m - k) (by omega), show 2 * k + (m - k) = m + k by omega]

open Polynomial

-- In the square identity the variable is `x(1-x)`. The value `16` comes from the
-- factor `(-16)^k` after absorbing its sign into the shifted Legendre coefficient.
private noncomputable def squareValue (m : ℕ) : ℤ :=
  ∑ k ∈ range (m + 1), (shiftedLegendre m).coeff k * k.centralBinom * 16 ^ k

private lemma sum_modEq (h : 2 * m + 1 = p) :
    (∑ n ∈ range p, (-1 : ℤ) ^ n * a n) ≡ squareValue m [ZMOD (p : ℤ) ^ 2] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, squareValue]
  have he (n : ℕ) (hn : n ∈ range p) := row_sum (m := m) (n := n) (by
    rw [mem_range] at hn; omega)
  rw [sum_congr rfl (fun n hn => congrArg ((-1 : ℤ) ^ n * ·) (he n hn))]
  simp only [mul_sum, ← mul_assoc, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hb := choose_pair (m + k) k
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add] at hb
  rw [← sum_mul, ← sum_mul, column_sum h (mem_range_succ_iff.mp hk), coeff_shiftedLegendre]
  have hb' := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hb
  push_cast at hb' ⊢
  rw [neg_pow (16 : ZMod (p ^ 2))]
  linear_combination -((-1 : ZMod (p ^ 2)) ^ k * k.centralBinom * 16 ^ k) * hb'

-- Expand the middle coefficient of `((1+rX)(X+r))^m` in two ways.
private lemma quadratic_transform {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    (∑ k ∈ range (m + 1), (m.choose k : R) ^ 2 * (r ^ 2) ^ k) =
      ∑ k ∈ range (m + 1), (m.choose k : R) * k.centralBinom * r ^ k *
        ((1 - r) ^ 2) ^ (m - k) := by
  let F := (1 + C r * X) ^ m
  let G := (X + C r) ^ m
  have hF (k : ℕ) : F.coeff k = m.choose k * r ^ k := by
    have he : F = ((1 + X) ^ m).comp (C r * X) := by simp [F]
    rw [he, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  calc
    _ = (F * G).coeff m := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => F.coeff i * G.coeff j)]
      refine sum_congr rfl fun k hk => ?_
      have h := mem_range_succ_iff.mp hk
      dsimp only [G]
      rw [hF, coeff_X_add_C_pow, Nat.choose_symm h, Nat.sub_sub_self h, pow_right_comm r 2 k]
      ring
    _ = _ := by
      have he : (1 + C r * X) * (X + C r) = C r * (1 + X) ^ 2 + C ((1 - r) ^ 2) * X := by
        simp only [map_pow, map_sub, map_one]; ring
      rw [show F * G = (C r * (1 + X) ^ 2 + C ((1 - r) ^ 2) * X) ^ m by
        rw [← he, mul_pow], add_pow, finsetSum_coeff]
      refine sum_congr rfl fun k hk => ?_
      have h := mem_range_succ_iff.mp hk
      rw [coeff_mul_natCast, mul_pow, mul_pow (C ((1 - r) ^ 2)), ← pow_mul, ← mul_assoc,
        coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self h, ← C_pow, ← C_pow,
        coeff_mul_C, coeff_C_mul, coeff_one_add_X_pow, Nat.centralBinom_eq_two_mul_choose]
      ring

private lemma central_mod (h : 2 * m + 1 = p) {k : ℕ} (hk : k ≤ m) :
    (k.centralBinom : ZMod p) = (-4) ^ k * (m.choose k : ZMod p) := by
  have hm : 2 * (m : ZMod p) + 1 = 0 := by
    exact_mod_cast (show ((2 * m + 1 : ℕ) : ZMod p) = 0 by rw [h, ZMod.natCast_self])
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
    have hb := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq m k)
    have hkm : k ≤ m := by omega
    push_cast [hkm] at hc hb hn
    apply mul_left_cancel₀ hn
    rw [hc, ih hkm, pow_succ]
    linear_combination 4 * (-4 : ZMod p) ^ k * hb + 2 * (-4 : ZMod p) ^ k * m.choose k * hm

-- In characteristic `p` the shifted Legendre coefficients are `choose m k` squared.
-- At `r` the transformation below reproduces this same sum up to `(1-r)^(2m)`,
-- since `-4r = (1-r)²r²`.
private lemma legendre_fixed {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (h : 2 * m + 1 = p) {r : R} (hr : r ^ 2 = 3 * r - 4) :
    aeval (r ^ 2) (shiftedLegendre m) =
      (1 - r) ^ (2 * m) * aeval (r ^ 2) (shiftedLegendre m) := by
  have he : aeval (r ^ 2) (shiftedLegendre m) =
      ∑ k ∈ range (m + 1), (m.choose k : R) ^ 2 * (r ^ 2) ^ k := by
    simp only [shiftedLegendre, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
      aeval_X]
    refine sum_congr rfl fun k hk => ?_
    have hc := congrArg (algebraMap (ZMod p) R)
      (reflect_choose (x := m) (y := m) (k := k) (p := p) (by omega)
        (by rw [mem_range] at hk; omega))
    simp only [map_natCast, map_mul, map_pow, map_neg, map_one] at hc
    rw [Nat.choose_symm_add, hc]
    have hs : ((-1 : R) ^ k) ^ 2 = 1 := by rw [pow_right_comm]; simp
    linear_combination (m.choose k : R) ^ 2 * (r ^ 2) ^ k * hs
  rw [he, mul_sum]
  conv_lhs => rw [quadratic_transform]
  refine sum_congr rfl fun k hk => ?_
  have hkm := mem_range_succ_iff.mp hk
  have hc := congrArg (algebraMap (ZMod p) R) (central_mod h hkm)
  simp only [map_natCast, map_mul, map_pow, map_neg, map_ofNat] at hc
  have hr' : -4 * r = (1 - r) ^ 2 * r ^ 2 := by linear_combination -(r ^ 2 + r) * hr
  have he' : ((1 - r) ^ 2) ^ k * ((1 - r) ^ 2) ^ (m - k) = (1 - r) ^ (2 * m) := by
    rw [← pow_add, Nat.add_sub_of_le hkm, pow_mul]
  rw [hc, ← he']
  calc
    _ = (m.choose k : R) ^ 2 * (-4 * r) ^ k * ((1 - r) ^ 2) ^ (m - k) := by rw [mul_pow]; ring
    _ = _ := by rw [hr', mul_pow]; ring

-- The unit `δ = 3 - 2r` has square `-7`, so `δ^p = -δ`. No field structure on the
-- quadratic algebra is needed: multiplying the fixed-point relation by `2(1-r)`
-- gives `2δ Pₘ(r²) = 0`.
private lemma legendre_zero {R : Type*} [CommRing R] [Nontrivial R] [Algebra (ZMod p) R]
    (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) {r : R} (hr : r ^ 2 = 3 * r - 4) :
    aeval (r ^ 2) (shiftedLegendre m) = 0 := by
  let δ := 1 + 2 * (1 - r)
  have hp := (Fact.out : p.Prime).two_le
  have : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) R) p (by omega)
  have hd : δ ^ (2 * m) = -1 := by
    rw [pow_mul, show δ ^ 2 = -7 by dsimp only [δ]; linear_combination 4 * hr]
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg (algebraMap (ZMod p) R) hn
  have hud : IsUnit δ := by
    rw [← isUnit_pow_iff (by omega : 2 * m ≠ 0), hd]
    exact isUnit_one.neg
  have hu : IsUnit (2 : R) := by
    have ho : Odd p := ⟨m, h.symm⟩
    simpa only [map_ofNat, Nat.cast_ofNat] using
      ((ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left).map (algebraMap (ZMod p) R)
  have hf : 1 + 2 * (1 - r) ^ p = -δ := by
    calc
      _ = frobenius R p δ := by
        rw [show δ = 1 + 2 * (1 - r) from rfl, map_add, map_mul, map_one, map_ofNat,
          frobenius_def]
      _ = -δ := by rw [frobenius_def, ← h, pow_succ, hd, neg_one_mul]
  apply (hu.mul hud).mul_right_inj.mp
  rw [← h, pow_succ] at hf
  dsimp only [δ] at hf ⊢
  linear_combination 2 * (1 - r) * legendre_fixed h hr + aeval (r ^ 2) (shiftedLegendre m) * hf

-- Work integrally before reducing. If both coordinates of the Legendre value vanish
-- modulo `p`, the real coordinate of its square vanishes modulo `p²`.
private lemma squareValue_modEq (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) :
    squareValue m ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  let A := QuadraticAlgebra ℤ (-4) 3
  let r : A := QuadraticAlgebra.omega
  have hr : r ^ 2 = 3 * r - 4 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp; ring
  let z := aeval (r ^ 2) (shiftedLegendre m)
  have hs : z ^ 2 = (squareValue m : A) := by
    have hw : r ^ 2 * (1 - r ^ 2) = 16 := by
      linear_combination -(r ^ 2 + 3 * r + 4) * hr
    dsimp only [z]
    rw [← map_pow, shiftedLegendre_sq]
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, aeval_X, hw, map_intCast,
      squareValue, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      eq_intCast, map_natCast]
  let φ := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) (-4) 3
  have hφ : φ r ^ 2 = 3 * φ r - 4 := by
    simpa only [map_pow, map_sub, map_mul, map_ofNat] using congrArg φ hr
  have hz : φ z = 0 := by
    have he : φ z = aeval (φ r ^ 2) (shiftedLegendre m) := by
      simp only [z, shiftedLegendre, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
        aeval_X]
    rw [he, legendre_zero h hn hφ]
  have hx : (p : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (congrArg QuadraticAlgebra.re hz)
  have hy : (p : ℤ) ∣ z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (congrArg QuadraticAlgebra.im hz)
  have hv := congrArg QuadraticAlgebra.re hs
  rw [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, Int.cast_id] at hv
  rw [Int.modEq_zero_iff_dvd, ← hv, mul_assoc]
  exact dvd_add (by rw [sq]; exact mul_dvd_mul hx hx)
    (dvd_mul_of_dvd_right (by rw [sq]; exact mul_dvd_mul hy hy) _)

/-- Zhi-Wei Sun, July 17, 2010. Source clause 2: for every prime p with (p/7) = −1, ∑_{k<p} (−1)^k
a(k) ≡ 0 (mod p²).

Moved from `OpenConjectures/NumberTheory/OeisA179537`. -/
public theorem inertPrimeCongruence_holds : inertPrimeCongruence := by
  intro p hp
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro hleg
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hleg
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
  refine (sum_modEq hm.symm).trans (squareValue_modEq hm.symm ?_)
  rw [legendreSym.quadratic_reciprocity' hp2 (by decide : 7 ≠ 2),
    show 7 / 2 = (3 : ℕ) by decide, mul_comm (p / 2) 3, pow_mul,
    show (-1 : ℤ) ^ 3 = -1 by decide] at hleg
  have he := congrArg (Int.castRingHom (ZMod p)) hleg
  simp only [map_mul, map_neg, map_one, map_pow, Int.coe_castRingHom, legendreSym.eq_pow,
    Int.cast_ofNat, Nat.cast_ofNat, ← mul_pow, neg_one_mul, show p / 2 = m by omega] at he
  exact he

end MathlibExt.NumberTheory.OeisA179537Wanted
