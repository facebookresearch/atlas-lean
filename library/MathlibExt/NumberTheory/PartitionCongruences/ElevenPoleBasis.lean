/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# The two expansions of the level eleven basis

Write `G = g/q` for the regular part of the eta product and `H` for half
of the Eisenstein difference. The inputs are `u = H/G = qR`,
`v = E₄(11z)/G²` and `w = E₄(z)/G²`.
The two coordinates at infinity are initially multiplied by `q²` and `q³`.
At the other cusp the same powers clear their poles, and we also multiply
by `11²` and `11³`. The calculations use formal series over a field.
The vanishing test for the two expansions is supplied separately.

The equation of the curve determines each coefficient of the second
coordinate from earlier ones. This avoids dividing by eleven when proving
integrality. In pole order the five Fourier pivots are 1, 2, 3, 5, 4.
-/

open PowerSeries

namespace MathlibExt.PartitionCongruences

variable {K : Type*} [Field K]

/-- The subring of power series with every coefficient in `S`. -/
public noncomputable def seriesOver (S : Subring K) : Subring K⟦X⟧ :=
  (PowerSeries.map S.subtype).range

/-- Membership in `seriesOver S` is tested coefficient by coefficient. -/
public theorem mem_seriesOver {S : Subring K} {f : K⟦X⟧} :
    f ∈ seriesOver S ↔ ∀ n, coeff n f ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩ n
    rw [coeff_map]
    exact (coeff n a).property
  · exact fun h ↦ ⟨_, map_toSubring f S h⟩

/-- Multiplication by any power of the variable preserves and reflects
membership in the coefficient subring. -/
public theorem shift_mem_seriesOver {S : Subring K} {f : K⟦X⟧} (n : ℕ) :
    X ^ n * f ∈ seriesOver S ↔ f ∈ seriesOver S := by
  constructor
  · intro h
    refine mem_seriesOver.mpr fun i ↦ ?_
    rw [← coeff_X_pow_mul f n i]
    exact mem_seriesOver.mp h _
  · intro h
    exact (seriesOver S).mul_mem ((seriesOver S).pow_mem ⟨_, map_X S.subtype⟩ _) h

namespace Eleven

variable {x y : K⟦X⟧} {S : Subring K}

/-- The level eleven curve polynomial in the two Fourier coordinates. -/
@[expose] public noncomputable def equation (x y : K⟦X⟧) : K⟦X⟧ :=
  11 * y ^ 2 - 11 * x ^ 3 + 12 * x * y - x ^ 2 + y

private theorem product_coeff {a b : K⟦X⟧} (n : ℕ) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (ia : ∀ m < n, coeff m a ∈ S) (ib : ∀ m < n, coeff m b ∈ S) :
    coeff n (a * b) ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem fun ⟨i, j⟩ hij ↦ ?_
  have h : i + j = n := Finset.mem_antidiagonal.mp hij
  change coeff i a * coeff j b ∈ S
  by_cases hi : i = 0
  · simp [hi, coeff_zero_eq_constantCoeff_apply, ha]
  by_cases hj : j = 0
  · simp [hj, coeff_zero_eq_constantCoeff_apply, hb]
  exact S.mul_mem (ia i (by omega)) (ib j (by omega))

/-- For a pair on the curve with zero constant terms, if the coefficients
of `x` lie in the subring `S`, then so do the coefficients of `y`. -/
public theorem second_integral (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (he : equation x y = 0) (ix : x ∈ seriesOver S) : y ∈ seriesOver S := by
  have e : y = (x ^ 2 + 11 * x ^ 3) - (12 * (x * y) + 11 * (y * y)) := by
    unfold equation at he
    linear_combination he
  have hi : x ^ 2 + 11 * x ^ 3 ∈ seriesOver S := by
    exact add_mem (pow_mem ix _) (mul_mem (by norm_num) (pow_mem ix _))
  refine mem_seriesOver.mpr fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hxy := product_coeff n hx hy (fun m _ ↦ mem_seriesOver.mp ix m) ih
    have hyy := product_coeff n hy hy ih ih
    have h (k : ℕ) {a : K⟦X⟧} (ha : coeff n a ∈ S) : coeff n ((k : K⟦X⟧) * a) ∈ S := by
      rw [← map_natCast (PowerSeries.C (R := K)) k, coeff_C_mul]
      exact mul_mem (natCast_mem _ _) ha
    rw [e, map_sub, map_add (coeff n) (12 * _)]
    exact sub_mem (mem_seriesOver.mp hi n) (add_mem (h 12 hxy) (h 11 hyy))

private theorem truncated {n : ℕ} {a b : K⟦X⟧}
    (h : let I := Ideal.span ({(X : K⟦X⟧) ^ n} : Set K⟦X⟧)
         let π := Ideal.Quotient.mk I
         π X ^ n = 0 → π a = π b) : X ^ n ∣ a - b := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  apply h
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- The first nine terms of `u = H/G` and `v = E₄(11z)/G²` follow from
the displayed jets of `G, H` and `E₄(11z)`. Here `q = X`. -/
public theorem input_jets {g h e u v : K⟦X⟧}
    (hg : X ^ 9 ∣ g - (1 - 2 * X - X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 -
      2 * X ^ 6 - 2 * X ^ 8))
    (hh : X ^ 9 ∣ h - (5 + 12 * X + 36 * X ^ 2 + 48 * X ^ 3 + 84 * X ^ 4 +
      72 * X ^ 5 + 144 * X ^ 6 + 96 * X ^ 7 + 180 * X ^ 8))
    (he : X ^ 9 ∣ e - 1) (hu : g * u = h) (hv : g ^ 2 * v = e) :
    X ^ 9 ∣ u - (5 + 22 * X + 85 * X ^ 2 + 230 * X ^ 3 + 580 * X ^ 4 +
      1260 * X ^ 5 + 2665 * X ^ 6 + 5170 * X ^ 7 + 9805 * X ^ 8) ∧
    X ^ 9 ∣ v - (1 + 4 * X + 14 * X ^ 2 + 40 * X ^ 3 + 105 * X ^ 4 +
      252 * X ^ 5 + 574 * X ^ 6 + 1240 * X ^ 7 + 2580 * X ^ 8) := by
  have hg0 : constantCoeff g = 1 := by
    simpa [coeff_zero_eq_constantCoeff_apply, sub_eq_zero] using X_pow_dvd_iff.mp hg 0 (by decide)
  have gu : IsUnit g := isUnit_iff_constantCoeff.mpr (by rw [hg0]; exact isUnit_one)
  rw [← gu.dvd_mul_left, ← (gu.pow 2).dvd_mul_left (b := v - _)]
  rw [mul_sub, mul_sub (g ^ 2), hu, hv]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hg hh he
  constructor
  · apply truncated
    dsimp only
    intro hq
    rw [hh, map_mul, hg]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one]
    ring_nf
    simp (disch := decide) only
      [fun m (hm : 9 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, add_zero, sub_zero]
  · apply truncated
    dsimp only
    intro hq
    rw [he, map_mul, map_pow, hg]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one]
    ring_nf
    simp (disch := decide) only
      [fun m (hm : 9 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, add_zero, sub_zero]

/-- In characteristic zero, given the jets of `qR` and `E₄(11z)/G²`, the equations of the
scaled coordinates `a = q²x`, `b = q³y` determine their terms below degree nine. -/
public theorem scaled_jets [CharZero K] {u v a b : K⟦X⟧}
    (hu : X ^ 9 ∣ u - (5 + 22 * X + 85 * X ^ 2 + 230 * X ^ 3 + 580 * X ^ 4 +
      1260 * X ^ 5 + 2665 * X ^ 6 + 5170 * X ^ 7 + 9805 * X ^ 8))
    (hv : X ^ 9 ∣ v - (1 + 4 * X + 14 * X ^ 2 + 40 * X ^ 3 + 105 * X ^ 4 +
      252 * X ^ 5 + 574 * X ^ 6 + 1240 * X ^ 7 + 2580 * X ^ 8))
    (ha : 3000 * a = u ^ 2 - 24 * X * u - 456 * X ^ 2 - 25 * v)
    (hb : 55 * b = (u - 47 * X) * a - 5 * X ^ 3) :
    X ^ 9 ∣ a - X ^ 2 * (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 +
      185 * X ^ 5 + 502 * X ^ 6) ∧
    X ^ 9 ∣ b - X ^ 3 * (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hu hv
  refine and_iff_left_of_imp ?_ |>.mpr ?_
  · intro h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at h
    have h55 : IsUnit (55 : K⟦X⟧) :=
      isUnit_iff_constantCoeff.mpr (by norm_num [map_ofNat])
    rw [← h55.dvd_mul_left, mul_sub, hb]
    apply truncated
    dsimp only
    intro hq
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hu, h]
    ring_nf
    simp (disch := decide) only
      [fun m (hm : 9 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, add_zero]
  · have h3 : IsUnit (3000 : K⟦X⟧) :=
      isUnit_iff_constantCoeff.mpr (by norm_num [map_ofNat])
    rw [← h3.dvd_mul_left, mul_sub, ha]
    apply truncated
    dsimp only
    intro hq
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, hu, hv]
    ring_nf
    simp (disch := decide) only
      [fun m (hm : 9 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, add_zero]

/-- Removing the powers of `q` from the two scaled expansions gives
coordinates with the stated jets at infinity. -/
public theorem unscale {a b : K⟦X⟧}
    (ha : X ^ 9 ∣ a - X ^ 2 * (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 +
      185 * X ^ 5 + 502 * X ^ 6))
    (hb : X ^ 9 ∣ b - X ^ 3 * (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5)) :
    ∃ x y, a = X ^ 2 * x ∧ b = X ^ 3 * y ∧
      X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5) ∧
      X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5 +
    X ^ 6 * (502 + X * s), X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5 +
    X ^ 6 * t, ?_, ?_, ⟨502 + X * s, ?_⟩, ⟨t, ?_⟩⟩
  · linear_combination hs
  · linear_combination ht
  · ring
  · ring

/-- With the displayed jets of `x` and `y`, the curve polynomial vanishes
through degree five at infinity. -/
public theorem equation_jet
    (hx : X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5))
    (hy : X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5)) :
    X ^ 6 ∣ equation x y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hx hy
  rw [← sub_zero (equation x y)]
  apply truncated
  dsimp only
  intro hq
  simp only [equation, map_add, map_mul, map_sub, map_pow, map_ofNat, map_zero, hx, hy]
  ring_nf
  simp (disch := decide) only
      [fun m (hm : 6 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, sub_zero, neg_zero]

/-- After the Fricke substitution put `a = 11²q²x(Wz)` and `b = 11³q³y(Wz)`.
This is the transformed curve polynomial multiplied by `11⁵q⁶`. -/
@[expose] public noncomputable def frickeEquation (a b : K⟦X⟧) : K⟦X⟧ :=
  b ^ 2 - a ^ 3 + 12 * X * a * b - 11 * X ^ 2 * a ^ 2 + 121 * X ^ 3 * b

/-- The curve identity follows from the displayed jets at infinity, the
fact that both scaled Fricke coordinates have constant term one, and a
two-cusp vanishing criterion. The criterion requires any pair in `P` whose
first member vanishes to order at least six and whose second has zero
constant term to have zero first member. The pair of curve expansions
must belong to `P`. -/
public theorem curve {a b : K⟦X⟧} {P : K⟦X⟧ → K⟦X⟧ → Prop}
    (hx : X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5))
    (hy : X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5))
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (hpair : P (equation x y) (frickeEquation a b))
    (hzero : ∀ f g, P f g → X ^ 6 ∣ f → X ∣ g → f = 0) :
    equation x y = 0 := by
  apply hzero _ _ hpair (equation_jet hx hy)
  rw [X_dvd_iff]
  simp [frickeEquation, ha, hb]

private theorem clear [CharZero K] {f : K⟦X⟧} (h : (3000 : K)⁻¹ ∈ S)
    (hf : 3000 * f ∈ seriesOver S) : f ∈ seriesOver S := by
  have he : C (3000 : K)⁻¹ * (3000 * f) = f := by
    rw [← mul_assoc, ← map_ofNat (PowerSeries.C (R := K)) 3000, ← map_mul,
      inv_mul_cancel₀ (by norm_num), map_one, one_mul]
  rw [← he]
  exact mul_mem (show C (3000 : K)⁻¹ ∈ seriesOver S from
    ⟨C (⟨_, h⟩ : S), map_C S.subtype _⟩) hf

private theorem clear_five [CharZero K] {f : K⟦X⟧} (h : (3000 : K)⁻¹ ∈ S)
    (hf : 5 * f ∈ seriesOver S) : f ∈ seriesOver S := by
  apply clear h
  rw [show 3000 * f = 600 * (5 * f) by ring]
  exact mul_mem (by norm_num) hf

/-- In characteristic zero, assume that the coefficient subring contains
`1/3000` and all coefficients of `u = qR` and `w = E₄(z)/G²`, whose
constant terms are 5 and 1. Then the two scaled coordinates defined by
the Fricke formulas have constant term 1 and coefficients in that subring. -/
public theorem fricke_coordinates [CharZero K] {u w a b : K⟦X⟧}
    (hs : (3000 : K)⁻¹ ∈ S) (iu : u ∈ seriesOver S) (iw : w ∈ seriesOver S)
    (hu : constantCoeff u = 5) (hw : constantCoeff w = 1)
    (ha : 3000 * a = 121 * (u ^ 2 - 24 * X * u - 456 * X ^ 2) - 25 * w)
    (hb : 5 * b = (u - 47 * X) * a - 605 * X ^ 3) :
    constantCoeff a = 1 ∧ constantCoeff b = 1 ∧ a ∈ seriesOver S ∧ b ∈ seriesOver S := by
  have iX : X ∈ seriesOver S := ⟨_, map_X S.subtype⟩
  have ia : a ∈ seriesOver S := by
    apply clear hs
    rw [ha]
    exact sub_mem (mul_mem (by norm_num) (sub_mem (sub_mem (pow_mem iu 2)
      (mul_mem (mul_mem (by norm_num) iX) iu)) (mul_mem (by norm_num) (pow_mem iX 2))))
      (mul_mem (by norm_num) iw)
  have ca := congrArg constantCoeff ha
  have cb := congrArg constantCoeff hb
  norm_num [map_ofNat, hu, hw] at ca cb
  refine ⟨ca, cb.trans ca, ia, clear_five hs ?_⟩
  rw [hb]
  exact sub_mem (mul_mem (sub_mem iu (mul_mem (by norm_num) iX)) ia)
    (mul_mem (by norm_num) (pow_mem iX 3))

/-- In characteristic zero, `1/3000 ∈ S` suffices to pass from integral
inputs `u, v` to the first coordinate in the scaled formula at infinity. -/
public theorem first_integral [CharZero K] {u v : K⟦X⟧}
    (hs : (3000 : K)⁻¹ ∈ S) (iu : u ∈ seriesOver S) (iv : v ∈ seriesOver S)
    (ha : 3000 * (X ^ 2 * x) = u ^ 2 - 24 * X * u - 456 * X ^ 2 - 25 * v) :
    x ∈ seriesOver S := by
  have iX : X ∈ seriesOver S := ⟨_, map_X S.subtype⟩
  apply (shift_mem_seriesOver 2).mp
  apply clear hs
  rw [ha]
  exact sub_mem (sub_mem (sub_mem (pow_mem iu 2) (mul_mem (mul_mem (by norm_num) iX) iu))
    (mul_mem (by norm_num) (pow_mem iX 2))) (mul_mem (by norm_num) iv)

end Eleven

/-- A series with coefficients in `S` and leading term `Xⁿ`, including
coefficient one at that degree. -/
@[expose] public def Pivot (S : Subring K) (n : ℕ) (f : K⟦X⟧) : Prop :=
  ∃ a ∈ seriesOver S, constantCoeff a = 1 ∧ f = X ^ n * a

/-- Multiplying two integral series with monic leading terms adds their
leading degrees. -/
public theorem Pivot.mul {S : Subring K} {n m : ℕ} {f g : K⟦X⟧}
    (hf : Pivot S n f) (hg : Pivot S m g) : Pivot S (n + m) (f * g) := by
  obtain ⟨a, ia, ca, rfl⟩ := hf
  obtain ⟨b, ib, cb, rfl⟩ := hg
  exact ⟨a * b, mul_mem ia ib, by simp [ca, cb], by rw [pow_add]; ring⟩

namespace Eleven

variable {S : Subring K} {x y : K⟦X⟧}

private theorem from_jet {n : ℕ} {f : K⟦X⟧} (fi : f ∈ seriesOver S)
    (hf : X ^ (n + 1) ∣ f - X ^ n) : Pivot S n f := by
  obtain ⟨t, ht⟩ := hf
  have he : f = X ^ n * (1 + X * t) := by
    rw [pow_succ] at ht
    linear_combination ht
  rw [he] at fi
  exact ⟨_, (shift_mem_seriesOver n).mp fi, by simp, he⟩

/-- If `x,y` have the given jets and satisfy the curve equation with
the coefficients of `x` in the subring, and `t` and `r` have coefficients
in the subring and constant term one, the series `x, y, x²−y, q⁵t, q⁴tr`
have leading terms `q, q², q³, q⁵, q⁴`, respectively, and all their
coefficients lie in the subring. -/
public theorem fourier_pivots {t r : K⟦X⟧}
    (hx : X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5))
    (hy : X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5))
    (he : equation x y = 0) (ix : x ∈ seriesOver S)
    (it : t ∈ seriesOver S) (ir : r ∈ seriesOver S)
    (ct : constantCoeff t = 1) (cr : constantCoeff r = 1) :
    Pivot S 1 x ∧ Pivot S 2 y ∧ Pivot S 3 (x ^ 2 - y) ∧
      Pivot S 5 (X ^ 5 * t) ∧ Pivot S 4 (X ^ 4 * (t * r)) := by
  have cx : constantCoeff x = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp hx 0 (by decide)
  have cy : constantCoeff y = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using X_pow_dvd_iff.mp hy 0 (by decide)
  have iy := second_integral cx cy he ix
  obtain ⟨s, hs⟩ := hx
  obtain ⟨u, hu⟩ := hy
  refine ⟨from_jet ix ?_, from_jet iy ?_,
    from_jet (sub_mem (pow_mem ix _) iy) ?_, ⟨_, it, ct, rfl⟩,
    ⟨_, mul_mem it ir, by simp [ct, cr], rfl⟩⟩
  · refine ⟨5 + 19 * X + 63 * X ^ 2 + 185 * X ^ 3 + X ^ 4 * s, ?_⟩
    linear_combination hs
  · refine ⟨9 + 49 * X + 214 * X ^ 2 + X ^ 3 * u, ?_⟩
    linear_combination hu
  · apply truncated
    dsimp only
    intro hq
    rw [sub_eq_iff_eq_add.mp hs, sub_eq_iff_eq_add.mp hu]
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat]
    ring_nf
    simp (disch := decide) only
      [fun m (hm : 4 ≤ m) ↦ pow_eq_zero_of_le hm hq, zero_mul, add_zero, sub_zero]

/-- Suppose the series `a, b, t, r` have coefficients in `S` and
constant term one. Then the five scaled Fricke series
`a, b, a²−11Xb, t, tr` also have coefficients in `S` and constant term one. -/
public theorem fricke_pivots {a b t r : K⟦X⟧}
    (ia : a ∈ seriesOver S) (ib : b ∈ seriesOver S)
    (it : t ∈ seriesOver S) (ir : r ∈ seriesOver S)
    (ca : constantCoeff a = 1) (cb : constantCoeff b = 1)
    (ct : constantCoeff t = 1) (cr : constantCoeff r = 1) :
    Pivot S 0 a ∧ Pivot S 0 b ∧ Pivot S 0 (a ^ 2 - 11 * X * b) ∧
      Pivot S 0 t ∧ Pivot S 0 (t * r) := by
  have iX : X ∈ seriesOver S := ⟨_, map_X S.subtype⟩
  exact ⟨⟨a, ia, ca, by simp⟩, ⟨b, ib, cb, by simp⟩,
    ⟨a ^ 2 - 11 * X * b, sub_mem (pow_mem ia 2) (mul_mem (mul_mem (by norm_num) iX) ib),
      by simp [ca], by simp⟩,
    ⟨t, it, ct, by simp⟩, ⟨_, mul_mem it ir, by simp [ct, cr], by simp⟩⟩

end Eleven

end MathlibExt.PartitionCongruences
