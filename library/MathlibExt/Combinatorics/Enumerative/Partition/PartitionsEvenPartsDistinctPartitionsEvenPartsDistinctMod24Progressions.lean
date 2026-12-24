/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Int.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1SqDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence

/-!
# Congruences modulo 24 for partitions with distinct even parts

Proves `partitionsEvenPartsDistinct_mod24_progressions`: for every natural number `n`, the number
of partitions with distinct even parts is divisible by `24` at `225 n + 43`, `225 n + 88`,
`225 n + 133` and `225 n + 223`.

The two prime-power parts are proved separately.

* Modulo `3`, every argument has the form `9 m + 7`. The generating function `f_4 / f_1` is reduced
  modulo three and dissected twice with the three-dissections of `f_1^2 / f_2`, `f_2^2 / f_1`,
  `f_2 / f_1^2` and `f_2 / (f_1 f_4)`.
* Modulo `8`, the square recurrence gives `ped(q) φ(-q^2) = ψ(q)` with `φ(-q^2) = 1 + 2 A`.
  Inverting `1 + 2 A` modulo `8` leaves representations of `8 N + 1` as `s^2`, `s^2 + 16 t^2`
  and `s^2 + 32 t^2`. None exist, since `3` and `5` divide `8 N + 1` exactly once.

## References

Hemjyoti Nath, *New Congruences for Partitions Where the Even Parts Are Distinct*, INTEGERS 24
(2024), Article A79, Theorem 1.1.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace PartitionsEvenPartsDistinctMod24Aux

/-! ### The generating function `f_4 / f_1` -/

private def pedWeight (i c : ℕ) : ℤ := if Even i ∧ c ≠ 1 then 0 else 1

private noncomputable def pedSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (distinctEvenPartsCount n : ℤ)

private theorem coeff_pedSeries (n : ℕ) : coeff n pedSeries = (distinctEvenPartsCount n : ℤ) :=
  coeff_mk _ _

private theorem genFun_pedWeight : Nat.Partition.genFun pedWeight = pedSeries := by
  classical
  ext n
  rw [Nat.Partition.coeff_genFun, coeff_pedSeries]
  calc
    _ = ∑ p : Nat.Partition n,
        if (∀ i ∈ p.parts, Even i → p.parts.count i = 1) then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
      by_cases h : ∀ i ∈ p.parts, Even i → p.parts.count i = 1
      · rw [ite_eq_left h]
        exact Finset.prod_eq_one fun i hi => by
          by_cases he : Even i
          · simp [pedWeight, h i (Multiset.mem_toFinset.mp hi) he]
          · simp [pedWeight, he]
      · obtain ⟨i, hi, he, hn⟩ : ∃ i ∈ p.parts, Even i ∧ p.parts.count i ≠ 1 := by
          simpa using h
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) (by simp [pedWeight, he, hn])
    _ = _ := by rw [← Finset.sum_filter]; simp [distinctEvenPartsCount]

private noncomputable def pedFactor (i : ℕ) : ℤ⟦X⟧ :=
  1 + ∑' j : ℕ, (pedWeight i (j + 1)) • X ^ (i * (j + 1))

private theorem pedFactor_even (i : ℕ) (he : Even i) : pedFactor i = 1 + X ^ i := by
  rw [pedFactor, tsum_eq_single 0]
  · simp [pedWeight]
  · intro j hj
    simp [pedWeight, he, hj]

private theorem pedFactor_mul_sub_odd (i : ℕ) (hi : i ≠ 0) (ho : Odd i) :
    pedFactor i * (1 - X ^ i) = 1 := by
  let y := (X : ℤ⟦X⟧) ^ i
  have hy : constantCoeff y = 0 := by simp [y, hi]
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy
  have hg := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy
  have he : pedFactor i = 1 + y * ∑' j : ℕ, y ^ j := by
    rw [pedFactor, ← hs.tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    simp [pedWeight, (Nat.not_even_iff_odd.mpr ho), y, pow_mul, pow_succ']
  change pedFactor i * (1 - y) = 1
  rw [he]
  linear_combination y * hg

private theorem continuous_expand {k : ℕ} (hk : k ≠ 0) : Continuous (expand k hk (R := ℤ)) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hd : k ∣ n
  · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / k)).tendsto F
  · simp [coeff_expand, hd]

private theorem pedSeries_mul_euler : pedSeries * qEulerProduct 1 = qEulerProduct 4 := by
  rw [qEulerProduct_one, qEulerProduct_eq_expand 4 (by decide), ← genFun_pedWeight]
  let f (j : ℕ) : ℤ⟦X⟧ := if Odd (j + 1) then 1 else 1 - X ^ (2 * (j + 1))
  have hEuler := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hPed : HasProd (fun j : ℕ => pedFactor (j + 1)) (Nat.Partition.genFun pedWeight) :=
    Nat.Partition.hasProd_genFun pedWeight
  have hProd : HasProd f (Nat.Partition.genFun pedWeight * pentagonalSeries ℤ) := by
    refine (hPed.mul hEuler).congr_fun fun j => ?_
    by_cases ho : Odd (j + 1)
    · simpa [f, ho] using (pedFactor_mul_sub_odd _ j.succ_ne_zero ho).symm
    · have he := Nat.not_odd_iff_even.mp ho
      simp only [f, ite_eq_right ho, pedFactor_even _ he, pow_mul]
      ring
  have hEven : HasProd (fun j => f (2 * j)) 1 := by
    apply hasProd_one.congr_fun
    simp [f, parity_simps]
  have hOdd : HasProd (fun j => f (2 * j + 1))
      (expand 4 (by decide) (pentagonalSeries ℤ)) := by
    refine (hEuler.map _ (continuous_expand (k := 4) (by decide))).congr_fun fun j => ?_
    have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
    simp only [Function.comp_apply, f, Nat.not_odd_iff_even.mpr he, ite_false,
      map_sub, map_one, map_pow, expand_X, ← pow_mul]
    congr 2
    omega
  exact hProd.unique (by simpa only [one_mul] using hEven.even_mul_odd hOdd)

/-! ### Modulo three -/

local notation "R" => (ZMod 3)⟦X⟧

private noncomputable def e (k : ℕ) : R :=
  map (Int.castRingHom (ZMod 3)) (qEulerProduct k)

private theorem e_constant (k : ℕ) (hk : 1 ≤ k) : constantCoeff (e k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp only [e, coeff_map, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct hk, Int.coe_castRingHom, Int.cast_one]

private theorem e_cube (k : ℕ) (hk : 1 ≤ k) : e k ^ 3 = e (3 * k) := by
  ext n
  have h := qEulerProduct_pow_prime_pow_congruence 3 1 1 k (by decide)
    (by decide) (by decide) hk n
  have hc : ((coeff n (qEulerProduct k ^ 3) : ℤ) : ZMod 3) =
      ((coeff n (qEulerProduct (3 * k)) : ℤ) : ZMod 3) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
    simpa only [pow_one, mul_one, Nat.sub_self, pow_zero] using h
  simpa only [e, ← map_pow, coeff_map, Int.coe_castRingHom] using hc

private noncomputable def u (k : ℕ) : Rˣ :=
  if hk : 1 ≤ k then
    { val := e k
      inv := invOfUnit (e k) 1
      val_inv := mul_invOfUnit (e k) 1 (by simpa using e_constant k hk)
      inv_val := invOfUnit_mul (e k) 1 (by simpa using e_constant k hk) }
  else 1

private theorem coe_u (k : ℕ) (hk : 1 ≤ k) : (u k : R) = e k := by
  simp [u, hk]

private theorem map_q (k : ℕ) (hk : 1 ≤ k) :
    map (Int.castRingHom (ZMod 3)) (qEulerProduct k) = (u k : R) :=
  (coe_u k hk).symm

private theorem u_cube (k : ℕ) (hk : 1 ≤ k) : u k ^ 3 = u (3 * k) := by
  apply Units.val_injective
  simpa only [Units.val_pow_eq_pow_val, coe_u k hk, coe_u (3 * k) (by omega)] using e_cube k hk

private theorem e_expand (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    e (p * k) = expand p (by omega) (e k) := by
  simp only [e, qEulerProduct_eq_expand (p * k) (by positivity),
    qEulerProduct_eq_expand k (by omega), expand_mul_eq_comp p (by omega) k (by omega),
    AlgHom.comp_apply, map_expand]

private theorem u_expand (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    u (p * k) = Units.map (expand p (by omega)).toMonoidHom (u k) := by
  apply Units.val_injective
  simpa [Units.coe_map, coe_u k hk, coe_u (p * k) (by nlinarith)] using e_expand p k hp hk

private theorem u3 : u 3 = u 1 ^ 3 := (u_cube 1 (by decide)).symm

private theorem u6 : u 6 = u 2 ^ 3 := (u_cube 2 (by decide)).symm

private theorem u9 : u 9 = u 3 ^ 3 := (u_cube 3 (by decide)).symm

private theorem u12 : u 12 = u 4 ^ 3 := (u_cube 4 (by decide)).symm

private theorem u18 : u 18 = u 6 ^ 3 := (u_cube 6 (by decide)).symm

private theorem u36 : u 36 = u 12 ^ 3 := (u_cube 12 (by decide)).symm

/-- Proves an identity between quotients of the units `u k` after reducing every index to
`1`, `2` and `4` with the cube relations. -/
local macro "unit_eq" : tactic => `(tactic| (
  rw [← div_eq_one]
  simp only [u36, u18, u12, u9, u6, u3, div_pow, mul_pow, div_mul_div_comm, mul_div_assoc',
    div_mul_eq_mul_div, div_div, div_div_eq_mul_div, inv_eq_one_div, one_mul, mul_one]
  rw [div_eq_one]
  apply Units.val_injective
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
  ring))

private noncomputable def triple : R →+* R := (expand 3 (by decide)).toRingHom

private noncomputable def double : R →+* R := (expand 2 (by decide)).toRingHom

private theorem triple_cube (f : R) : triple f = f ^ 3 := by
  simpa [triple, ZMod.card] using FiniteField.PowerSeries.expand_card f

private theorem triple_unit (x : Rˣ) : triple (x : R) = ((x ^ 3 : Rˣ) : R) := by
  rw [triple_cube, Units.val_pow_eq_pow_val]

private theorem double_triple (f : R) : double (triple f) = triple (double f) := by
  rw [triple_cube, map_pow, triple_cube]

private theorem triple_X : triple (X : R) = X ^ 3 := by
  simp [triple]

private theorem double_X : double (X : R) = X ^ 2 := by
  simp [double]

private theorem double_val {x y : Rˣ} (h : Units.map double.toMonoidHom x = y) :
    double (x : R) = y := by
  simpa [Units.coe_map] using congrArg Units.val h

private noncomputable def slice (r : ℕ) : R →+ R where
  toFun f := mk fun n => coeff (3 * n + r) f
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

private theorem coeff_slice (r n : ℕ) (f : R) : coeff n (slice r f) = coeff (3 * n + r) f := by
  change coeff n (mk fun k => coeff (3 * k + r) f) = coeff (3 * n + r) f
  simp only [coeff_mk]

private theorem slice_shift (r s : ℕ) (f : R) (hr : r < 3) (hs : s < 3) :
    slice r (X ^ s * triple f) = if r = s then f else 0 := by
  by_cases hrs : r = s
  · rw [ite_eq_left hrs]
    subst s
    ext n
    rw [coeff_slice]
    have hle : r ≤ 3 * n + r := by omega
    simp [coeff_X_pow_mul', hle, triple, coeff_expand_mul]
  · rw [ite_eq_right hrs]
    ext n
    rw [coeff_slice, map_zero]
    by_cases hle : s ≤ 3 * n + r
    · have hdiv : ¬ 3 ∣ 3 * n + r - s := by omega
      simp [coeff_X_pow_mul', triple, hle, coeff_expand, hdiv]
    · simp [coeff_X_pow_mul', hle]

private theorem slice_dissection (r : ℕ) (hr : r < 3) (a b c : R) :
    slice r (X ^ 0 * triple a + X ^ 1 * triple b + X ^ 2 * triple c) =
      if r = 0 then a else if r = 1 then b else c := by
  simp only [map_add, slice_shift r 0 a hr (by decide), slice_shift r 1 b hr (by decide),
    slice_shift r 2 c hr (by decide)]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp

private theorem split_two {a b c d x y z : Rˣ} (κ : R) (h : (a : R) = b + κ * c)
    (hx : a / d = x) (hy : b / d = y) (hz : c / d = z) : (x : R) = y + κ * z := by
  rw [← hx, ← hy, ← hz]
  simp only [div_eq_mul_inv, Units.val_mul]
  rw [h]
  ring

private theorem split_three {a b c c' d x y z t : Rˣ} (κ μ : R)
    (h : (a : R) = b + κ * c + μ * c') (hx : a / d = x) (hy : b / d = y) (hz : c / d = z)
    (ht : c' / d = t) : (x : R) = y + κ * z + μ * t := by
  rw [← hx, ← hy, ← hz, ← ht]
  simp only [div_eq_mul_inv, Units.val_mul]
  rw [h]
  ring

/-- The three-dissection of `φ(-q) = f_1^2 / f_2`. -/
private theorem phi_split :
    ((u 1 ^ 2 / u 2 : Rˣ) : R) = triple ((u 3 ^ 2 / u 6 : Rˣ) : R) +
      (-2 * X) * triple ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) := by
  have h : ((u 1 ^ 2 * u 6 * u 9 * u 18 : Rˣ) : R) = ((u 2 * u 6 * u 9 ^ 3 : Rˣ) : R) +
      (-2 * X) * ((u 2 * u 3 * u 18 ^ 3 : Rˣ) : R) := by
    have h := congrArg (map (Int.castRingHom (ZMod 3))) qEulerProduct_sq_div_three_dissection
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_X, map_q 1 (by decide),
      map_q 2 (by decide), map_q 3 (by decide), map_q 6 (by decide), map_q 9 (by decide),
      map_q 18 (by decide)] at h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination h
  rw [triple_unit, triple_unit]
  exact split_two (d := u 2 * u 6 * u 9 * u 18) _ h (by unit_eq) (by unit_eq) (by unit_eq)

/-- The three-dissection of `ψ(q) = f_2^2 / f_1`. -/
private theorem psi_split :
    ((u 2 ^ 2 / u 1 : Rˣ) : R) = triple ((u 2 * u 3 ^ 2 / (u 1 * u 6) : Rˣ) : R) +
      X * triple ((u 6 ^ 2 / u 3 : Rˣ) : R) := by
  have h : ((u 2 ^ 2 * u 3 * u 9 * u 18 : Rˣ) : R) = ((u 1 * u 6 * u 9 ^ 3 : Rˣ) : R) +
      X * ((u 1 * u 3 * u 18 ^ 3 : Rˣ) : R) := by
    have h := congrArg (map (Int.castRingHom (ZMod 3))) f2_sq_div_f1_dissection
    simp only [map_mul, map_pow, map_add, map_X, map_q 1 (by decide),
      map_q 2 (by decide), map_q 3 (by decide), map_q 6 (by decide), map_q 9 (by decide),
      map_q 18 (by decide)] at h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination h
  rw [triple_unit, triple_unit]
  exact split_two (d := u 1 * u 3 * u 9 * u 18) _ h (by unit_eq) (by unit_eq) (by unit_eq)

/-- The three-dissection of `1 / φ(-q) = f_2 / f_1^2`. -/
private theorem inv_phi_split :
    ((u 2 / u 1 ^ 2 : Rˣ) : R) = triple ((u 2 ^ 4 * u 3 ^ 6 / (u 1 ^ 8 * u 6 ^ 3) : Rˣ) : R) +
      (2 * X) * triple ((u 2 ^ 3 * u 3 ^ 3 / u 1 ^ 7 : Rˣ) : R) +
      (4 * X ^ 2) * triple ((u 2 ^ 2 * u 6 ^ 3 / u 1 ^ 6 : Rˣ) : R) := by
  have h : ((u 2 * u 3 ^ 8 * u 18 ^ 3 : Rˣ) : R) = ((u 1 ^ 2 * u 6 ^ 4 * u 9 ^ 6 : Rˣ) : R) +
      (2 * X) * ((u 1 ^ 2 * u 3 * u 6 ^ 3 * u 9 ^ 3 * u 18 ^ 3 : Rˣ) : R) +
      (4 * X ^ 2) * ((u 1 ^ 2 * u 3 ^ 2 * u 6 ^ 2 * u 18 ^ 6 : Rˣ) : R) := by
    have h := congrArg (map (Int.castRingHom (ZMod 3))) f2_div_f1_sq_dissection
    simp only [map_mul, map_pow, map_add, map_ofNat, map_X, map_q 1 (by decide),
      map_q 2 (by decide), map_q 3 (by decide), map_q 6 (by decide), map_q 9 (by decide),
      map_q 18 (by decide)] at h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination h
  rw [triple_unit, triple_unit, triple_unit]
  exact split_three (d := u 1 ^ 2 * u 3 ^ 8 * u 18 ^ 3) _ _ h (by unit_eq) (by unit_eq)
    (by unit_eq) (by unit_eq)

/-- The three-dissection of `f_2 / (f_1 f_4)`. -/
private theorem quotient_split :
    ((u 2 / (u 1 * u 4) : Rˣ) : R) =
      triple ((u 6 ^ 9 / (u 1 ^ 2 * u 3 ^ 3 * u 4 ^ 2 * u 12 ^ 3) : Rˣ) : R) +
      X * triple ((u 2 ^ 2 * u 6 ^ 3 / (u 1 ^ 3 * u 4 ^ 3) : Rˣ) : R) +
      X ^ 2 * triple ((u 2 ^ 4 * u 3 ^ 3 * u 12 ^ 3 / (u 1 ^ 4 * u 4 ^ 4 * u 6 ^ 3) : Rˣ) : R) := by
  have h : ((u 2 * u 3 ^ 4 * u 9 ^ 3 * u 12 ^ 4 * u 18 ^ 3 * u 36 ^ 3 : Rˣ) : R) =
      ((u 1 * u 3 ^ 2 * u 4 * u 12 ^ 2 * u 18 ^ 12 : Rˣ) : R) +
      X * ((u 1 * u 3 * u 4 * u 6 ^ 2 * u 9 ^ 3 * u 12 * u 18 ^ 6 * u 36 ^ 3 : Rˣ) : R) +
      X ^ 2 * ((u 1 * u 4 * u 6 ^ 4 * u 9 ^ 6 * u 36 ^ 6 : Rˣ) : R) := by
    have h := congrArg (map (Int.castRingHom (ZMod 3))) f2_div_f1_f4_dissection
    simp only [map_mul, map_pow, map_add, map_X, map_q 1 (by decide),
      map_q 2 (by decide), map_q 3 (by decide), map_q 4 (by decide), map_q 6 (by decide),
      map_q 9 (by decide), map_q 12 (by decide), map_q 18 (by decide),
      map_q 36 (by decide)] at h
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination h
  rw [triple_unit, triple_unit, triple_unit]
  exact split_three (d := u 1 * u 3 ^ 4 * u 4 * u 9 ^ 3 * u 12 ^ 4 * u 18 ^ 3 * u 36 ^ 3) _ _ h
    (by unit_eq) (by unit_eq) (by unit_eq) (by unit_eq)

private theorem double_phi : double ((u 1 ^ 2 / u 2 : Rˣ) : R) = ((u 2 ^ 2 / u 4 : Rˣ) : R) :=
  double_val (by simp only [double, map_pow, map_div, ← u_expand 2 1 (by decide) (by decide),
    ← u_expand 2 2 (by decide) (by decide)])

private theorem double_phiA : double ((u 3 ^ 2 / u 6 : Rˣ) : R) = ((u 6 ^ 2 / u 12 : Rˣ) : R) :=
  double_val (by simp only [double, map_pow, map_div, ← u_expand 2 3 (by decide) (by decide),
    ← u_expand 2 6 (by decide) (by decide)])

private theorem double_phiB : double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) =
    ((u 2 * u 12 ^ 2 / (u 4 * u 6) : Rˣ) : R) :=
  double_val (by simp only [double, map_mul, map_pow, map_div,
    ← u_expand 2 1 (by decide) (by decide), ← u_expand 2 2 (by decide) (by decide),
    ← u_expand 2 3 (by decide) (by decide), ← u_expand 2 6 (by decide) (by decide)])

private theorem double_invPhi : double ((u 2 / u 1 ^ 2 : Rˣ) : R) = ((u 4 / u 2 ^ 2 : Rˣ) : R) :=
  double_val (by simp only [double, map_pow, map_div, ← u_expand 2 1 (by decide) (by decide),
    ← u_expand 2 2 (by decide) (by decide)])

private theorem double_E1 : double ((u 2 ^ 3 * u 3 ^ 3 / u 1 ^ 7 : Rˣ) : R) =
    ((u 4 ^ 3 * u 6 ^ 3 / u 2 ^ 7 : Rˣ) : R) :=
  double_val (by simp only [double, map_mul, map_pow, map_div,
    ← u_expand 2 1 (by decide) (by decide), ← u_expand 2 2 (by decide) (by decide),
    ← u_expand 2 3 (by decide) (by decide)])

private noncomputable def pedMod3 : R := map (Int.castRingHom (ZMod 3)) pedSeries

private theorem pedMod3_eq : pedMod3 = ((u 4 / u 1 : Rˣ) : R) := by
  have h : pedMod3 * (u 1 : R) = (u 4 : R) := by
    rw [← map_q 1 (by decide), ← map_q 4 (by decide), pedMod3, ← map_mul, pedSeries_mul_euler]
  calc
    pedMod3 = pedMod3 * (u 1 : R) * ((u 1)⁻¹ : Rˣ) := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = ((u 4 / u 1 : Rˣ) : R) := by rw [h, div_eq_mul_inv, Units.val_mul]

/-- The first slice: `pedMod3` in terms of the dissections of `ψ(q)` and `φ(-q^2)`. -/
private theorem pedMod3_split : pedMod3 =
    X ^ 0 * triple (((u 2 * u 3 ^ 2 / (u 1 * u 6) : Rˣ) : R) *
        double ((u 3 ^ 2 / u 6 : Rˣ) : R) ^ 2 * ((u 4 / u 2 ^ 2 : Rˣ) : R) +
      2 * (-2) * X * ((u 6 ^ 2 / u 3 : Rˣ) : R) * double ((u 3 ^ 2 / u 6 : Rˣ) : R) *
        double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) * ((u 4 / u 2 ^ 2 : Rˣ) : R)) +
    X ^ 1 * triple (((u 6 ^ 2 / u 3 : Rˣ) : R) * double ((u 3 ^ 2 / u 6 : Rˣ) : R) ^ 2 *
        ((u 4 / u 2 ^ 2 : Rˣ) : R) +
      (-2) ^ 2 * X * ((u 2 * u 3 ^ 2 / (u 1 * u 6) : Rˣ) : R) *
        double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) ^ 2 * ((u 4 / u 2 ^ 2 : Rˣ) : R)) +
    X ^ 2 * triple (2 * (-2) * ((u 2 * u 3 ^ 2 / (u 1 * u 6) : Rˣ) : R) *
        double ((u 3 ^ 2 / u 6 : Rˣ) : R) * double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) *
        ((u 4 / u 2 ^ 2 : Rˣ) : R) +
      (-2) ^ 2 * X * ((u 6 ^ 2 / u 3 : Rˣ) : R) *
        double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R) ^ 2 * ((u 4 / u 2 ^ 2 : Rˣ) : R)) := by
  have hP : pedMod3 = ((u 2 ^ 2 / u 1 : Rˣ) : R) * double ((u 1 ^ 2 / u 2 : Rˣ) : R) ^ 2 *
      triple ((u 4 / u 2 ^ 2 : Rˣ) : R) := by
    rw [pedMod3_eq, double_phi, triple_unit, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← Units.val_mul]
    refine congrArg Units.val ?_
    unit_eq
  have hD : double ((u 1 ^ 2 / u 2 : Rˣ) : R) =
      triple (double ((u 3 ^ 2 / u 6 : Rˣ) : R)) +
        (-2 * X ^ 2) * triple (double ((u 1 * u 6 ^ 2 / (u 2 * u 3) : Rˣ) : R)) := by
    rw [phi_split]
    simp only [map_add, map_mul, map_neg, map_ofNat, double_X, double_triple]
  rw [hP, hD, psi_split]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, triple_X]
  ring

/-- The first slice of `pedMod3` as a combination of the dissected quotients. -/
private theorem slice_one_eq : slice 1 pedMod3 =
    triple ((u 2 ^ 6 / (u 1 * u 4 ^ 2) : Rˣ) : R) * double ((u 2 / u 1 ^ 2 : Rˣ) : R) +
      (-2) ^ 2 * X * (triple ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
        ((u 2 / (u 1 * u 4) : Rˣ) : R)) := by
  rw [pedMod3_split, slice_dissection 1 (by decide), ite_eq_right (show ¬ (1 : ℕ) = 0 by decide),
    ite_eq_left (show (1 : ℕ) = 1 from rfl)]
  rw [double_phiA, double_phiB, double_invPhi, triple_unit, triple_unit]
  have h1 : ((u 6 ^ 2 / u 3 : Rˣ) : R) * ((u 6 ^ 2 / u 12 : Rˣ) : R) ^ 2 =
      (((u 2 ^ 6 / (u 1 * u 4 ^ 2)) ^ 3 : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    refine congrArg Units.val ?_
    unit_eq
  have h2 : ((u 2 * u 3 ^ 2 / (u 1 * u 6) : Rˣ) : R) *
      ((u 2 * u 12 ^ 2 / (u 4 * u 6) : Rˣ) : R) ^ 2 * ((u 4 / u 2 ^ 2 : Rˣ) : R) =
      (((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3) ^ 3 : Rˣ) : R) * ((u 2 / (u 1 * u 4) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    unit_eq
  linear_combination ((u 4 / u 2 ^ 2 : Rˣ) : R) * h1 + (-2) ^ 2 * X * h2

private theorem six_eq_zero : (6 : R) = 0 := by
  rw [show (6 : R) = C (6 : ZMod 3) from (map_ofNat C 6).symm,
    show (6 : ZMod 3) = 0 by decide, map_zero]

/-- The first slice of `pedMod3`, dissected a second time. -/
private theorem slice_one_split : slice 1 pedMod3 =
    X ^ 0 * triple (((u 2 ^ 6 / (u 1 * u 4 ^ 2) : Rˣ) : R) *
        double ((u 2 ^ 4 * u 3 ^ 6 / (u 1 ^ 8 * u 6 ^ 3) : Rˣ) : R) +
      (-2) ^ 2 * X * ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
        ((u 2 ^ 4 * u 3 ^ 3 * u 12 ^ 3 / (u 1 ^ 4 * u 4 ^ 4 * u 6 ^ 3) : Rˣ) : R)) +
    X ^ 1 * triple (4 * X * ((u 2 ^ 6 / (u 1 * u 4 ^ 2) : Rˣ) : R) *
        double ((u 2 ^ 2 * u 6 ^ 3 / u 1 ^ 6 : Rˣ) : R) +
      (-2) ^ 2 * ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
        ((u 6 ^ 9 / (u 1 ^ 2 * u 3 ^ 3 * u 4 ^ 2 * u 12 ^ 3) : Rˣ) : R)) +
    X ^ 2 * triple (2 * ((u 2 ^ 6 / (u 1 * u 4 ^ 2) : Rˣ) : R) *
        double ((u 2 ^ 3 * u 3 ^ 3 / u 1 ^ 7 : Rˣ) : R) +
      (-2) ^ 2 * ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
        ((u 2 ^ 2 * u 6 ^ 3 / (u 1 ^ 3 * u 4 ^ 3) : Rˣ) : R)) := by
  have hD : double ((u 2 / u 1 ^ 2 : Rˣ) : R) =
      triple (double ((u 2 ^ 4 * u 3 ^ 6 / (u 1 ^ 8 * u 6 ^ 3) : Rˣ) : R)) +
      (2 * X ^ 2) * triple (double ((u 2 ^ 3 * u 3 ^ 3 / u 1 ^ 7 : Rˣ) : R)) +
      (4 * X ^ 4) * triple (double ((u 2 ^ 2 * u 6 ^ 3 / u 1 ^ 6 : Rˣ) : R)) := by
    rw [inv_phi_split]
    simp only [map_add, map_mul, map_pow, map_ofNat, double_X, double_triple, ← pow_mul]
  rw [slice_one_eq, hD, quotient_split]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, triple_X]
  ring

private theorem slice_two_slice_one : slice 2 (slice 1 pedMod3) = 0 := by
  rw [slice_one_split, slice_dissection 2 (by decide), ite_eq_right (show ¬ (2 : ℕ) = 0 by decide),
    ite_eq_right (show ¬ (2 : ℕ) = 1 by decide)]
  rw [double_E1]
  have hV : ((u 2 ^ 6 / (u 1 * u 4 ^ 2) : Rˣ) : R) * ((u 4 ^ 3 * u 6 ^ 3 / u 2 ^ 7 : Rˣ) : R) =
      ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
        ((u 2 ^ 2 * u 6 ^ 3 / (u 1 ^ 3 * u 4 ^ 3) : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    unit_eq
  linear_combination 2 * hV + ((u 1 ^ 2 * u 4 ^ 4 / u 2 ^ 3 : Rˣ) : R) *
    ((u 2 ^ 2 * u 6 ^ 3 / (u 1 ^ 3 * u 4 ^ 3) : Rˣ) : R) * six_eq_zero

private theorem three_dvd_ped (n : ℕ) : 3 ∣ distinctEvenPartsCount (9 * n + 7) := by
  have h := congrArg (coeff n) slice_two_slice_one
  rw [map_zero, coeff_slice, coeff_slice,
    show 3 * (3 * n + 2) + 1 = 9 * n + 7 by ring, pedMod3, coeff_map, coeff_pedSeries] at h
  simp only [eq_intCast, Int.cast_natCast] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

/-! ### Modulo eight -/

/-- The series `A = ∑_{m ≥ 1} (-1)^m q^{2 m^2}`, so that `φ(-q^2) = 1 + 2 A`. -/
private noncomputable def thetaTail : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.Icc 1 n, if 2 * m ^ 2 = n then (-1 : ℤ) ^ m else 0

/-- The series `ψ(q) = ∑_{k ≥ 0} q^{k (k + 1) / 2}`. -/
private noncomputable def triSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1) / 2) then 1 else 0

private theorem sum_split (F : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, F j.natAbs = F 0 + 2 * ∑ m ∈ Finset.Icc 1 n, F m := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hs : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) k)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h1 : ((k : ℤ) + 1).natAbs = k + 1 := by
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by norm_cast, Int.natAbs_natCast]
    have h2 : (-((k : ℤ) + 1)).natAbs = k + 1 := by rw [Int.natAbs_neg, h1]
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, h1, h2,
      Finset.sum_Icc_succ_top (by omega)]
    ring

private theorem ped_add_two_tail (n : ℕ) :
    (distinctEvenPartsCount n : ℤ) + 2 * ∑ m ∈ Finset.Icc 1 n,
      (if 2 * m ^ 2 ≤ n then (-1 : ℤ) ^ m * distinctEvenPartsCount (n - 2 * m ^ 2) else 0) =
    if n ∈ (Finset.range (n + 1)).image (fun k => k * (k + 1) / 2) then 1 else 0 := by
  rw [← distinctEvenParts_square_recurrence n, Finset.sum_filter]
  let F : ℕ → ℤ := fun m =>
    if 2 * m ^ 2 ≤ n then (-1 : ℤ) ^ m * distinctEvenPartsCount (n - 2 * m ^ 2) else 0
  have hF : ∀ j ∈ Finset.Icc (-(n : ℤ)) n, (if 2 * j ^ 2 ≤ (n : ℤ) then
      (-1 : ℤ) ^ j.natAbs * (distinctEvenPartsCount (n - (2 * j ^ 2).toNat) : ℤ) else 0) =
      F j.natAbs := by
    intro j _
    have hj : 2 * j ^ 2 = ((2 * j.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, Nat.cast_ofNat]
    simp only [F, hj, Int.toNat_natCast, Nat.cast_le]
  rw [Finset.sum_congr rfl hF, sum_split F n]
  simp [F]

private theorem coeff_tail_mul (n : ℕ) :
    coeff n (thetaTail * pedSeries) = ∑ m ∈ Finset.Icc 1 n,
      (if 2 * m ^ 2 ≤ n then (-1 : ℤ) ^ m * distinctEvenPartsCount (n - 2 * m ^ 2) else 0) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [thetaTail, coeff_mk, coeff_pedSeries, Finset.sum_mul, ite_mul, zero_mul]
  have hext : ∀ k ∈ Finset.range (n + 1), (∑ m ∈ Finset.Icc 1 k,
      if 2 * m ^ 2 = k then (-1 : ℤ) ^ m * distinctEvenPartsCount (n - k) else 0) =
      ∑ m ∈ Finset.Icc 1 n,
        if 2 * m ^ 2 = k then (-1 : ℤ) ^ m * distinctEvenPartsCount (n - k) else 0 := by
    intro k hk
    apply Finset.sum_subset
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_range] at hm hk ⊢
      omega
    · intro m hm hm'
      simp only [Finset.mem_Icc] at hm hm'
      have hlt : k < m := by omega
      have hne : 2 * m ^ 2 ≠ k := by nlinarith
      simp [hne]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private theorem tri_eq : pedSeries + C (2 : ℤ) * (thetaTail * pedSeries) = triSeries := by
  ext n
  rw [map_add, coeff_C_mul, coeff_tail_mul, coeff_pedSeries, triSeries, coeff_mk]
  exact ped_add_two_tail n

private theorem ped_expansion : pedSeries = triSeries - C (2 : ℤ) * (triSeries * thetaTail) +
    C (4 : ℤ) * (triSeries * thetaTail ^ 2) - C (8 : ℤ) * (pedSeries * thetaTail ^ 3) := by
  have h4 : C (4 : ℤ) = C 2 * C 2 := by rw [← map_mul]; norm_num
  have h8 : C (8 : ℤ) = C 2 * C 2 * C 2 := by rw [← map_mul, ← map_mul]; norm_num
  rw [← tri_eq, h4, h8]
  ring

private theorem tri_ne (i : ℕ) (h : coeff i triSeries ≠ 0) : ∃ k, 8 * i + 1 = (2 * k + 1) ^ 2 := by
  have hm : i ∈ (Finset.range (i + 1)).image (fun k => k * (k + 1) / 2) := by
    by_contra hc
    exact h (by rw [triSeries, coeff_mk, ite_eq_right hc])
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
  refine ⟨k, ?_⟩
  have h2 : k * (k + 1) / 2 * 2 = k * (k + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
  rw [← hk]
  nlinarith [h2]

private theorem tail_ne (j : ℕ) (h : coeff j thetaTail ≠ 0) : ∃ m, j = 2 * m ^ 2 := by
  by_contra hc
  simp only [not_exists] at hc
  apply h
  simp only [thetaTail, coeff_mk]
  exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm (hc m)]

private theorem three_dvd_of_sq_add (s t : ℕ) (h : 3 ∣ s ^ 2 + 16 * t ^ 2) : 3 ∣ s ∧ 3 ∣ t := by
  have key : ∀ a b : ZMod 3, a ^ 2 + 16 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr h
  push_cast at hz
  obtain ⟨h1, h2⟩ := key _ _ hz
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h1, (ZMod.natCast_eq_zero_iff _ _).mp h2⟩

private theorem five_dvd_of_sq_add (s t : ℕ) (h : 5 ∣ s ^ 2 + 32 * t ^ 2) : 5 ∣ s ∧ 5 ∣ t := by
  have key : ∀ a b : ZMod 5, a ^ 2 + 32 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr h
  push_cast at hz
  obtain ⟨h1, h2⟩ := key _ _ hz
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h1, (ZMod.natCast_eq_zero_iff _ _).mp h2⟩

private theorem no_rep16 (N s t : ℕ) (h9 : (8 * N + 1) % 9 = 3)
    (h : 8 * N + 1 = s ^ 2 + 16 * t ^ 2) : False := by
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd_of_sq_add s t (by rw [← h]; omega)
  have h' : 8 * N + 1 = 9 * (a ^ 2 + 16 * b ^ 2) := by rw [h]; ring
  generalize a ^ 2 + 16 * b ^ 2 = c at h'
  omega

private theorem no_rep32 (N s t : ℕ) (h5 : (8 * N + 1) % 5 = 0) (h25 : (8 * N + 1) % 25 ≠ 0)
    (h : 8 * N + 1 = s ^ 2 + 32 * t ^ 2) : False := by
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := five_dvd_of_sq_add s t (by rw [← h]; omega)
  have h' : 8 * N + 1 = 25 * (a ^ 2 + 32 * b ^ 2) := by rw [h]; ring
  generalize a ^ 2 + 32 * b ^ 2 = c at h'
  omega

-- The term at `p = (i, j)` of the coefficient of `q^(i + j)` in `ψ(q) A(q^2)` over `ZMod 2`. As
-- `A(q)^2 = A(q^2)` there, these terms add up to the coefficient of `ψ(q) A(q)^2` modulo `2`.
private noncomputable def pairTerm (p : ℕ × ℕ) : ZMod 2 :=
  coeff p.1 (map (Int.castRingHom (ZMod 2)) triSeries) *
    coeff p.2 (expand 2 (by decide) (map (Int.castRingHom (ZMod 2)) thetaTail))

-- A nonzero term comes from `8 i + 1 = (2 k + 1)^2` and `j = 4 m^2` with `m > 0`.
private theorem pairTerm_ne (p : ℕ × ℕ) (h : pairTerm p ≠ 0) :
    ∃ k m : ℕ, 0 < m ∧ 8 * p.1 + 1 = (2 * k + 1) ^ 2 ∧ p.2 = 4 * m ^ 2 := by
  unfold pairTerm at h
  have hl := left_ne_zero_of_mul h
  have hr := right_ne_zero_of_mul h
  rw [coeff_map] at hl
  obtain ⟨k, hk⟩ := tri_ne _ (fun h0 => hl (by rw [h0, map_zero]))
  rw [coeff_expand] at hr
  split_ifs at hr with hdvd
  · rw [coeff_map] at hr
    obtain ⟨m, hm⟩ := tail_ne _ (fun h0 => hr (by rw [h0, map_zero]))
    refine ⟨k, m, ?_, hk, ?_⟩
    · by_contra! he
      have hz : p.2 / 2 = 0 := by rw [hm, show m = 0 by omega]; decide
      exact hr (by simp [hz, thetaTail])
    · omega
  · exact (hr rfl).elim

-- Conversely, each such pair of squares gives the term `1`.
private theorem pairTerm_one (p : ℕ × ℕ) (k m : ℕ) (hm : 0 < m)
    (hi : 8 * p.1 + 1 = (2 * k + 1) ^ 2) (hj : p.2 = 4 * m ^ 2) : pairTerm p = 1 := by
  have ht : k * (k + 1) = 2 * p.1 := by nlinarith
  have hk : p.1 ∈ (Finset.range (p.1 + 1)).image (fun a => a * (a + 1) / 2) := by
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by nlinarith), by rw [ht]; omega⟩
  have htail : coeff (2 * m ^ 2) thetaTail = (-1 : ℤ) ^ m := by
    rw [thetaTail, coeff_mk, Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr ⟨hm, by nlinarith⟩)]
    · simp
    · intro a _ hne
      exact ite_eq_right fun he => hne (by nlinarith)
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [pairTerm, coeff_map, triSeries, coeff_mk, ite_eq_left hk, map_one, one_mul, hj,
    coeff_expand, ite_eq_left (by omega), show 4 * m ^ 2 / 2 = 2 * m ^ 2 by omega, coeff_map,
    htail, map_pow, map_neg, map_one, hneg, one_pow]

-- When `8 N + 1 ≡ 3 (mod 9)`, the count at `N` is `4 z` for an integer `z` whose parity is the
-- sum of the terms over the pairs with `i + j = N`.
private theorem ped_four (N : ℕ) (h9 : (8 * N + 1) % 9 = 3) :
    ∃ z : ℤ, (distinctEvenPartsCount N : ℤ) = 4 * z ∧
      (z : ZMod 2) = ∑ p ∈ Finset.antidiagonal N, pairTerm p := by
  have hid := congrArg (coeff N) ped_expansion
  simp only [map_sub, map_add, coeff_C_mul, coeff_pedSeries] at hid
  have hΨ : coeff N triSeries = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := tri_ne N hne
    exact no_rep16 N (2 * k + 1) 0 h9 (by rw [hk]; ring)
  have hΨA : coeff N (triSeries * thetaTail) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨k, hk⟩ := tri_ne _ (left_ne_zero_of_mul hne)
    obtain ⟨m, hm⟩ := tail_ne _ (right_ne_zero_of_mul hne)
    have hsum := Finset.mem_antidiagonal.mp hp
    exact no_rep16 N (2 * k + 1) m h9 (by rw [← hsum, hm]; linarith)
  rw [hΨ, hΨA] at hid
  refine ⟨coeff N (triSeries * thetaTail ^ 2) - 2 * coeff N (pedSeries * thetaTail ^ 3),
    by linear_combination hid, ?_⟩
  have hsq : (map (Int.castRingHom (ZMod 2)) thetaTail) ^ 2 =
      expand 2 (by decide) (map (Int.castRingHom (ZMod 2)) thetaTail) := by
    simpa [ZMod.card] using
      (FiniteField.PowerSeries.expand_card (map (Int.castRingHom (ZMod 2)) thetaTail)).symm
  rw [Int.cast_sub, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, sub_zero,
    ← eq_intCast (Int.castRingHom (ZMod 2)), ← coeff_map, map_mul, map_pow, hsq, coeff_mul]
  rfl

private theorem eight_dvd (N : ℕ) (h9 : (8 * N + 1) % 9 = 3) (h5 : (8 * N + 1) % 5 = 0)
    (h25 : (8 * N + 1) % 25 ≠ 0) : 8 ∣ distinctEvenPartsCount N := by
  obtain ⟨z, hz, hpar⟩ := ped_four N h9
  have hc : (z : ZMod 2) = 0 := by
    rw [hpar]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨k, m, _, hi, hj⟩ := pairTerm_ne p hne
    rw [Finset.mem_antidiagonal] at hp
    exact no_rep32 N (2 * k + 1) m h5 h25 (by linarith)
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc
  omega

end PartitionsEvenPartsDistinctMod24Aux

open PartitionsEvenPartsDistinctMod24Aux

@[expose] public section

/--
**Congruences modulo 24 for partitions with distinct even parts.** Write $\mathrm{ped}(m)$ for the
number of partitions of $m$ in which the even parts are distinct (odd parts may repeat). For every
natural number $n$, each of $\mathrm{ped}(225n+43)$, $\mathrm{ped}(225n+88)$,
$\mathrm{ped}(225n+133)$ and $\mathrm{ped}(225n+223)$ is congruent to $0$ modulo $24$.

Source: Hemjyoti Nath, *New Congruences for Partitions Where the Even Parts Are Distinct*, INTEGERS
24 (2024), Article A79, Theorem 1.1.
-/
public theorem partitionsEvenPartsDistinct_mod24_progressions (n : ℕ) :
    Nat.ModEq 24 (distinctEvenPartsCount (225 * n + 43)) 0 ∧
      Nat.ModEq 24 (distinctEvenPartsCount (225 * n + 88)) 0 ∧
      Nat.ModEq 24 (distinctEvenPartsCount (225 * n + 133)) 0 ∧
      Nat.ModEq 24 (distinctEvenPartsCount (225 * n + 223)) 0
    := by
  have key (m N : ℕ) (hN : N = 9 * m + 7) (h5 : (8 * N + 1) % 5 = 0)
      (h25 : (8 * N + 1) % 25 ≠ 0) : Nat.ModEq 24 (distinctEvenPartsCount N) 0 := by
    have h3 : 3 ∣ distinctEvenPartsCount N := by
      rw [hN]
      exact three_dvd_ped m
    have h8 : 8 ∣ distinctEvenPartsCount N := eight_dvd N (by omega) h5 h25
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h8)
  exact ⟨key (25 * n + 4) _ (by ring) (by omega) (by omega),
    key (25 * n + 9) _ (by ring) (by omega) (by omega),
    key (25 * n + 14) _ (by ring) (by omega) (by omega),
    key (25 * n + 24) _ (by ring) (by omega) (by omega)⟩

end

end MetaMathlibExt
