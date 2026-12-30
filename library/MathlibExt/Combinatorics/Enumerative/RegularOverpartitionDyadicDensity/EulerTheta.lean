/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Basic

/-!
# Signed theta products for regular overpartitions

For positive `L`, splitting the unrestricted overpartition series `P` by divisibility
of part sizes gives `P(X) = R(X) · P(X^L)`, where `R` counts `L`-regular overpartitions.
The signed theta series `S` is the inverse of `P`, so `R(X) · S(X) = S(X^L)`.
Raising `S` to a power of two gives a coefficient congruence.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

local notation "Z" => PowerSeries ℤ
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))
local notation "S" => rescale (-1 : ℤ) squareThetaSeries
local notation "P" => genFun (fun _ _ => (2 : ℤ))

private theorem split_overpartitions (L : ℕ) (hL : L ≠ 0) :
    genFun (fun i _ => if L ∣ i then (0 : ℤ) else 2) * expand L hL P = P := by
  let factor (i : ℕ) : Z := 1 + ∑' j : ℕ, (2 : ℤ) • (X : Z) ^ (i * (j + 1))
  let f (i : ℕ) := if L ∣ i + 1 then factor (i + 1) else 1
  let e (j : ℕ) := L * (j + 1) - 1
  have he (j : ℕ) : e j + 1 = L * (j + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hL) (by omega))
  have hi : Function.Injective e := by
    intro i j hij
    have eq : L * (i + 1) = L * (j + 1) := by rw [← he, ← he, hij]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hL) eq)
  have outside (i : ℕ) (hne : i ∉ Set.range e) : f i = 1 := by
    refine ite_eq_right ?_
    rintro ⟨j, hj⟩
    apply hne
    cases j with
    | zero => simp at hj
    | succ j => exact ⟨j, Nat.succ.inj ((he j).trans hj.symm)⟩
  have cont : Continuous (expand L hL : Z → Z) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    by_cases hd : L ∣ n
    · simpa [coeff_expand, hd] using (WithPiTopology.continuous_coeff ℤ (n / L)).tendsto a
    · simp [coeff_expand, hd]
  have full : HasProd (fun i => factor (i + 1)) P := hasProd_genFun _
  have hm : HasProd f (expand L hL P) := by
    rw [← hi.hasProd_iff outside]
    convert full.map (expand L hL) cont using 1
    funext i
    have ht := ((summable_genFun_term (fun _ _ => (2 : ℤ)) i).hasSum.map (expand L hL) cont)
    simp only [Function.comp_apply, f, he, dvd_mul_right, ite_true, factor, map_add, map_one]
    apply congrArg (1 + ·)
    simpa only [Function.comp_def, smul_eq_C_mul, zsmul_eq_mul, Int.cast_ofNat, map_ofNat,
      map_mul, map_pow, expand_X, pow_mul] using ht.tsum_eq
  have h := (hasProd_genFun (fun i _ => if L ∣ i then (0 : ℤ) else 2)).mul hm
  apply h.unique
  convert full using 1
  funext i
  by_cases hd : L ∣ i + 1 <;> simp [f, hd, factor, smul_eq_C_mul]

/-- For positive `L`, the generating series counting `L`-regular overpartitions times
the signed square theta series is the signed square theta series evaluated at `X^L`.
This uses `coeff_genFun_regularOverpartition` and
`overpartitionOdd_square_recurrence.theta_mul_rescale_genFun`. -/
public theorem regular_mul_signed_theta (L : ℕ) (hL : L ≠ 0) :
    mk (fun n => (regularOverpartitionCount L n : ℤ)) * S = expand L hL S := by
  have inv : S * P = 1 := by
    have h := congrArg (rescale (-1 : ℤ))
      overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    simpa only [map_mul, rescale_rescale, neg_mul_neg, one_mul, rescale_one, RingHom.id_apply,
      map_one] using h
  have count : mk (fun n => (regularOverpartitionCount L n : ℤ)) =
      genFun (fun i _ => if L ∣ i then (0 : ℤ) else 2) := by
    ext n
    rw [coeff_mk, coeff_genFun_regularOverpartition]
  rw [count]
  calc
    _ = (genFun (fun i _ => if L ∣ i then (0 : ℤ) else 2) * expand L hL P) *
        S * expand L hL S := by
      rw [mul_right_comm _ S, mul_assoc _ (expand L hL P), ← map_mul, mul_comm P S, inv,
        map_one, mul_one]
    _ = _ := by rw [split_overpartitions, mul_comm P S, inv, one_mul]

private theorem signed_theta_even : (2 : Z) ∣ S - 1 := by
  have h (n : ℕ) : (2 : ℤ) ∣ coeff n (S - 1) := by
    rw [map_sub, coeff_rescale, coeff_squareThetaSeries, coeff_one]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hn, ite_false, sub_zero]
    split <;> simp
  choose a ha using h
  refine ⟨mk a, ?_⟩
  ext n
  rw [show (2 : Z) = C 2 by simp, coeff_C_mul, coeff_mk, ha]

/-- The product of the signed square theta series at `X^L` with `2^s - 1` copies of
the same series at `X`, for a positive natural `L`. -/
@[expose] public noncomputable def signedProduct (L : ℕ) (hL : L ≠ 0) (s : ℕ) : Z :=
  expand L hL S * S ^ (2 ^ s - 1)

/-- For every positive `L` and every natural `s`, the signed product has constant
coefficient one and reduces to one modulo two. -/
public theorem signedProduct_unit (L : ℕ) (hL : L ≠ 0) (s : ℕ) :
    coeff 0 (signedProduct L hL s) = 1 ∧ red (signedProduct L hL s) = 1 := by
  have h0 : constantCoeff S = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_squareThetaSeries_small.1]
    simp
  have hs : red S = 1 := by
    obtain ⟨a, ha⟩ := signed_theta_even
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2))
        (show (2 : ZMod 2) = 0 by decide)
    apply sub_eq_zero.mp
    rw [← map_one red, ← map_sub, ha, map_mul, map_ofNat, h2, zero_mul]
  simp [signedProduct, h0, map_expand, hs]

/-- For positive `L` and natural `s,n` the coefficient of the signed product differs
from the number of `L`-regular overpartitions of `n` by a multiple of `2^(s+1)`,
using `dvd_sub_pow_of_dvd_sub`. -/
public theorem signedProduct_congr (L : ℕ) (hL : L ≠ 0) (s n : ℕ) :
    (2 : ℤ) ^ (s + 1) ∣ coeff n (signedProduct L hL s) - (regularOverpartitionCount L n : ℤ) := by
  let a := mk (fun n => (regularOverpartitionCount L n : ℤ))
  have h : (2 : Z) ^ (s + 1) ∣ S ^ (2 ^ s) - 1 := by
    simpa using dvd_sub_pow_of_dvd_sub (p := 2) (a := S) (b := 1) (by
      simpa using signed_theta_even) s
  have hd : (2 : Z) ^ (s + 1) ∣ signedProduct L hL s - a := by
    have he : a * S = expand L hL S := regular_mul_signed_theta L hL
    rw [signedProduct, ← he, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)),
      ← mul_sub_one]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨b, hb⟩ := hd
  have he := congrArg (coeff n) hb
  rw [map_sub, show (2 : Z) = C 2 by simp, ← map_pow, coeff_C_mul] at he
  exact ⟨coeff n b, by simpa only [a, coeff_mk] using he⟩

end MetaMathlibExt.RegularOverpartitionDyadicDensity
