/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PackedEuler
import Mathlib.Tactic

/-!
# Codes for the level eleven inputs

Use divisor sums for the Eisenstein series. In the first coordinate
calculation, keep two additional degrees before removing the initial
`X²`. The scalar inverse of 3000 is represented by 29 modulo 121.
-/

open PowerSeries ModularForm MetaMathlibExt
open scoped ArithmeticFunction.sigma

namespace MathlibExt.PartitionCongruences.Packed

open Eleven

/-- Primality for the level-eleven digit certificates. -/
public local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance levelBound : Fact ((11 : ℕ) ≤ 11) := ⟨le_rfl⟩

/-- The divisor sum for half of the Eisenstein difference modulo 121. -/
@[expose] public def halfCode (n : ℕ) :=
  write 11 n fun i ↦ if i = 0 then 5 else 12 * sigmaPrimeTo 11 i

/-- The divisor sum for the weight-four series at `11z` modulo 121. -/
@[expose] public noncomputable def fourthCode (n : ℕ) :=
  write 11 n fun i ↦ if i = 0 then 1 else if 11 ∣ i then 240 * σ 3 (i / 11) else 0

/-- The regular eta product at eleven modulo 121 for prefix lengths `n ≤ 650`. -/
@[expose] public def productCode (n : ℕ) :=
  let a := eulerCode 11 n
  times 11 n (times 11 n a a) (power 11 n (dilate 11 n 11 a) 2)

private theorem half (n : ℕ) : Jet 11 n (halfCode n) H := by
  refine Jet.of_write fun i _ ↦ ?_
  by_cases h : i = 0
  · rw [h, coeff_zero_eq_constantCoeff_apply, input_leads.2.1, ite_eq_left rfl]
    simpa using Residue.cast (p := 11) 5
  · rw [H, coeff_C_mul, coeff_mk, eisensteinTwoCoeff_of_ne_zero _ h, ite_eq_right h]
    convert Residue.cast (p := 11) (12 * sigmaPrimeTo 11 i) using 1
    push_cast
    ring

private theorem fourth (n : ℕ) :
    Jet 11 n (fourthCode n) (PowerSeries.expand 11 (by decide) E) := by
  refine Jet.of_write fun i _ ↦ ?_
  by_cases h : i = 0
  · rw [h, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, input_leads.2.2,
      ite_eq_left rfl]
    simpa using Residue.cast (p := 11) 1
  · rw [coeff_expand, ite_eq_right h]
    split_ifs with hd
    · have ht : i / 11 ≠ 0 := by omega
      rw [Eleven.E, coeff_mk, ite_eq_right ht]
      simpa using Residue.cast (p := 11) (240 * σ 3 (i / 11))
    · simpa using Residue.cast (p := 11) 0

variable {n m u : ℕ} {a : ℂ⟦X⟧}

private theorem product (hn : n ≤ 650) : Jet 11 n (productCode n) G := by
  have hd := euler_jet (p := 11) n
  rw [G, pow_two]
  exact (hd.mul hd hn).mul ((hd.expand (d := 11) (by decide)).pow 2 hn) hn

/-- Compute the prefix of `H * G⁻¹` modulo 121 for lengths `n ≤ 650`. -/
@[expose] public def ratioCode (n : ℕ) :=
  times 11 n (halfCode n) (invert 11 n (productCode n) 10)

/-- Through length 650 the regular ratio is represented modulo 121. -/
public theorem ratio_jet (hn : n ≤ 650) : Jet 11 n (ratioCode n) (H * G⁻¹) :=
  (half n).mul ((product hn).inv hn input_leads.1) hn

private theorem scale_inv {r t : ℕ} (hr : r * m = 1 + 121 * t)
    (hm : (m : ℂ)⁻¹ ∈ integral 11) (ha : Jet 11 n u a) :
    Jet 11 n (scale 11 n r u) (C (m : ℂ)⁻¹ * a) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by intro he; rw [he] at hr; omega)
  have he : Residue 11 r (m : ℂ)⁻¹ := by
    refine ⟨-(t : ℂ) * (m : ℂ)⁻¹, mul_mem (neg_mem (natCast_mem _ _)) hm, ?_⟩
    have hh := congrArg (Nat.cast : ℕ → ℂ) hr
    push_cast at hh
    field_simp
    linear_combination -hh
  refine Jet.of_write fun i hi ↦ ?_
  rw [coeff_C_mul]
  exact he.mul (ha i hi).2

/-- Compute `qR/5` modulo 121 in the normalization of `Eleven.R`
for prefix lengths `n ≤ 650`. -/
@[expose] public def normCode (n : ℕ) := scale 11 n 97 (ratioCode n)

/-- Through length 650 the normalized ratio is represented modulo 121. -/
public theorem norm_jet (hn : n ≤ 650) :
    Jet 11 n (normCode n) (C (5 : ℂ)⁻¹ * (H * G⁻¹)) := by
  simpa only [Nat.cast_ofNat, normCode] using scale_inv (r := 97) (m := 5) (t := 4)
    (by decide) (inverse_mem (by decide) (by decide)) (ratio_jet hn)

/-- For prefix lengths `n ≤ 648`, compute the first coordinate modulo
121 from its scaled equation, keeping two extra terms for `X²`. -/
@[expose] public noncomputable def firstCode (n : ℕ) :=
  let k := n + 2
  let u := ratioCode k
  let v := times 11 k (fourthCode k) (power 11 k (invert 11 k (productCode k) 10) 2)
  let c := minus 11 k (times 11 k u u) (scale 11 k 24 (shift 11 k 1 u))
  let a := minus 11 k (minus 11 k c (scale 11 k 456 (shift 11 k 2 1))) (scale 11 k 25 v)
  scale 11 k 29 a / radix ^ 2

/-- For any first series satisfying the scaled coordinate equation,
the code represents it modulo 121 through prefix length 648. -/
public theorem first_jet (hn : n ≤ 648)
    (hx : 3000 * (X ^ 2 * a) = (H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2 -
      25 * (PowerSeries.expand 11 (by decide) E * G⁻¹ ^ 2)) :
    Jet 11 n (firstCode n) a := by
  have hk : n + 2 ≤ 650 := by omega
  have hu := ratio_jet hk
  have hv := (fourth _).mul (((product hk).inv hk input_leads.1).pow 2 hk) hk
  have h₁ := (hu.mul hu hk).sub ((hu.up 1).smul 24)
  have h₂ := (h₁.sub (((Jet.one (p := 11) (n := n + 2)).up 2).smul 456)).sub (hv.smul 25)
  have h := scale_inv (r := 29) (m := 3000) (t := 719) (by decide)
    (inverse_mem (by decide) (by decide)) h₂
  rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, mul_one, pow_one,
    ← pow_two, ← mul_assoc 24, ← hx, ← mul_assoc,
    ← map_ofNat (PowerSeries.C (R := ℂ)) 3000, ← map_mul,
    inv_mul_cancel₀ (by norm_num), map_one, one_mul] at h
  exact h.drop (by omega)

end MathlibExt.PartitionCongruences.Packed
