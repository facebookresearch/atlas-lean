/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildDegree

/-!
# Linear fractional changes preserving the three poles

For `3 ≠ 0`, compare the mixed coefficients of the difference of the cubes of `cX+d` and `aX+b`. If
this difference divides `1-X³`, `a*d ≠ b*c` and `c³ ≠ a³`, only a scaling or a scaling followed by
inversion is possible.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Wild

open Polynomial

variable {K L : Type} [Field K] [Field L]

/-- A polynomial of degree at most one, with the slope given first. -/
def lin (a b : K) : K[X] := C a * X + C b

/-- The pole polynomial. -/
def poles (K : Type) [Field K] : K[X] := 1 - X ^ 3

private theorem cubic_expansion (a b c d : K) :
    lin c d ^ 3 - lin a b ^ 3 = Cubic.toPoly
      ⟨c ^ 3 - a ^ 3, 3 * (c ^ 2 * d - a ^ 2 * b), 3 * (c * d ^ 2 - a * b ^ 2),
        d ^ 3 - b ^ 3⟩ := by
  simp only [lin, Cubic.toPoly, _root_.map_mul, _root_.map_pow, _root_.map_sub, map_ofNat]
  ring

/-- For `l ≠ 0`, `2 ≠ 0` and `a * d ≠ b * c`, put `P = lin d c` and `Q = lin b a`; if
`P ^ 3 - Q ^ 3` divides `C l * (P * Q * (Q ^ 3 + P ^ 3)) * poles K`, then `c ^ 3 ≠ a ^ 3`. -/
theorem leading_ne {a b c d l : K} (hl : l ≠ 0) (h₂ : (2 : K) ≠ 0) (hd : a * d ≠ b * c)
    (h : lin d c ^ 3 - lin b a ^ 3 ∣
      (C l * (lin d c * lin b a * (lin b a ^ 3 + lin d c ^ 3))) * poles K) : c ^ 3 ≠ a ^ 3 := by
  intro he
  have ha : a ≠ 0 := by
    intro h₀
    have hc : c = 0 := eq_zero_of_pow_eq_zero (he.trans (by rw [h₀, zero_pow (by decide : 3 ≠ 0)]))
    exact hd (by rw [h₀, hc, zero_mul, mul_zero])
  have hc : c ≠ 0 := fun h₀ => (pow_ne_zero 3 ha) (he.symm.trans (by simp [h₀]))
  have h₀ := map_dvd (evalRingHom (0 : K)) h
  have hh : a ^ 3 + a ^ 3 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h₂ (pow_ne_zero _ ha)
  simp [lin, poles, he, hl, hc, ha, hh] at h₀

private theorem mixed_coefficients {a b c d : K} (h₃ : (3 : K) ≠ 0)
    (ht : c ^ 3 ≠ a ^ 3) (hd : lin c d ^ 3 - lin a b ^ 3 ∣ poles K) :
    c ^ 2 * d = a ^ 2 * b ∧ c * d ^ 2 = a * b ^ 2 ∧ c ^ 3 - a ^ 3 = -(d ^ 3 - b ^ 3) := by
  let p := lin c d ^ 3 - lin a b ^ 3
  have h₀ : poles K ≠ 0 := by
    intro hz
    have h := congrArg (Polynomial.eval 0) hz
    simp [poles] at h
  have hdeg : 3 ≤ p.natDegree := by
    apply le_natDegree_of_ne_zero
    unfold p
    rw [cubic_expansion, Cubic.coeff_eq_a]
    exact sub_ne_zero.mpr ht
  have hle : (poles K).natDegree ≤ 3 := by
    apply (natDegree_sub_le ..).trans
    simp
  obtain ⟨q, hq⟩ := hd
  have hq' : poles K = p * q := hq
  have hne : p * q ≠ 0 := hq'.symm.trans_ne h₀
  rw [hq', natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hle
  let u := q.coeff 0
  have he : q = C u := eq_C_of_natDegree_eq_zero (by omega)
  have hu : u ≠ 0 := fun hz => right_ne_zero_of_mul hne (he.trans (by rw [hz, map_zero]))
  rw [he, cubic_expansion] at hq
  have heq : (⟨-1, 0, 0, 1⟩ : Cubic K) =
      ⟨(c ^ 3 - a ^ 3) * u, 3 * (c ^ 2 * d - a ^ 2 * b) * u,
        3 * (c * d ^ 2 - a * b ^ 2) * u, (d ^ 3 - b ^ 3) * u⟩ := by
    apply (Cubic.toPoly_injective _ _).mp
    calc
      _ = poles K := by simp [Cubic.toPoly, poles, sub_eq_add_neg, add_comm]
      _ = _ := by rw [hq]; simp only [Cubic.toPoly, _root_.map_mul]; ring
  have hb : 0 = 3 * (c ^ 2 * d - a ^ 2 * b) * u := congrArg Cubic.b heq
  have hc : 0 = 3 * (c * d ^ 2 - a * b ^ 2) * u := congrArg Cubic.c heq
  have h₁ : -1 = (c ^ 3 - a ^ 3) * u := congrArg Cubic.a heq
  have h₂ : 1 = (d ^ 3 - b ^ 3) * u := congrArg Cubic.d heq
  have cancel {x y : K} (h : 0 = 3 * (x-y) * u) : x = y := by
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hu)).resolve_left h₃)
  refine ⟨cancel hb, cancel hc, mul_right_cancel₀ hu ?_⟩
  rw [neg_mul, ← h₁, ← h₂]

private theorem sparse {a b c d : K} (hd : a * d ≠ b * c)
    (h₁ : c ^ 2 * d = a ^ 2 * b) (h₂ : c * d ^ 2 = a * b ^ 2)
    (h₃ : c ^ 3 - a ^ 3 = -(d ^ 3 - b ^ 3)) :
    (b = 0 ∧ c = 0 ∧ d ≠ 0 ∧ a ^ 3 = d ^ 3) ∨
    (a = 0 ∧ d = 0 ∧ c ≠ 0 ∧ b ^ 3 = c ^ 3) := by
  have he : a*d - b*c ≠ 0 := sub_ne_zero.mpr hd
  have e₁ : a * b * (a * d - b * c) = 0 := by linear_combination c * h₂ - d * h₁
  have e₂ : c * d * (a * d - b * c) = 0 := by linear_combination a * h₂ - b * h₁
  have hab := (mul_eq_zero.mp e₁).resolve_right he
  have hcd := (mul_eq_zero.mp e₂).resolve_right he
  rcases mul_eq_zero.mp hab with ha | hb
  · have hc : c ≠ 0 := fun hc => hd (by rw [ha, hc, zero_mul, mul_zero])
    have hd' := (mul_eq_zero.mp hcd).resolve_left hc
    refine .inr ⟨ha, hd', hc, ?_⟩
    simpa [ha, hd'] using h₃.symm
  · have hd' : d ≠ 0 := fun h => hd (by rw [hb, h, zero_mul, mul_zero])
    have hc := (mul_eq_zero.mp hcd).resolve_right hd'
    exact .inl ⟨hb, hc, hd', by simpa [hb, hc] using h₃⟩

/-- For `3 ≠ 0`, `a*d ≠ b*c` and `c³ ≠ a³`, if `lin c d ^ 3 - lin a b ^ 3 ∣ poles K`, the linear
fractional change is a scaling or a scaling followed by inversion. -/
theorem shape {a b c d : K} (h₃ : (3 : K) ≠ 0) (hd : a * d ≠ b * c)
    (ht : c ^ 3 ≠ a ^ 3) (hdiv : lin c d ^ 3 - lin a b ^ 3 ∣ poles K) :
    (b = 0 ∧ c = 0 ∧ d ≠ 0 ∧ a ^ 3 = d ^ 3) ∨
    (a = 0 ∧ d = 0 ∧ c ≠ 0 ∧ b ^ 3 = c ^ 3) := by
  obtain ⟨h₁, h₂, h₄⟩ := mixed_coefficients h₃ ht hdiv
  exact sparse hd h₁ h₂ h₄

private theorem scale (z r : L) (hr : r ^ 3 = 1) : S (r*z) = (r ^ 2) ^ 5 * S z := by
  have h₄ : r ^ 4 = r := by rw [show 4 = 3 + 1 from rfl, pow_succ, hr, one_mul]
  have h₁₀ : (r ^ 2) ^ 5 = r := by
    rw [← pow_mul, show 2 * 5 = 3 * 3 + 1 from rfl, pow_succ, pow_mul, hr, one_pow, one_mul]
  rw [S, S, mul_pow, h₄, h₁₀, mul_add]

/-- The permitted changes of variable leave `S` unchanged modulo fifth powers. -/
theorem weight_of_shape {a b c d : K} (i : K →+* L) {z : L} (hz : z ≠ 0)
    (h : (b = 0 ∧ c = 0 ∧ d ≠ 0 ∧ a ^ 3 = d ^ 3) ∨
      (a = 0 ∧ d = 0 ∧ c ≠ 0 ∧ b ^ 3 = c ^ 3)) :
    ∃ r : L, S ((i a * z + i b) / (i c * z + i d)) = r ^ 5 * S z := by
  rcases h with ⟨rfl, rfl, hd, he⟩ | ⟨rfl, rfl, hc, he⟩
  · have h₃ : i (a / d) ^ 3 = 1 := by
      rw [← map_pow, div_pow, he, div_self (pow_ne_zero _ hd), map_one]
    refine ⟨i (a / d) ^ 2, ?_⟩
    have hid : (i a * z + i 0) / (i 0 * z + i d) = i (a / d) * z := by
      rw [map_zero, zero_mul, zero_add, add_zero, map_div₀]
      simp only [div_eq_mul_inv]; ring
    rw [hid]
    exact scale z _ h₃
  · have h₃ : i (b / c) ^ 3 = 1 := by
      rw [← map_pow, div_pow, he, div_self (pow_ne_zero _ hc), map_one]
    refine ⟨i (b / c) ^ 2 / z, ?_⟩
    have hid : (i 0 * z + i b) / (i c * z + i 0) = i (b / c) * z⁻¹ := by
      rw [map_zero, zero_mul, zero_add, add_zero, map_div₀]
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [hid, scale _ _ h₃, div_pow]
    unfold S
    field_simp
    ring

end Wild

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
