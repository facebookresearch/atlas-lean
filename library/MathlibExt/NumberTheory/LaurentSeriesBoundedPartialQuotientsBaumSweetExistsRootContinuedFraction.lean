/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
public import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties
public import Mathlib.Algebra.Polynomial.FieldDivision
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsFrobenius
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentSubConvergentOrder
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentMobiusOrderIdentities
public import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsBaumSweetXCubicPartialQuotientDegreeLeTwo
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsAyadiCubicBoundedPartialQuotients

/-!
# Baum–Sweet roots and their continued fractions

This module proves `MetaMathlibExt.baumSweet_exists_root_continuedFraction`.
-/

@[expose] public section

namespace MetaMathlibExt

@[expose] public noncomputable section

section LaurentContinuedFraction

section Helpers

open HahnSeries

private lemma polynomial_support (P : Polynomial (ZMod 2)) (i : ℤ) (hi : 0 < i) :
    (polyToLaurentInv P).coeff i = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [polyToLaurentInv_add, coeff_add, hP, hQ]
  | monomial n c =>
    simp [polyToLaurentInv, Polynomial.aeval_monomial, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, laurentInvVar, single_pow, single_mul_single,
      show i ≠ -(n : ℤ) by omega]

private lemma part_add_small (P : Polynomial (ZMod 2)) (u : LaurentSeries (ZMod 2))
    (hu : ∀ i : ℤ, i ≤ 0 → u.coeff i = 0) :
    laurentPolyPart (polyToLaurentInv P + u) = polyToLaurentInv P := by
  ext i
  by_cases hi : i ≤ 0
  · simp [laurentPolyPart_coeff, coeff_add, hi, hu i hi]
  · simp [laurentPolyPart_coeff, hi, polynomial_support P i (by omega)]

private lemma small_pow (u : LaurentSeries (ZMod 2)) (hu : 0 < u.order)
    (m : ℕ) (hm : 0 < m) (i : ℤ) (hi : i ≤ 0) : (u ^ m).coeff i = 0 := by
  apply coeff_eq_zero_of_lt_order
  rw [order_pow, nsmul_eq_mul]
  have : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith

private lemma small_root (q : ℕ) (A : LaurentSeries (ZMod 2))
    (hA : A ≠ 0) (ho : A.order < 0) :
    ∃ u : LaurentSeries (ZMod 2), 0 < u.order ∧ u ≠ 0 ∧ u⁻¹ = A + u ^ q := by
  classical
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let _ : CharP (PowerSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let b : PowerSeries (ZMod 2) := PowerSeries.mk fun k => A⁻¹.coeff k
  have hb : (b : LaurentSeries (ZMod 2)) = A⁻¹ := by
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · apply Eq.symm
      apply coeff_eq_zero_of_lt_order
      rw [LaurentSeries.order_inv A hA]
      omega
    · simp only [b, PowerSeries.coeff_mk]
      congr 1
      simp [abs_of_nonneg (by omega : 0 ≤ i)]
  have hb0 : PowerSeries.constantCoeff b = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries]
    rw [hb]
    apply coeff_eq_zero_of_lt_order
    rw [LaurentSeries.order_inv A hA]
    omega
  let I : Ideal (PowerSeries (ZMod 2)) := Ideal.span {PowerSeries.X}
  have memI (s : PowerSeries (ZMod 2)) : s ∈ I ↔ PowerSeries.constantCoeff s = 0 := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  -- Rescaling the reciprocal gives a monic equation with a simple root modulo X.
  let F : Polynomial (PowerSeries (ZMod 2)) :=
    Polynomial.X ^ (q + 1) + (Polynomial.X ^ q + Polynomial.C (b ^ (q + 1)))
  have hF : F.Monic := by
    apply Polynomial.monic_X_pow_add
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    simp only [Polynomial.degree_X_pow]
    apply max_lt
    · exact_mod_cast Nat.lt_succ_self q
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ q)
  have hF1 : F.eval 1 ∈ I := by
    rw [memI]
    simp [F, map_add, map_pow, hb0, CharTwo.add_self_eq_zero]
  have hd : F.derivative.eval 1 = 1 := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one,
      add_zero, Nat.cast_add, Nat.cast_one]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  obtain ⟨z, hz, hzI⟩ := HenselianRing.is_henselian F hF 1 hF1
    (by rw [hd, map_one]; exact isUnit_one)
  have hz0 : PowerSeries.constantCoeff z = 1 := by
    rw [memI, map_sub, map_one, sub_eq_zero] at hzI
    exact hzI
  let Z : LaurentSeries (ZMod 2) := z
  have hZcoeff : Z.coeff 0 = 1 := by
    change (z : LaurentSeries (ZMod 2)).coeff (0 : ℕ) = 1
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hz0
  have hZ : Z ≠ 0 := ne_zero_of_coeff_ne_zero (by rw [hZcoeff]; exact one_ne_zero)
  have hZo : Z.order = 0 := by
    apply le_antisymm (order_le_of_coeff_ne_zero (by rw [hZcoeff]; exact one_ne_zero))
    by_contra! h
    have hh : Z.coeff Z.order = 0 := by
      simp [Z, PowerSeries.coeff_coe, h]
    exact (coeff_order_eq_zero.not.mpr hZ) hh
  have heq : Z ^ (q + 1) + Z ^ q + A⁻¹ ^ (q + 1) = 0 := by
    have hh := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) hz
    simpa [Polynomial.IsRoot, F, map_add, map_pow, ← hb, Z, add_assoc] using hh
  let v := A * Z
  have hv : v ≠ 0 := mul_ne_zero hA hZ
  have hvroot : v ^ (q + 1) + A * v ^ q + 1 = 0 := by
    have hh := congrArg (fun x : LaurentSeries (ZMod 2) => A ^ (q + 1) * x) heq
    simp only [mul_zero, mul_add] at hh
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero (q + 1) hA)] at hh
    convert hh using 1
    simp only [v, mul_pow, pow_succ]
    ring
  refine ⟨v⁻¹, ?_, inv_ne_zero hv, ?_⟩
  · rw [LaurentSeries.order_inv v hv, order_mul hA hZ, hZo]
    omega
  · rw [inv_inv]
    apply mul_right_cancel₀ (pow_ne_zero q hv)
    rw [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero q hv), ← pow_succ']
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hvroot

private lemma embedding_pow (P : Polynomial (ZMod 2)) (m : ℕ) :
    polyToLaurentInv (P ^ m) = polyToLaurentInv P ^ m := by
  exact map_pow (Polynomial.aeval (laurentInvVar (ZMod 2))) P m

end Helpers

/-- **Baum–Sweet: explicit continued fractions of roots.** Let $n \ge 0$ and let
$P, Q \in \mathbb{F}_2[x]$ with $P + Q^{2^n} \ne 0$ and $P + Q^{2^n} \ne 1$. Then some
$f \in \mathbb{F}_2((x^{-1}))$ satisfies $f^{2^n+1} + Q f^{2^n} + P f + QP + 1 = 0$ and has partial
quotients $b_0 = Q$ and $b_k = P^{2^{(k-1)n}} + Q^{2^{kn}}$ for all $k \ge 1$, that is,
$f = [Q; P + Q^{2^n}, P^{2^n} + Q^{2^{2n}}, P^{2^{2n}} + Q^{2^{3n}}, \dots]$.

The paper also claims that this root is unique, which fails: for $n = 0$, $P = x$ and $Q = 0$ the
equation $f(f + x) = 1$ has the two roots $[0; x, x, \dots]$ and $[x; x, x, \dots]$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 3 (quoting Baum and Sweet) (`integers-2026-A57-thm-3`). -/
public theorem baumSweet_exists_root_continuedFraction (n : ℕ)
    (P Q : Polynomial (ZMod 2)) (h0 : P + Q ^ (2 ^ n) ≠ 0) (h1 : P + Q ^ (2 ^ n) ≠ 1) :
    ∃ f : LaurentSeries (ZMod 2),
      f ^ (2 ^ n + 1) + polyToLaurentInv Q * f ^ (2 ^ n) + polyToLaurentInv P * f +
          polyToLaurentInv Q * polyToLaurentInv P + 1 = 0 ∧
        laurentPartialQuotient f 0 = polyToLaurentInv Q ∧
        ∀ k, 1 ≤ k → laurentPartialQuotient f k =
          polyToLaurentInv (P ^ (2 ^ ((k - 1) * n)) + Q ^ (2 ^ (k * n)))
    := by
  classical
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let T := P + Q ^ (2 ^ n)
  have hT : T ≠ 0 := h0
  have hdeg : 0 < T.natDegree := by
    by_contra! h
    have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have hc : T.coeff 0 = 0 ∨ T.coeff 0 = 1 :=
      (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _
    rcases hc with hc | hc
    · rw [hc, Polynomial.C_0] at he
      exact h0 he
    · rw [hc, Polynomial.C_1] at he
      exact h1 he
  have ho : (polyToLaurentInv T).order < 0 := by
    rw [order_polyToLaurentInv]
    exact neg_neg_of_pos (by exact_mod_cast hdeg)
  obtain ⟨u, hu, hun, he⟩ := small_root (2 ^ n)
    (polyToLaurentInv T) (polyToLaurentInv_ne_zero T hT) ho
  have hfirst : laurentPolyPart (polyToLaurentInv Q + u) = polyToLaurentInv Q :=
    part_add_small Q u (by intro i hi; simpa using small_pow u hu 1 (by omega) i hi)
  have hpowers (j : ℕ) :
      (u⁻¹) ^ (2 ^ (j * n)) = polyToLaurentInv (T ^ (2 ^ (j * n))) +
        u ^ (2 ^ ((j + 1) * n)) := by
    rw [he, add_pow_char_pow, ← embedding_pow, ← pow_mul]
    congr 2
    rw [Nat.mul_comm (2 ^ n), ← Nat.pow_add]
    congr 1
    simp [Nat.succ_mul, Nat.add_comm]
  have hparts (j : ℕ) :
      laurentPolyPart ((u⁻¹) ^ (2 ^ (j * n))) = polyToLaurentInv (T ^ (2 ^ (j * n))) := by
    rw [hpowers]
    exact part_add_small _ _ (small_pow u hu _ (by positivity))
  -- Each complete quotient is a Frobenius power of the first one.
  have hc (j : ℕ) : laurentCompleteQuotient (polyToLaurentInv Q + u) (j + 1) =
      (u⁻¹) ^ (2 ^ (j * n)) := by
    induction j with
    | zero => simp [laurentCompleteQuotient, hfirst]
    | succ j ih =>
      rw [laurentCompleteQuotient, ih, hparts, hpowers, add_sub_cancel_left, inv_pow]
  have hroot : u ^ (2 ^ n + 1) + polyToLaurentInv T * u + 1 = 0 := by
    have hh := congrArg (fun z : LaurentSeries (ZMod 2) => z * u) he
    rw [inv_mul_cancel₀ hun, add_mul, ← pow_succ] at hh
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) -hh
  refine ⟨polyToLaurentInv Q + u, ?_, hfirst, ?_⟩
  · rw [add_pow_char_pow, pow_succ, add_pow_char_pow]
    rw [polyToLaurentInv_add, embedding_pow] at hroot
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hroot
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change laurentPolyPart (laurentCompleteQuotient (polyToLaurentInv Q + u) (j + 1)) = _
    rw [hc, hparts]
    congr 1
    simp only [T, add_pow_char_pow, ← pow_mul, Nat.succ_sub_one]
    congr 2
    rw [← Nat.pow_add]
    congr 1
    simp [Nat.succ_mul, Nat.add_comm]

end LaurentContinuedFraction

end

end MetaMathlibExt
