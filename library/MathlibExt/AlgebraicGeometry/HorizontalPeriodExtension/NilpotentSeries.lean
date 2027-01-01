/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

/-!
# Evaluation of power series at a nilpotent element

The target algebra can be noncommutative. Polynomial evaluation after
truncation is multiplicative since all discarded terms vanish. Applying this
to the formal exponential of the formal logarithm gives a finite identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

section Evaluation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {b : ℕ}

/-- A nilpotent element of an algebra over a commutative ring can be the image
of the indeterminate under an algebra map from the formal power series ring. -/
theorem nilpotent_evaluation {x : A} (hx : IsNilpotent x) :
    ∃ φ : PowerSeries R →ₐ[R] A, φ PowerSeries.X = x := by
  obtain ⟨n, hn⟩ := hx
  let t := PowerSeries.trunc (R := R) n
  let ev := Polynomial.aeval (R := R) x
  have he (p : Polynomial R) : ev (t (p : PowerSeries R)) = ev p := by
    have hd : Polynomial.X ^ n ∣ t (p : PowerSeries R) - p := by
      apply Polynomial.X_pow_dvd_iff.mpr
      intro i hi
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe,
        sub_self]
    obtain ⟨q, hq⟩ := hd
    apply sub_eq_zero.mp
    rw [← map_sub, hq, map_mul, map_pow, Polynomial.aeval_X, hn, zero_mul]
  let φ : PowerSeries R →ₐ[R] A :=
    { toFun := fun f => ev (t f)
      map_one' := by rw [← Polynomial.coe_one, he, map_one]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun u v => by rw [map_add, map_add]
      map_mul' := fun u v => by
        rw [← map_mul, ← he (t u * t v), Polynomial.coe_mul]
        exact congrArg ev (PowerSeries.trunc_trunc_mul_trunc u v).symm
      commutes' := fun a => by
        change ev (t (PowerSeries.C a)) = _
        rw [← Polynomial.coe_C, he, Polynomial.aeval_C] }
  refine ⟨φ, ?_⟩
  change ev (t PowerSeries.X) = x
  rw [← Polynomial.coe_X, he, Polynomial.aeval_X]

/-- Any power series algebra map sending `X` to an element with vanishing
`b`th power is given by the sum over indices below `b`. -/
theorem evaluation_sum (φ : PowerSeries R →ₐ[R] A) (h : φ PowerSeries.X ^ b = 0)
    (f : PowerSeries R) :
    φ f = ∑ i ∈ Finset.range b, PowerSeries.coeff i f • (φ PowerSeries.X) ^ i := by
  let g := ∑ i ∈ Finset.range b, PowerSeries.coeff i f • (PowerSeries.X : PowerSeries R) ^ i
  have hd : (PowerSeries.X : PowerSeries R) ^ b ∣ f - g := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    simp [g, PowerSeries.coeff_X_pow, hi]
  obtain ⟨q, hq⟩ := hd
  have he : φ f = φ g := by
    apply sub_eq_zero.mp
    rw [← map_sub, hq, map_mul, map_pow, h, zero_mul]
  rw [he]
  simp only [g, map_sum, map_smul, map_pow]

end Evaluation

/-- For a complex algebra element `x` with `x ^ b = 0`, the logarithm of `1+x`
truncated before degree `b` also has vanishing `b`th power. Its exponential
through the same degree range is `1+x`, by `PowerSeries.subst_exp_log`. -/
theorem nilpotent_exp_log {A : Type*} [Ring A] [Algebra ℂ A] {b : ℕ} {x : A} (hx : x ^ b = 0) :
    let N := ∑ i ∈ Finset.range b, if i = 0 then (0 : A) else
      ((-1 : ℂ) ^ (i + 1) / i) • x ^ i
    N ^ b = 0 ∧ (∑ i ∈ Finset.range b, ((1 : ℂ) ^ i / i.factorial) • N ^ i) = 1 + x := by
  obtain ⟨φ, he⟩ := nilpotent_evaluation (R := ℂ) (show IsNilpotent x from ⟨b, hx⟩)
  have hn : φ PowerSeries.X ^ b = 0 := by rw [he, hx]
  intro N
  have hlog : N = φ (PowerSeries.log ℂ) := by
    rw [evaluation_sum φ hn, he]
    unfold N
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_log]
    split <;> simp only [zero_smul, map_div₀, map_natCast, map_pow, map_neg, map_one]
  have hd : (PowerSeries.X : PowerSeries ℂ) ^ b ∣ PowerSeries.log ℂ ^ b :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr PowerSeries.constantCoeff_log) _
  have hn' : N ^ b = 0 := by
    obtain ⟨q, hq⟩ := hd
    rw [hlog, ← map_pow, hq, map_mul, map_pow, hn, zero_mul]
  refine ⟨hn', ?_⟩
  let ψ : PowerSeries ℂ →ₐ[ℂ] A := φ.comp (PowerSeries.substAlgHom PowerSeries.HasSubst.log)
  have hx' : ψ PowerSeries.X = N := by
    rw [hlog, show ψ PowerSeries.X = _ from AlgHom.comp_apply _ _ _, PowerSeries.substAlgHom_X]
  have hexp : ψ (PowerSeries.exp ℂ) = 1 + x := by
    unfold ψ
    rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.subst_exp_log, map_add,
      map_one, he]
  rw [← hexp, evaluation_sum ψ (b := b) (by rw [hx', hn']), hx']
  simp [PowerSeries.coeff_exp]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
