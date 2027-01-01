/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# A monic separable model of a monic polynomial over the integral polynomials

Over the fraction field of `ℝ[t]`, the radical of a monic polynomial is squarefree, hence separable
in characteristic zero; made monic, it divides the polynomial, so by Gauss's lemma it has
coefficients in `ℝ[t]`, and the polynomial divides a power of it. Clearing the denominators of a
Bezout identity between the radical and its derivative gives the required identity over `ℝ[t]`.
-/

open Polynomial

namespace MathlibExt.Hilbertian.Internal

local notation "ιK" => algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))

/- Clearing the denominators of a polynomial over the fraction field of `ℝ[t]`. -/
private theorem exists_clear_denominators (P : Polynomial (FractionRing (Polynomial ℝ))) :
    ∃ (d : Polynomial ℝ) (P₁ : Polynomial (Polynomial ℝ)), d ≠ 0 ∧
      P₁.map ιK = C (ιK d) * P := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial ℝ)) P
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors (Polynomial ℝ)) P,
    nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, Algebra.smul_def, Polynomial.algebraMap_apply]

/- Evaluation at a point of the plane as a sum over the original outer degree. -/
public lemma eval_bivariate_sum (A : Polynomial (Polynomial ℝ)) (s y : ℝ) :
    (A.map (Polynomial.evalRingHom s)).eval y =
      ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).eval s * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  simp [Polynomial.coeff_map]

/- The monic radical `S` divides the image of `G` over `ℝ[t]` and vanishes at every real
root of every specialization of `G`. Its Bézout identity with its derivative has a nonzero
right hand side in `ℝ[t]`. -/
public theorem exists_monic_separable_model (G : Polynomial (Polynomial ℤ)) (hmon : G.Monic) :
    ∃ (S : Polynomial (Polynomial ℝ)) (d : Polynomial ℝ) (U V : Polynomial (Polynomial ℝ)),
      S.Monic ∧ d ≠ 0 ∧ U * S + V * S.derivative = C d ∧
      S ∣ G.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) ∧
      ∀ t y : ℝ, ((G.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).map
        (Polynomial.evalRingHom t)).IsRoot y → (S.map (Polynomial.evalRingHom t)).IsRoot y := by
  classical
  have hι : Function.Injective ιK := IsFractionRing.injective _ _
  have : CharZero (FractionRing (Polynomial ℝ)) := charZero_of_injective_algebraMap hι
  have hιm : Function.Injective (Polynomial.map ιK) := Polynomial.map_injective _ hι
  obtain ⟨Gℝ, hGℝ⟩ : ∃ Gℝ, Gℝ = G.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) := ⟨_, rfl⟩
  rw [← hGℝ]
  have hGm : Gℝ.Monic := by rw [hGℝ]; exact hmon.map _
  have hGKm : (Gℝ.map ιK).Monic := hGm.map _
  obtain ⟨SK, hSK⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := Gℝ.map ιK)
  obtain ⟨n, UK, hUK⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hGKm.ne_zero
  obtain ⟨Rd, hRd⟩ : ∃ Rd, Rd = UniqueFactorizationMonoid.radical (Gℝ.map ιK) := ⟨_, rfl⟩
  rw [← hRd] at hSK hUK
  have hsq : Squarefree Rd := hRd ▸ UniqueFactorizationMonoid.squarefree_radical
  have hR0 : Rd ≠ 0 := hsq.ne_zero
  obtain ⟨AK, BK, hAB⟩ := (PerfectField.separable_iff_squarefree).mpr hsq
  have hlc : Rd.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
  -- the monic radical
  obtain ⟨R', hR'⟩ : ∃ R', R' = Rd * C Rd.leadingCoeff⁻¹ := ⟨_, rfl⟩
  have hR'm : R'.Monic := hR' ▸ Polynomial.monic_mul_leadingCoeff_inv hR0
  have hR'dvd : R' ∣ Gℝ.map ιK := ⟨C Rd.leadingCoeff * SK, by
    rw [hSK, hR', mul_assoc, ← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]⟩
  obtain ⟨S, hS⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing (Polynomial ℝ)) hGm
    hR'dvd
  rw [hR'm.leadingCoeff, C_1, mul_one] at hS
  have hSm : S.Monic := Polynomial.monic_of_injective hι (hS ▸ hR'm)
  -- `G` divides a power of `S`
  have hdvdK : Gℝ.map ιK ∣ (S ^ n).map ιK := by
    rw [Polynomial.map_pow, hS, hR', mul_pow, hUK, mul_assoc]
    exact dvd_mul_right _ _
  have hdvd : Gℝ ∣ S ^ n := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hGm]
    apply hιm
    rw [Polynomial.map_modByMonic _ hGm, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd hGKm]
    exact hdvdK
  -- Bezout identity
  obtain ⟨dA, A₁, hdA, hA⟩ := exists_clear_denominators (AK * C Rd.leadingCoeff)
  obtain ⟨dB, B₁, hdB, hB⟩ := exists_clear_denominators (BK * C Rd.leadingCoeff)
  have hdiv : S ∣ Gℝ := by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hSm]
    apply hιm
    rw [Polynomial.map_modByMonic _ hSm, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd (hSm.map _), hS]
    exact hR'dvd
  refine ⟨S, dA * dB, C dB * A₁, C dA * B₁, hSm, mul_ne_zero hdA hdB, ?_, hdiv, ?_⟩
  · apply hιm
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, map_mul,
      ← Polynomial.derivative_map, hS, hR', Polynomial.derivative_mul, Polynomial.derivative_C,
      mul_zero, add_zero]
    linear_combination (C (ιK dA) * C (ιK dB) * (C Rd.leadingCoeff * C Rd.leadingCoeff⁻¹)) * hAB +
      (C (ιK dA) * C (ιK dB)) * (by rw [← C_mul, mul_inv_cancel₀ hlc, C_1] :
        C Rd.leadingCoeff * C Rd.leadingCoeff⁻¹ = 1)
  · intro t y hy
    obtain ⟨W, hW⟩ := hdvd
    obtain ⟨φ, hφ⟩ : ∃ φ : Polynomial (Polynomial ℝ) →+* ℝ,
        φ = (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom t)) :=
      ⟨_, rfl⟩
    have hφP (P : Polynomial (Polynomial ℝ)) : (P.map (Polynomial.evalRingHom t)).eval y = φ P := by
      rw [hφ]; rfl
    rw [Polynomial.IsRoot.def, hφP] at hy ⊢
    have e := congrArg φ hW
    rw [map_pow, map_mul, hy, zero_mul] at e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at e
    · exact pow_eq_zero_iff hn.ne' |>.mp e

end MathlibExt.Hilbertian.Internal
