/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.ElevenSeries
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
import Mathlib.Tactic

/-!
# The level eleven coordinate functions

Two ratios with powers of the eta product in the denominator provide
the inputs for coordinates with pole orders two and three at zero.
Here `R` includes a factor of five, so its series after multiplication
by `q` starts with five.
-/

open UpperHalfPlane ModularForm PowerSeries CongruenceSubgroup
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein
open scoped Manifold MatrixGroups

noncomputable section

namespace MathlibExt.PartitionCongruences

variable {p : ℕ} {f g : ℍ → ℂ}

/-- Differences preserve the level condition. -/
public theorem Level.sub (hf : Level p f) (hg : Level p g) : Level p (f - g) :=
  ⟨hf.holo.sub hg.holo, fun γ h z ↦ by simp only [Pi.sub_apply, hf.invariant γ h,
    hg.invariant γ h]⟩

/-- Scalar multiples preserve the level condition. -/
public theorem Level.smul (c : ℂ) (hf : Level p f) : Level p (c • f) :=
  ⟨hf.holo.const_smul c, fun γ h z ↦ by simp only [Pi.smul_apply, hf.invariant γ h]⟩

/-- Powers preserve the level condition. -/
public theorem Level.pow (hf : Level p f) (n : ℕ) : Level p (f ^ n) :=
  ⟨hf.holo.pow n, fun γ h z ↦ by simp only [Pi.pow_apply, hf.invariant γ h]⟩

namespace Eleven

/-- Half of the Eisenstein difference divided by the eta product. -/
@[expose] public def R : ℍ → ℂ :=
  (2 : ℂ)⁻¹ • (⇑(eisensteinTwoGamma0 11) / Eta.product)

/-- The rescaled weight-four Eisenstein series divided by the squared eta product. -/
@[expose] public def V : ℍ → ℂ :=
  (fun z ↦ E₄ (heckeDiagMatrix 11 • z)) / Eta.product ^ 2

/-- The first coordinate, `(R² - 24 R - 456 - 25 E₄(11z)/g²)/3000`. -/
@[expose] public def first : ℍ → ℂ :=
  (3000 : ℂ)⁻¹ • (R ^ 2 - (24 : ℂ) • R - (fun _ ↦ 456) - (25 : ℂ) • V)

/-- The second coordinate, `((R - 47) x - 5)/55`, for first coordinate `x`. -/
@[expose] public def second : ℍ → ℂ :=
  (55 : ℂ)⁻¹ • ((R - (fun _ ↦ 47)) * first - (fun _ ↦ 5))

private theorem rescaled (γ) (hγ : γ ∈ Gamma0 11) :
    (fun z : ℍ ↦ E₄ (heckeDiagMatrix 11 • z)) ∣[(4 : ℤ)] γ =
      (fun z : ℍ ↦ E₄ (heckeDiagMatrix 11 • z)) := by
  have he := CuspForm.rescaleSlash_slash (show 11 * 1 ∣ 11 by decide) 4 (f := ⇑E₄)
    (fun δ h ↦ by
      obtain ⟨g, _, rfl⟩ := h
      exact SlashInvariantFormClass.slash_action_eq E₄ _ ⟨g, rfl⟩)
    (Subgroup.mem_map_of_mem _ hγ)
  funext z
  change (⇑E₄ ∣[(4 : ℤ)] heckeDiagMatrix 11) ∣[(4 : ℤ)] γ = _ at he
  have ht := congrFun he z
  rw [SL_slash_apply, slash_heckeDiagMatrix_apply _ (by decide),
    slash_heckeDiagMatrix_apply _ (by decide), mul_assoc] at ht
  rw [SL_slash_apply]
  exact mul_left_cancel₀ (by norm_num : (11 : ℂ) ^ ((4 : ℤ) - 1) ≠ 0) (by simpa using ht)

private theorem weight_two {f : ℍ → ℂ} {γ : SL(2, ℤ)}
    (h : f ∣[(2 : ℤ)] γ = f) (z : ℍ) :
    f (γ • z) = f z * denom γ z ^ 2 := by
  have he := congrFun h z
  rw [SL_slash_apply, _root_.zpow_neg, _root_.zpow_ofNat] at he
  rw [← he, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ _))]

private theorem weight_four {f : ℍ → ℂ} {γ : SL(2, ℤ)}
    (h : f ∣[(4 : ℤ)] γ = f) (z : ℍ) :
    f (γ • z) = f z * denom γ z ^ 4 := by
  have he := congrFun h z
  rw [SL_slash_apply, _root_.zpow_neg, _root_.zpow_ofNat] at he
  rw [← he, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ _))]

/-- The Eisenstein ratio and both coordinates are holomorphic on the
upper half-plane and invariant under `Γ₀(11)`. -/
public theorem coordinate_levels : Level 11 R ∧ Level 11 first ∧ Level 11 second := by
  have hr : Level 11 R := by
    refine Level.smul _ ⟨(ModularFormClass.holo _).div Eta.product_md Eta.product_ne, ?_⟩
    intro γ hγ z
    have he : ⇑(eisensteinTwoGamma0 11) ∣[(2 : ℤ)] γ = ⇑(eisensteinTwoGamma0 11) :=
      SlashInvariantFormClass.slash_action_eq _ _ (Subgroup.mem_map_of_mem _ hγ)
    rw [Pi.div_apply, weight_two he, weight_two (Eta.product_slash γ hγ)]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (denom_ne_zero _ _))
  have hv : Level 11 V := by
    refine ⟨((ModularFormClass.holo E₄).comp (mdifferentiable_smul
      (det_heckeDiagMatrix_pos 11))).div (Eta.product_md.pow 2)
      (fun z ↦ pow_ne_zero _ (Eta.product_ne _)), ?_⟩
    intro γ hγ z
    simp only [V, Pi.div_apply, Pi.pow_apply, weight_two (Eta.product_slash γ hγ)]
    rw [weight_four (rescaled γ hγ), mul_pow, ← pow_mul]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (denom_ne_zero _ _))
  have hc (c : ℂ) : Level 11 (fun _ ↦ c) := ⟨mdifferentiable_const, fun _ _ _ ↦ rfl⟩
  have hx : Level 11 first :=
    ((((hr.pow 2).sub (hr.smul _)).sub (hc _)).sub (hv.smul _)).smul _
  exact ⟨hr, hx, (((hr.sub (hc _)).mul hx).sub (hc _)).smul _⟩

/-- The weight-two ratio is invariant under the Fricke substitution. -/
public theorem ratio_fricke (z : ℍ) : R (frickeArg 11 z) = R z := by
  simp only [R, Pi.smul_apply, Pi.div_apply, Eta.product_fricke, eisenstein_fricke]
  push_cast
  rw [mul_div_mul_left _ _ (show -11 * (z : ℂ) ^ 2 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 z.ne_zero))]

private theorem fourth_fricke (z : ℍ) :
    V (frickeArg 11 z) = E₄ z / (121 * Eta.product z ^ 2) := by
  have hs : ⇑E₄ ∣[(4 : ℤ)] ModularGroup.S = ⇑E₄ :=
    SlashInvariantFormClass.slash_action_eq E₄ _ ⟨_, rfl⟩
  simp only [V, Pi.div_apply, Pi.pow_apply, diagonal_fricke (show 11 ≠ 0 by decide),
    weight_four hs, ModularGroup.denom_S, Eta.product_fricke]
  have hz := z.ne_zero
  field_simp
  ring

/-- The series of the scaled ratio `q R`. -/
public theorem ratio_expansion : HasQSeries (H * G⁻¹) (seriesParam * R) := by
  rw [H]
  convert ((eisenstein_expansion 11).smul (2 : ℂ)⁻¹).mul inverse_product using 1
  funext z
  simp only [R, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.div_apply]
  ring

private theorem num (n : ℕ) : HasQSeries n (fun _ ↦ (n : ℂ)) := by
  simpa using HasQSeries.constant (n : ℂ)

private theorem quotient_aux (c : ℂ) (hc : c ≠ 0) {a : ℂ⟦X⟧} {f : ℍ → ℂ}
    (ha : HasQSeries a f) :
    ∃ b, C c * b = a ∧ HasQSeries b (fun z ↦ c⁻¹ * f z) := by
  refine ⟨C c⁻¹ * a, ?_, ha.smul c⁻¹⟩
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

/-- Convert `ModularCurve.qExpansion_E4_eq_map_eisenstein4` to a convergent
series in the divisor sum normalization. -/
private theorem fourth_as_series : HasQSeries E ⇑E₄ := by
  have he : E = qExpansion 1 E₄ := by
    rw [ModularCurve.qExpansion_E4_eq_map_eisenstein4]
    ext1 n
    rw [E, coeff_mk, coeff_map, ModularCurve.eisenstein4, coeff_mk]
    split_ifs <;> simp [ArithmeticFunction.sigma_apply]
  rw [he]
  exact ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL

private theorem shifted_expansion :
    ∃ a b : ℂ⟦X⟧,
      3000 * a = (H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2 -
        25 * (expand 11 (by decide) E * G⁻¹ ^ 2) ∧
      55 * b = (H * G⁻¹ - 47 * X) * a - 5 * X ^ 3 ∧
      HasQSeries a (seriesParam ^ 2 * first) ∧ HasQSeries b (seriesParam ^ 3 * second) := by
  have hu := ratio_expansion
  have hq := HasQSeries.variable_series
  have hv := (fourth_as_series.expand (d := 11) (by decide)).mul (inverse_product.pow 2)
  obtain ⟨a, ha, qa⟩ := quotient_aux 3000 (by norm_num) ((((hu.pow 2).sub
    (((num 24).mul hq).mul hu)).sub ((num 456).mul (hq.pow 2))).sub ((num 25).mul hv))
  have h₁ : HasQSeries a (seriesParam ^ 2 * first) := by
    convert qa using 1
    funext z
    simp only [first, V, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
      Pi.div_apply]
    push_cast
    ring
  obtain ⟨b, hb, qb⟩ := quotient_aux 55 (by norm_num) (((hu.sub ((num 47).mul hq)).mul h₁).sub
    ((num 5).mul (hq.pow 3)))
  refine ⟨a, b, by simpa [map_ofNat] using ha, by simpa [map_ofNat] using hb, h₁, ?_⟩
  convert qb using 1
  funext z
  simp only [second, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply]
  push_cast
  ring

/-- The two coordinate functions have Fourier series with the displayed
low coefficients. The first series satisfies a scaled linear equation. -/
public theorem coordinate_expansions :
    ∃ x y : ℂ⟦X⟧, HasQSeries x first ∧ HasQSeries y second ∧
      3000 * (X ^ 2 * x) = (H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2 -
        25 * (expand 11 (by decide) E * G⁻¹ ^ 2) ∧
      X ^ 6 ∣ x - (X + 5 * X ^ 2 + 19 * X ^ 3 + 63 * X ^ 4 + 185 * X ^ 5) ∧
      X ^ 6 ∣ y - (X ^ 2 + 9 * X ^ 3 + 49 * X ^ 4 + 214 * X ^ 5) := by
  obtain ⟨a, b, ha, hb, qa, qb⟩ := shifted_expansion
  have hg := PowerSeries.mul_inv_cancel G (by simp [input_leads.1])
  have hu : G * (H * G⁻¹) = H := by rw [mul_left_comm, hg, mul_one]
  have hv : G ^ 2 * (expand 11 (by decide) E * G⁻¹ ^ 2) = expand 11 (by decide) E := by
    rw [mul_left_comm, ← mul_pow, hg, one_pow, mul_one]
  obtain ⟨x, y, rfl, rfl, hx, hy⟩ := coordinate_jets hu hv ha hb
  exact ⟨x, y, HasQSeries.unshift 2 qa, HasQSeries.unshift 3 qb, ha, hx, hy⟩

/-- The coordinates at the Fricke argument after clearing the leading
poles and powers of eleven satisfy the two displayed equations in the scaled series. -/
public theorem fricke_expansions :
    ∃ a b : ℂ⟦X⟧,
      HasQSeries a (fun z ↦ 11 ^ 2 * seriesParam z ^ 2 * first (frickeArg 11 z)) ∧
      HasQSeries b (fun z ↦ 11 ^ 3 * seriesParam z ^ 3 * second (frickeArg 11 z)) ∧
      3000 * a = 121 * ((H * G⁻¹) ^ 2 - 24 * X * (H * G⁻¹) - 456 * X ^ 2) -
        25 * (E * G⁻¹ ^ 2) ∧
      5 * b = (H * G⁻¹ - 47 * X) * a - 605 * X ^ 3 := by
  have hu := ratio_expansion
  have hq := HasQSeries.variable_series
  have hw := fourth_as_series.mul (inverse_product.pow 2)
  obtain ⟨a, ha, qa⟩ := quotient_aux 3000 (by norm_num) (((num 121).mul (((hu.pow 2).sub
    (((num 24).mul hq).mul hu)).sub ((num 456).mul (hq.pow 2)))).sub ((num 25).mul hw))
  have h₁ : HasQSeries a (fun z ↦ 11 ^ 2 * seriesParam z ^ 2 * first (frickeArg 11 z)) := by
    convert qa using 1
    funext z
    simp only [first, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
      ratio_fricke, fourth_fricke, Pi.div_apply]
    push_cast
    ring
  obtain ⟨b, hb, qb⟩ := quotient_aux 5 (by norm_num) (((hu.sub ((num 47).mul hq)).mul h₁).sub
    ((num 605).mul (hq.pow 3)))
  refine ⟨a, b, h₁, ?_, by simpa [map_ofNat] using ha, by simpa [map_ofNat] using hb⟩
  convert qb using 1
  funext z
  simp only [second, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
    ratio_fricke]
  push_cast
  ring

end MathlibExt.PartitionCongruences.Eleven
