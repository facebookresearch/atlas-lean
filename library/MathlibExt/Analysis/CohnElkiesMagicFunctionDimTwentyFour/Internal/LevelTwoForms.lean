/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Two forms of level two built from `E₂`

This file studies the combinations `formV τ = (E₂((τ + 1) / 2) - E₂(τ / 2)) / 3` and
`formW τ = (4 E₂(2 τ) - E₂((τ + 1) / 2)) / 3` of values of the Eisenstein series `E₂`. Classically
they are the fourth powers of the theta constants `θ₂` and `θ₄`, modular forms of weight two and
level two; this is neither proved nor used here. The file computes their values at `τ + 1` and
`-1 / τ` (`formV_add_one`, `formW_add_one`, `formV_neg_inv`, `formW_neg_inv`), expresses `E₄`, `E₆`
and `Δ` as polynomials in them (`E4_eq`, `E6_eq`, `discriminant_eq`), and expresses their normalised
derivatives as polynomials in them and `E₂` (`D_formV`, `D_formW`).
-/

open UpperHalfPlane hiding I
open Complex Filter ModularForm EisensteinSeries Derivative
open scoped Manifold MatrixGroups Topology Real

namespace MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal

@[expose] public section

-- The point `τ / 2`.
noncomputable def halve (τ : ℍ) : ℍ := ⟨τ / 2, by simpa using τ.im_pos⟩

-- The point `(τ + 1) / 2`.
noncomputable def halveShift (τ : ℍ) : ℍ := ⟨(τ + 1) / 2, by simpa using τ.im_pos⟩

-- The point `2 τ`.
def double (τ : ℍ) : ℍ := ⟨2 * τ, by simpa using τ.im_pos⟩

-- The combination `(E₂((τ + 1) / 2) - E₂(τ / 2)) / 3` of values of `E₂`.
noncomputable def formV (τ : ℍ) : ℂ := (E2 (halveShift τ) - E2 (halve τ)) / 3

-- The combination `(4 E₂(2 τ) - E₂((τ + 1) / 2)) / 3` of values of `E₂`.
noncomputable def formW (τ : ℍ) : ℂ := (4 * E2 (double τ) - E2 (halveShift τ)) / 3

end

public section

variable {σ τ : ℍ}

/-! ### Functional equations -/

private lemma eq_smul {γ : SL(2, ℤ)}
    (h : (σ : ℂ) = (γ 0 0 * τ + γ 0 1) / (γ 1 0 * τ + γ 1 1)) : σ = γ • τ :=
  UpperHalfPlane.ext (h.trans (by rw [coe_specialLinearGroup_apply]; simp))

-- The Eisenstein series `E₂` has the same value at `τ + 1` as at `τ`.
lemma E2_add_one (h : (σ : ℂ) = τ + 1) : E2 σ = E2 τ := by
  rw [show σ = ModularGroup.T • τ from eq_smul (by simp [ModularGroup.T, h]), E2_T_smul]

private lemma E2_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    E2 (γ • τ) = denom γ τ ^ 2 * E2 τ - 6 * I / π * γ 1 0 * denom γ τ := by
  have h0 : denom γ τ ≠ 0 := denom_ne_zero _ τ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := congrFun (E2_slash_action γ) τ
  rw [SL_slash_apply] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two] at h
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀
    (pow_ne_zero 2 h0)] at h
  rw [h]
  field_simp

-- The value of the Eisenstein series `E₂` at `-1 / τ`.
lemma E2_neg_inv (h : (σ : ℂ) = -1 / τ) : E2 σ = τ ^ 2 * E2 τ - 6 * I / π * τ := by
  rw [show σ = ModularGroup.S • τ from eq_smul (by simp [ModularGroup.S, h]), E2_smul,
    ModularGroup.denom_S]
  simp [ModularGroup.S]

private lemma E2_halveShift_neg_inv (h : (σ : ℂ) = -1 / τ) :
    E2 (halveShift σ) = τ ^ 2 * E2 (halveShift τ) - 12 * I / π * τ := by
  set γ : SL(2, ℤ) := ⟨!![1, -1; 2, -1], by simp⟩ with hγ
  have hd : denom γ (halveShift τ) = τ := by
    rw [ModularGroup.denom_apply]
    simp [hγ, halveShift]
    ring
  have hs : halveShift σ = γ • halveShift τ := by
    ext1
    have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
    have h1 : ((γ • halveShift τ : ℍ) : ℂ) = (halveShift τ - 1) / τ := by
      rw [← hd, ModularGroup.denom_apply, coe_specialLinearGroup_apply]
      simp [hγ, sub_eq_add_neg]
    rw [h1]
    simp only [halveShift, h]
    field_simp
    ring
  rw [hs, E2_smul, hd, show γ 1 0 = 2 from rfl]
  push_cast
  ring

-- The value of `formV` at `τ + 1`.
lemma formV_add_one (h : (σ : ℂ) = τ + 1) : formV σ = -formV τ := by
  have h1 : halve σ = halveShift τ := by ext1; simp [halve, halveShift, h]
  have h2 : E2 (halveShift σ) = E2 (halve τ) := E2_add_one (by simp [halve, halveShift, h]; ring)
  rw [formV, formV, h1, h2]
  ring

-- The value of `formW` at `τ + 1`.
lemma formW_add_one (h : (σ : ℂ) = τ + 1) : formW σ = formV τ + formW τ := by
  have h1 : E2 (double σ) = E2 (double τ) := by
    have h2 : ((double σ : ℍ) : ℂ) = (double τ : ℂ) + 1 + 1 := by simp [double, h]; ring
    set ρ : ℍ := ⟨(double τ : ℂ) + 1, by simpa using (double τ).im_pos⟩
    exact (E2_add_one (τ := ρ) h2).trans (E2_add_one rfl)
  have h2 : E2 (halveShift σ) = E2 (halve τ) := E2_add_one (by simp [halve, halveShift, h]; ring)
  rw [formV, formW, formW, h1, h2]
  ring

-- The value of `formV` at `-1 / τ`.
lemma formV_neg_inv (h : (σ : ℂ) = -1 / τ) : formV σ = -(τ ^ 2 * formW τ) := by
  have h1 : E2 (halve σ) = (double τ : ℂ) ^ 2 * E2 (double τ) - 6 * I / π * (double τ : ℂ) :=
    E2_neg_inv (by simp [halve, double, h]; ring)
  rw [formV, formW, h1, E2_halveShift_neg_inv h]
  simp only [double]
  ring

-- The value of `formW` at `-1 / τ`.
lemma formW_neg_inv (h : (σ : ℂ) = -1 / τ) : formW σ = -(τ ^ 2 * formV τ) := by
  have h1 : E2 (double σ) = (halve τ : ℂ) ^ 2 * E2 (halve τ) - 6 * I / π * (halve τ : ℂ) :=
    E2_neg_inv (by
      have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
      simp [halve, double, h]
      field_simp)
  rw [formV, formW, h1, E2_halveShift_neg_inv h]
  simp only [halve]
  ring

private lemma modularForm_smul {k : ℕ} (F : ModularForm 𝒮ℒ (k : ℤ)) (γ : SL(2, ℤ)) (τ : ℍ) :
    F (γ • τ) = denom γ τ ^ k * F τ :=
  SlashInvariantForm.slash_action_eqn'' F (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

-- A modular form of level one has the same value at `τ + 1` as at `τ`.
lemma modularForm_add_one {k : ℕ} (F : ModularForm 𝒮ℒ (k : ℤ)) (h : (σ : ℂ) = τ + 1) :
    F σ = F τ := by
  rw [show σ = ModularGroup.T • τ from eq_smul (by simp [ModularGroup.T, h]), modularForm_smul,
    ModularGroup.denom_apply]
  simp [ModularGroup.T]

-- The value at `-1 / τ` of a modular form of level one and weight `k` is `τᵏ` times its value at
-- `τ`.
lemma modularForm_neg_inv {k : ℕ} (F : ModularForm 𝒮ℒ (k : ℤ)) (h : (σ : ℂ) = -1 / τ) :
    F σ = τ ^ k * F τ := by
  rw [show σ = ModularGroup.S • τ from eq_smul (by simp [ModularGroup.S, h]), modularForm_smul,
    ModularGroup.denom_S]

/-! ### Level one -/

private lemma eq_zero_of_slash {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} (hf : MDiff f)
    (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f)
    (h0 : Tendsto f atImInfty (𝓝 0)) : f = 0 := by
  have hγ := SlashInvariantForm.slash_action_generators_SL2Z hS hT
  have hc : ∀ {c : OnePoint ℝ}, IsCusp c 𝒮ℒ → c.IsZeroAt f k := fun h ↦
    (OnePoint.isZeroAt_iff_forall_SL2Z ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp h)).mpr
      fun γ _ ↦ (hγ γ).symm ▸ h0
  let F : CuspForm 𝒮ℒ k := ⟨⟨f, by rintro _ ⟨γ, rfl⟩; exact hγ γ⟩, hf, hc⟩
  exact congrArg (fun G : CuspForm 𝒮ℒ k ↦ (G : ℍ → ℂ))
    (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F)

private lemma mdifferentiable_comp {f : ℍ → ℂ} (hf : MDiff f) {φ : ℍ → ℍ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hφ : ∀ τ : ℍ, (φ τ : ℂ) = g τ) : MDiff (fun τ ↦ f (φ τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  have hm : ∀ z ∈ {z : ℂ | 0 < z.im}, ((φ (ofComplex z) : ℍ) : ℂ) = g z := fun z hz ↦ by
    rw [hφ, ofComplex_apply_of_im_pos hz]
  refine (hf.comp hg.differentiableOn fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · rw [Set.mem_ofPred_eq, ← hm z hz]
    exact (φ (ofComplex z)).im_pos
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← hm z hz, ofComplex_apply]

-- The function `formV` is holomorphic.
lemma mdifferentiable_formV : MDiff formV := by
  have h1 := mdifferentiable_comp E2_mdifferentiable (φ := halveShift) (g := fun z ↦ (z + 1) / 2)
    (by fun_prop) fun _ ↦ rfl
  have h2 := mdifferentiable_comp E2_mdifferentiable (φ := halve) (g := fun z ↦ z / 2)
    (by fun_prop) fun _ ↦ rfl
  have h : formV = (3⁻¹ : ℂ) • ((fun τ ↦ E2 (halveShift τ)) - fun τ ↦ E2 (halve τ)) := by
    funext τ
    simp only [formV, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact h ▸ (h1.sub h2).const_smul _

-- The function `formW` is holomorphic.
lemma mdifferentiable_formW : MDiff formW := by
  have h1 := mdifferentiable_comp E2_mdifferentiable (φ := double) (g := fun z ↦ 2 * z)
    (by fun_prop) fun _ ↦ rfl
  have h2 := mdifferentiable_comp E2_mdifferentiable (φ := halveShift) (g := fun z ↦ (z + 1) / 2)
    (by fun_prop) fun _ ↦ rfl
  have h : formW =
      (3⁻¹ : ℂ) • ((4 : ℂ) • (fun τ ↦ E2 (double τ)) - fun τ ↦ E2 (halveShift τ)) := by
    funext τ
    simp only [formW, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact h ▸ ((h1.const_smul _).sub h2).const_smul _

private lemma tendsto_atImInfty_of_im {φ : ℍ → ℍ} {c : ℝ} (hc : 0 < c)
    (hφ : ∀ τ : ℍ, (φ τ).im = c * τ.im) : Tendsto φ atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact (tendsto_comap.const_mul_atTop hc).congr fun τ ↦ (hφ τ).symm

private lemma tendsto_halve : Tendsto halve atImInfty atImInfty :=
  tendsto_atImInfty_of_im one_half_pos fun τ ↦ by
    change ((τ : ℂ) / 2).im = _
    simp; ring

private lemma tendsto_halveShift : Tendsto halveShift atImInfty atImInfty :=
  tendsto_atImInfty_of_im one_half_pos fun τ ↦ by
    change (((τ : ℂ) + 1) / 2).im = _
    simp; ring

private lemma tendsto_double : Tendsto double atImInfty atImInfty :=
  tendsto_atImInfty_of_im two_pos fun τ ↦ by
    change (2 * (τ : ℂ)).im = _
    simp

private lemma tendsto_formV : Tendsto formV atImInfty (𝓝 0) := by
  have h := ((tendsto_E2_atImInfty.comp tendsto_halveShift).sub
    (tendsto_E2_atImInfty.comp tendsto_halve)).div_const 3
  simpa using! h

private lemma tendsto_formW : Tendsto formW atImInfty (𝓝 1) := by
  have h := (((tendsto_E2_atImInfty.comp tendsto_double).const_mul 4).sub
    (tendsto_E2_atImInfty.comp tendsto_halveShift)).div_const 3
  norm_num at h
  simpa using! h

private lemma slash_S {f g : ℍ → ℂ} (h : ∀ σ τ : ℍ, (σ : ℂ) = -1 / τ → f σ = -(τ ^ 2 * g τ)) :
    f ∣[(2 : ℤ)] ModularGroup.S = -g := by
  ext τ
  have h0 : (τ : ℂ) ≠ 0 := ne_zero τ
  rw [SL_slash_apply, ModularGroup.denom_S, h (ModularGroup.S • τ) τ (by
    rw [modular_S_smul]; simp [neg_div, inv_neg]), Pi.neg_apply,
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  field_simp

private lemma slash_T {f g : ℍ → ℂ} (h : ∀ σ τ : ℍ, (σ : ℂ) = τ + 1 → f σ = g τ) :
    f ∣[(2 : ℤ)] ModularGroup.T = g := by
  ext τ
  rw [SL_slash_apply, ModularGroup.denom_apply, h (ModularGroup.T • τ) τ (by
    rw [modular_T_smul, coe_vadd, add_comm]; simp)]
  simp [ModularGroup.T]

private lemma V_S : formV ∣[(2 : ℤ)] ModularGroup.S = -formW := slash_S fun _ _ ↦ formV_neg_inv

private lemma W_S : formW ∣[(2 : ℤ)] ModularGroup.S = -formV := slash_S fun _ _ ↦ formW_neg_inv

private lemma V_T : formV ∣[(2 : ℤ)] ModularGroup.T = -formV := slash_T fun _ _ ↦ formV_add_one

private lemma W_T : formW ∣[(2 : ℤ)] ModularGroup.T = formV + formW :=
  slash_T fun _ _ ↦ formW_add_one

-- The Eisenstein series `E₄` as a polynomial in `formV` and `formW`.
lemma E4_eq (τ : ℍ) : E₄ τ = formV τ ^ 2 + formV τ * formW τ + formW τ ^ 2 := by
  have hE : ∀ γ : SL(2, ℤ), (E₄ : ℍ → ℂ) ∣[(2 + 2 : ℤ)] γ = E₄ := fun γ ↦
    E₄.slash_action_eq' _ ⟨γ, rfl⟩
  have h := eq_zero_of_slash (k := 2 + 2) (by norm_num)
    (f := formV * formV + formV * formW + formW * formW - E₄)
    ((((mdifferentiable_formV.mul mdifferentiable_formV).add
      (mdifferentiable_formV.mul mdifferentiable_formW)).add
      (mdifferentiable_formW.mul mdifferentiable_formW)).sub E₄.holo')
    (by simp only [SlashAction.sub_slash, SlashAction.add_slash, mul_slash_SL2, hE, V_S, W_S]; ring)
    (by simp only [SlashAction.sub_slash, SlashAction.add_slash, mul_slash_SL2, hE, V_T, W_T]; ring)
    (by
      have := (((tendsto_formV.mul tendsto_formV).add (tendsto_formV.mul tendsto_formW)).add
        (tendsto_formW.mul tendsto_formW)).sub (tendsto_E_atImInfty (k := 4))
      simpa using! this)
  have := congrFun h τ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at this
  linear_combination -this

-- The Eisenstein series `E₆` as a polynomial in `formV` and `formW`.
lemma E6_eq (τ : ℍ) : E₆ τ =
    (2 * formV τ + formW τ) * (formV τ + 2 * formW τ) * (formW τ - formV τ) / 2 := by
  have hE : ∀ γ : SL(2, ℤ), (E₆ : ℍ → ℂ) ∣[(2 + 2 + 2 : ℤ)] γ = E₆ := fun γ ↦
    E₆.slash_action_eq' _ ⟨γ, rfl⟩
  have h := eq_zero_of_slash (k := 2 + 2 + 2) (by norm_num)
    (f := (formV + formV + formW) * (formV + formW + formW) * (formW - formV) - (2 : ℂ) • ⇑E₆)
    (((((mdifferentiable_formV.add mdifferentiable_formV).add mdifferentiable_formW).mul
      ((mdifferentiable_formV.add mdifferentiable_formW).add mdifferentiable_formW)).mul
      (mdifferentiable_formW.sub mdifferentiable_formV)).sub (E₆.holo'.const_smul _))
    (by
      simp only [SlashAction.sub_slash, SlashAction.add_slash, mul_slash_SL2, SL_smul_slash, hE,
        V_S, W_S]
      ring)
    (by
      simp only [SlashAction.sub_slash, SlashAction.add_slash, mul_slash_SL2, SL_smul_slash, hE,
        V_T, W_T]
      ring)
    (by
      have := ((((tendsto_formV.add tendsto_formV).add tendsto_formW).mul
        ((tendsto_formV.add tendsto_formW).add tendsto_formW)).mul
        (tendsto_formW.sub tendsto_formV)).sub ((tendsto_E_atImInfty (k := 6)).const_smul (2 : ℂ))
      norm_num at this
      simpa using! this)
  have := congrFun h τ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, Pi.smul_apply,
    smul_eq_mul] at this
  linear_combination -this / 2

-- The discriminant as a polynomial in `formV` and `formW`.
lemma discriminant_eq (τ : ℍ) :
    discriminant τ = (formV τ * formW τ * (formV τ + formW τ)) ^ 2 / 256 :=
  (discriminant_eq_E₄_cube_sub_E₆_sq τ).trans (by rw [E4_eq, E6_eq]; ring)

private lemma mul_form_ne_zero (τ : ℍ) : formV τ * formW τ * (formV τ + formW τ) ≠ 0 :=
  fun h ↦ discriminant_ne_zero τ (by rw [discriminant_eq, h]; norm_num)

/-! ### Derivatives -/

private lemma deriv_system (τ : ℍ) :
    (2 * formV τ + formW τ) * D formV τ + (formV τ + 2 * formW τ) * D formW τ =
      (E2 τ * E₄ τ - E₆ τ) / 3 ∧
    (-6 * formV τ ^ 2 - 6 * formV τ * formW τ + 3 * formW τ ^ 2) * D formV τ +
      (-3 * formV τ ^ 2 + 6 * formV τ * formW τ + 6 * formW τ ^ 2) * D formW τ =
      E2 τ * E₆ τ - E₄ τ ^ 2 := by
  have mV := mdifferentiable_formV
  have mW := mdifferentiable_formW
  have h4 : (E₄ : ℍ → ℂ) = formV * formV + formV * formW + formW * formW := by
    funext τ
    simp only [E4_eq, Pi.add_apply, Pi.mul_apply]
    ring
  have h6 : (2 : ℂ) • (E₆ : ℍ → ℂ) =
      (formV + formV + formW) * (formV + formW + formW) * (formW - formV) := by
    funext τ
    simp only [E6_eq, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have d4 := congrFun normalizedDerivOfComplex_E₄ τ
  have d6 := congrFun (normalizedDerivOfComplex_smul 2 (E₆ : ℍ → ℂ) E₆.holo') τ
  rw [normalizedDerivOfComplex_E₆, h6,
    normalizedDerivOfComplex_mul _ _ (((mV.add mV).add mW).mul ((mV.add mW).add mW)) (mW.sub mV),
    normalizedDerivOfComplex_mul _ _ ((mV.add mV).add mW) ((mV.add mW).add mW),
    normalizedDerivOfComplex_add _ _ (mV.add mV) mW, normalizedDerivOfComplex_add _ _ mV mV,
    normalizedDerivOfComplex_add _ _ (mV.add mW) mW, normalizedDerivOfComplex_add _ _ mV mW,
    normalizedDerivOfComplex_sub _ _ mW mV] at d6
  rw [show D (E₄ : ℍ → ℂ) = D (formV * formV + formV * formW + formW * formW) by rw [← h4],
    normalizedDerivOfComplex_add _ _ ((mV.mul mV).add (mV.mul mW)) (mW.mul mW),
    normalizedDerivOfComplex_add _ _ (mV.mul mV) (mV.mul mW),
    normalizedDerivOfComplex_mul _ _ mV mV, normalizedDerivOfComplex_mul _ _ mV mW,
    normalizedDerivOfComplex_mul _ _ mW mW] at d4
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply,
    smul_eq_mul] at d4 d6
  exact ⟨by linear_combination d4, by linear_combination d6⟩

-- The normalised derivative of `formV`.
lemma D_formV (τ : ℍ) : D formV τ = formV τ * (E2 τ + formV τ + 2 * formW τ) / 6 := by
  obtain ⟨h1, h2⟩ := deriv_system τ
  refine mul_left_cancel₀ (mul_form_ne_zero τ) ?_
  rw [E4_eq, E6_eq] at h1 h2
  linear_combination
    (-3 * formV τ ^ 2 + 6 * formV τ * formW τ + 6 * formW τ ^ 2) / 27 * h1 -
      (formV τ + 2 * formW τ) / 27 * h2

-- The normalised derivative of `formW`.
lemma D_formW (τ : ℍ) : D formW τ = formW τ * (E2 τ - 2 * formV τ - formW τ) / 6 := by
  obtain ⟨h1, h2⟩ := deriv_system τ
  refine mul_left_cancel₀ (mul_form_ne_zero τ) ?_
  rw [E4_eq, E6_eq] at h1 h2
  linear_combination
    (2 * formV τ + formW τ) / 27 * h2 -
      (-6 * formV τ ^ 2 - 6 * formV τ * formW τ + 3 * formW τ ^ 2) / 27 * h1

end

end MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
