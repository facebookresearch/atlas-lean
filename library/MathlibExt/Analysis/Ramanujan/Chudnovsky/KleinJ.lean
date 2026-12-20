/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Schwarzian
public import MathlibExt.NumberTheory.ModularForms.LevelNAlgebra

import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Klein's invariant on the upper half-plane

Functions on `ℂ` obtained from Mathlib's `E₂`, `E₄`, `E₆`, `Δ` through
`UpperHalfPlane.ofComplex` (junk values off the upper half-plane), Klein's invariant
`kleinJ = E₄³/Δ`, its modular invariance, Ramanujan's derivative formulas in the variable `z`,
the quasi-modular law of `E₂`, the third-order Schwarzian equation of `kleinJ`, and its cusp
asymptotics.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology Manifold MatrixGroups CongruenceSubgroup

noncomputable section

/-- **The upper half-plane in $\mathbb C$.** The set of $z \in \mathbb C$ with
$\operatorname{Im} z > 0$; it is Mathlib's `UpperHalfPlane.upperHalfPlaneSet` (`upperSet_eq`). -/
def upperSet : Set ℂ := {z | 0 < z.im}

/-- **`upperSet` is Mathlib's upper half-plane set.** -/
theorem upperSet_eq : upperSet = UpperHalfPlane.upperHalfPlaneSet := rfl

/-- **$E_4$ on $\mathbb C$.** $E_4(z)$ for $\operatorname{Im} z > 0$; off the upper half-plane
the value is taken at `UpperHalfPlane.ofComplex z`. -/
def E4c : ℂ → ℂ := (⇑ModularForm.E₄) ∘ UpperHalfPlane.ofComplex

/-- **$E_6$ on $\mathbb C$.** $E_6(z)$ for $\operatorname{Im} z > 0$; off the upper half-plane
the value is taken at `UpperHalfPlane.ofComplex z`. -/
def E6c : ℂ → ℂ := (⇑ModularForm.E₆) ∘ UpperHalfPlane.ofComplex

/-- **$E_2$ on $\mathbb C$.** $E_2(z)$ for $\operatorname{Im} z > 0$; off the upper half-plane
the value is taken at `UpperHalfPlane.ofComplex z`. -/
def E2c : ℂ → ℂ := EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex

/-- **$\Delta$ on $\mathbb C$.** $\Delta(z)$ for $\operatorname{Im} z > 0$; off the upper
half-plane the value is taken at `UpperHalfPlane.ofComplex z`. -/
def Deltac : ℂ → ℂ := ModularForm.discriminant ∘ UpperHalfPlane.ofComplex

/-- **Klein's invariant.** $j(z) = E_4(z)^3/\Delta(z)$ on the upper half-plane, extended to
$\mathbb C$ through `UpperHalfPlane.ofComplex`. On the upper half-plane it is `WLight.jFunction`
(`kleinJ_eq_jFunction`). -/
def kleinJ (z : ℂ) : ℂ := E4c z ^ 3 / Deltac z

/-- **Klein's invariant is `jFunction`.** For $\tau$ in the upper half-plane,
$j(\tau) = E_4(\tau)^3/\Delta(\tau)$ is the value of `WLight.jFunction` at $\tau$. -/
theorem kleinJ_eq_jFunction (τ : UpperHalfPlane) : kleinJ τ = WLight.jFunction τ := by
  simp [kleinJ, E4c, Deltac, WLight.jFunction_apply, UpperHalfPlane.ofComplex_apply]

/-! ### Auxiliary facts -/

private lemma isOpen_upperSet : IsOpen upperSet :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- A holomorphic function on `ℍ`, read on `ℂ` through `ofComplex`, is differentiable on the
upper half-plane. -/
private lemma differentiableOn_comp_ofComplex {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) :
    DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) upperSet :=
  UpperHalfPlane.mdifferentiable_iff.mp hF

/-- The derivative in `z` of a holomorphic function on `ℍ` is `2πi` times its normalized
derivative `D`. -/
private lemma hasDerivAt_comp_ofComplex {F : UpperHalfPlane → ℂ}
    (hF : MDiff F) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (F ∘ UpperHalfPlane.ofComplex)
      (2 * π * I * Derivative.normalizedDerivOfComplex F ⟨z, hz⟩) z := by
  have hd : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) z :=
    (differentiableOn_comp_ofComplex hF z hz).differentiableAt
      (isOpen_upperSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  simp only [Derivative.normalizedDerivOfComplex]
  field_simp [two_pi_I_ne_zero]

private lemma E4c_apply {z : ℂ} (hz : 0 < z.im) : E4c z = ModularForm.E₄ ⟨z, hz⟩ := by
  simp [E4c, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma E6c_apply {z : ℂ} (hz : 0 < z.im) : E6c z = ModularForm.E₆ ⟨z, hz⟩ := by
  simp [E6c, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma E2c_apply {z : ℂ} (hz : 0 < z.im) : E2c z = EisensteinSeries.E2 ⟨z, hz⟩ := by
  simp [E2c, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma Deltac_apply {z : ℂ} (hz : 0 < z.im) :
    Deltac z = ModularForm.discriminant ⟨z, hz⟩ := by
  simp [Deltac, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma mdiff_discriminant : MDiff ModularForm.discriminant :=
  CuspForm.coe_discriminant ▸ ModularFormClass.holo CuspForm.discriminant

/-- The element of `SL(2, ℤ)` with entries `a, b, c, d`. -/
private def slMat (a b c d : ℤ) (h : a * d - b * c = 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩

private lemma coe_slMat_smul (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    ((slMat a b c d h • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) =
      (a * z + b) / (c * z + d) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [slMat]

private lemma denom_slMat (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    UpperHalfPlane.denom (slMat a b c d h) (⟨z, hz⟩ : UpperHalfPlane) = c * z + d := by
  rw [ModularGroup.denom_apply]
  simp [slMat]

private lemma im_moebius_pos (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    0 < ((a * z + b) / (c * z + d)).im := by
  rw [← coe_slMat_smul a b c d h hz]
  exact (slMat a b c d h • (⟨z, hz⟩ : UpperHalfPlane)).im_pos

private lemma ofComplex_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    UpperHalfPlane.ofComplex ((a * z + b) / (c * z + d)) =
      slMat a b c d h • (⟨z, hz⟩ : UpperHalfPlane) := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_moebius_pos a b c d h hz)]
  ext
  exact (coe_slMat_smul a b c d h hz).symm

private lemma denom_ne_zero' (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    (c * z + d : ℂ) ≠ 0 := by
  rw [← denom_slMat a b c d h hz]
  exact UpperHalfPlane.denom_ne_zero _ _

/-! ### Holomorphy -/

/-- **$E_4$ is holomorphic** on the upper half-plane. -/
theorem differentiableOn_E4c : DifferentiableOn ℂ E4c upperSet :=
  differentiableOn_comp_ofComplex (ModularFormClass.holo _)

/-- **$E_6$ is holomorphic** on the upper half-plane. -/
theorem differentiableOn_E6c : DifferentiableOn ℂ E6c upperSet :=
  differentiableOn_comp_ofComplex (ModularFormClass.holo _)

/-- **$E_2$ is holomorphic** on the upper half-plane. -/
theorem differentiableOn_E2c : DifferentiableOn ℂ E2c upperSet :=
  differentiableOn_comp_ofComplex E2_mdifferentiable

private lemma differentiableOn_Deltac : DifferentiableOn ℂ Deltac upperSet :=
  differentiableOn_comp_ofComplex mdiff_discriminant

/-- **$\Delta$ does not vanish** on the upper half-plane: $\Delta(z) \ne 0$ for
$\operatorname{Im} z > 0$. -/
theorem Deltac_ne_zero {z : ℂ} (hz : 0 < z.im) : Deltac z ≠ 0 := by
  rw [Deltac_apply hz]
  exact ModularForm.discriminant_ne_zero _

/-- **Klein's invariant is holomorphic** on the upper half-plane. -/
theorem differentiableOn_kleinJ : DifferentiableOn ℂ kleinJ upperSet :=
  (differentiableOn_E4c.pow 3).div differentiableOn_Deltac fun _ hz => Deltac_ne_zero hz

/-! ### Modularity -/

/-- **Modularity of $E_4$.** For $ad - bc = 1$ and $z$ in the upper half-plane,
$E_4((az+b)/(cz+d)) = (cz+d)^4 E_4(z)$. -/
theorem E4c_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    E4c ((a * z + b) / (c * z + d)) = (c * z + d) ^ 4 * E4c z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) Γ(1) 4 :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  have key := SlashInvariantForm.slash_action_eqn_SL'' ModularForm.E₄
    (CongruenceSubgroup.mem_Gamma_one (slMat a b c d h)) ⟨z, hz⟩
  rw [denom_slMat, ← ofComplex_moebius a b c d h hz, ← E4c_apply hz] at key
  exact_mod_cast key

/-- **Modularity of $E_6$.** For $ad - bc = 1$ and $z$ in the upper half-plane,
$E_6((az+b)/(cz+d)) = (cz+d)^6 E_6(z)$. -/
theorem E6c_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    E6c ((a * z + b) / (c * z + d)) = (c * z + d) ^ 6 * E6c z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 :=
    CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  have key := SlashInvariantForm.slash_action_eqn_SL'' ModularForm.E₆
    (CongruenceSubgroup.mem_Gamma_one (slMat a b c d h)) ⟨z, hz⟩
  rw [denom_slMat, ← ofComplex_moebius a b c d h hz, ← E6c_apply hz] at key
  exact_mod_cast key

/-- **Quasi-modularity of $E_2$.** For $ad - bc = 1$ and $z$ in the upper half-plane,
$E_2((az+b)/(cz+d)) = (cz+d)^2 E_2(z) + 6c(cz+d)/(\pi i)$. -/
theorem E2c_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    E2c ((a * z + b) / (c * z + d)) =
      (c * z + d) ^ 2 * E2c z + 6 * c * (c * z + d) / (π * I) := by
  have key := congrFun (EisensteinSeries.E2_slash_action (slMat a b c d h)) ⟨z, hz⟩
  have hD2 : EisensteinSeries.D2 (slMat a b c d h) ⟨z, hz⟩ = 2 * π * I * c / (c * z + d) := by
    rw [EisensteinSeries.D2, ModularGroup.denom_apply]
    simp [slMat]
  rw [ModularForm.SL_slash_apply, denom_slMat] at key
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hD2, riemannZeta_two] at key
  have hden := denom_ne_zero' a b c d h hz
  have hl : E2c ((a * z + b) / (c * z + d)) = EisensteinSeries.E2 (slMat a b c d h • ⟨z, hz⟩) := by
    simp only [E2c, Function.comp_apply, ofComplex_moebius a b c d h hz]
  rw [hl, E2c_apply hz]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [zpow_neg, zpow_two] at key
  field_simp at key
  field_simp
  linear_combination I * key - 6 * c * (c * z + d) * I_sq

/-- **The discriminant relation.** $E_6^2 = E_4^3 - 1728\,\Delta$. -/
theorem E6c_sq {z : ℂ} (hz : 0 < z.im) : E6c z ^ 2 = E4c z ^ 3 - 1728 * Deltac z := by
  rw [E6c_apply hz, E4c_apply hz, Deltac_apply hz,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

private lemma Deltac_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    Deltac ((a * z + b) / (c * z + d)) = (c * z + d) ^ 12 * Deltac z := by
  have h1 := E6c_sq (im_moebius_pos a b c d h hz)
  have h2 := E6c_sq hz
  rw [E4c_moebius a b c d h hz, E6c_moebius a b c d h hz] at h1
  linear_combination (h1 - h2 * (c * z + d) ^ 12) / 1728

/-- **Modular invariance of $j$.** For integers $a, b, c, d$ with $ad - bc = 1$ and $z$ in the
upper half-plane, $j((az+b)/(cz+d)) = j(z)$. -/
theorem kleinJ_moebius (a b c d : ℤ) (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    kleinJ ((a * z + b) / (c * z + d)) = kleinJ z := by
  have hden := denom_ne_zero' a b c d h hz
  have hΔ := Deltac_ne_zero hz
  rw [kleinJ, kleinJ, E4c_moebius a b c d h hz, Deltac_moebius a b c d h hz]
  field_simp

/-! ### Ramanujan's formulas in the variable `z` -/

/-- **Ramanujan's formula for $E_2$ in the variable $z$.** On the upper half-plane,
$E_2' = \frac{2\pi i}{12}(E_2^2 - E_4)$. -/
theorem hasDerivAt_E2c {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt E2c (2 * π * I / 12 * (E2c z ^ 2 - E4c z)) z := by
  refine (hasDerivAt_comp_ofComplex E2_mdifferentiable hz).congr_deriv ?_
  rw [Derivative.normalizedDerivOfComplex_E₂, E2c_apply hz, E4c_apply hz]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- **Ramanujan's formula for $E_4$ in the variable $z$.** On the upper half-plane,
$E_4' = \frac{2\pi i}{3}(E_2 E_4 - E_6)$. -/
theorem hasDerivAt_E4c {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt E4c (2 * π * I / 3 * (E2c z * E4c z - E6c z)) z := by
  refine (hasDerivAt_comp_ofComplex (ModularFormClass.holo ModularForm.E₄) hz).congr_deriv ?_
  rw [Derivative.normalizedDerivOfComplex_E₄, E2c_apply hz, E4c_apply hz, E6c_apply hz]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- **Ramanujan's formula for $E_6$ in the variable $z$.** On the upper half-plane,
$E_6' = \frac{2\pi i}{2}(E_2 E_6 - E_4^2)$. -/
theorem hasDerivAt_E6c {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt E6c (2 * π * I / 2 * (E2c z * E6c z - E4c z ^ 2)) z := by
  refine (hasDerivAt_comp_ofComplex (ModularFormClass.holo ModularForm.E₆) hz).congr_deriv ?_
  rw [Derivative.normalizedDerivOfComplex_E₆, E2c_apply hz, E4c_apply hz, E6c_apply hz]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_Deltac {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt Deltac (2 * π * I * (E2c z * Deltac z)) z := by
  refine (hasDerivAt_comp_ofComplex mdiff_discriminant hz).congr_deriv ?_
  rw [ModularForm.normalizedDerivOfComplex_discriminant, E2c_apply hz, Deltac_apply hz]
  rfl

/-! ### The derivatives of `kleinJ` -/

-- The first three derivatives of `kleinJ`, as rational expressions in `E₂, E₄, E₆, Δ`.
private def j1 (w : ℂ) : ℂ := -(2 * π * I) * (E4c w ^ 2 * E6c w / Deltac w)

private def j2 (w : ℂ) : ℂ :=
  -(2 * π * I) ^ 2 / 6 *
    (E4c w * (E2c w * E4c w * E6c w - 3 * E4c w ^ 3 - 4 * E6c w ^ 2) / Deltac w)

private def j3 (w : ℂ) : ℂ :=
  -(2 * π * I) ^ 3 / 72 *
    ((3 * (E2c w ^ 2 * E4c w ^ 2 * E6c w) - 18 * (E2c w * E4c w ^ 4) -
      24 * (E2c w * E4c w * E6c w ^ 2) + 95 * (E4c w ^ 3 * E6c w) + 16 * E6c w ^ 3) /
      Deltac w)

private lemma hasDerivAt_kleinJ_j1 {w : ℂ} (hw : 0 < w.im) : HasDerivAt kleinJ (j1 w) w := by
  have h4 := hasDerivAt_E4c hw
  have hΔ := hasDerivAt_Deltac hw
  have hne := Deltac_ne_zero hw
  refine ((h4.pow 3).div hΔ hne).congr_deriv ?_
  simp only [j1, Pi.pow_apply]
  field_simp
  ring

private lemma hasDerivAt_j1 {w : ℂ} (hw : 0 < w.im) : HasDerivAt j1 (j2 w) w := by
  have h2 := hasDerivAt_E2c hw
  have h4 := hasDerivAt_E4c hw
  have h6 := hasDerivAt_E6c hw
  have hΔ := hasDerivAt_Deltac hw
  have hne := Deltac_ne_zero hw
  change HasDerivAt (fun w => -(2 * π * I) * (E4c w ^ 2 * E6c w / Deltac w)) _ w
  refine ((((h4.pow 2).mul h6).div hΔ hne).const_mul _).congr_deriv ?_
  simp only [j2, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

private lemma hasDerivAt_j2 {w : ℂ} (hw : 0 < w.im) : HasDerivAt j2 (j3 w) w := by
  have h2 := hasDerivAt_E2c hw
  have h4 := hasDerivAt_E4c hw
  have h6 := hasDerivAt_E6c hw
  have hΔ := hasDerivAt_Deltac hw
  have hne := Deltac_ne_zero hw
  change HasDerivAt (fun w => -(2 * π * I) ^ 2 / 6 *
    (E4c w * (E2c w * E4c w * E6c w - 3 * E4c w ^ 3 - 4 * E6c w ^ 2) / Deltac w)) _ w
  refine (((h4.mul ((((h2.mul h4).mul h6).sub ((h4.pow 3).const_mul 3)).sub
    ((h6.pow 2).const_mul 4))).div hΔ hne).const_mul _).congr_deriv ?_
  simp only [j3, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

private lemma deriv_kleinJ_eq {w : ℂ} (hw : 0 < w.im) : deriv kleinJ w = j1 w :=
  (hasDerivAt_kleinJ_j1 hw).deriv

private lemma deriv_deriv_kleinJ_eq {w : ℂ} (hw : 0 < w.im) :
    deriv (deriv kleinJ) w = j2 w := by
  have hev : deriv kleinJ =ᶠ[𝓝 w] j1 := by
    filter_upwards [isOpen_upperSet.mem_nhds hw] with v hv
    exact deriv_kleinJ_eq hv
  rw [hev.deriv_eq]
  exact (hasDerivAt_j1 hw).deriv

private lemma deriv_deriv_deriv_kleinJ_eq {w : ℂ} (hw : 0 < w.im) :
    deriv (deriv (deriv kleinJ)) w = j3 w := by
  have hev : deriv (deriv kleinJ) =ᶠ[𝓝 w] j2 := by
    filter_upwards [isOpen_upperSet.mem_nhds hw] with v hv
    exact deriv_deriv_kleinJ_eq hv
  rw [hev.deriv_eq]
  exact (hasDerivAt_j2 hw).deriv

/-- **The derivative of $j$.** For $\operatorname{Im} z > 0$ with $E_4(z) \ne 0$,
$j'(z) = -2\pi i\, j(z) E_6(z)/E_4(z)$. -/
theorem hasDerivAt_kleinJ {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) :
    HasDerivAt kleinJ (-2 * π * I * kleinJ z * E6c z / E4c z) z := by
  refine (hasDerivAt_kleinJ_j1 hz).congr_deriv ?_
  have hne := Deltac_ne_zero hz
  simp only [j1, kleinJ]
  field_simp

-- The Schwarzian identity as an identity of rational functions in `E₂, E₄, E₆`, with
-- `c = 2πi` and `Δ = (E₄³ - E₆²)/1728`.
private lemma schwarzian_alg (c e2 e4 e6 Δ : ℂ) (hc : c ≠ 0) (h4 : e4 ≠ 0) (h6 : e6 ≠ 0)
    (hΔ : Δ ≠ 0) (hrel : e6 ^ 2 = e4 ^ 3 - 1728 * Δ) :
    (-c ^ 3 / 72 * ((3 * (e2 ^ 2 * e4 ^ 2 * e6) - 18 * (e2 * e4 ^ 4) -
        24 * (e2 * e4 * e6 ^ 2) + 95 * (e4 ^ 3 * e6) + 16 * e6 ^ 3) / Δ)) /
        (-c * (e4 ^ 2 * e6 / Δ)) -
      3 / 2 * ((-c ^ 2 / 6 * (e4 * (e2 * e4 * e6 - 3 * e4 ^ 3 - 4 * e6 ^ 2) / Δ)) /
        (-c * (e4 ^ 2 * e6 / Δ))) ^ 2 =
    -(((e4 ^ 3 / Δ) ^ 2 - 1968 * (e4 ^ 3 / Δ) + 2654208) /
        (2 * (e4 ^ 3 / Δ) ^ 2 * (e4 ^ 3 / Δ - 1728) ^ 2)) *
      (-c * (e4 ^ 2 * e6 / Δ)) ^ 2 := by
  have hj : e4 ^ 3 / Δ - 1728 = e6 ^ 2 / Δ := by
    field_simp
    linear_combination -hrel
  rw [hj]
  have hΔ' : Δ = (e4 ^ 3 - e6 ^ 2) / 1728 := by linear_combination hrel / 1728
  subst hΔ'
  have hd : e4 ^ 3 - e6 ^ 2 ≠ 0 := by
    intro h0
    apply hΔ
    rw [h0, zero_div]
  field_simp
  ring

/-- **The Schwarzian equation of $j$.** For $\operatorname{Im} z > 0$ with $E_4(z) E_6(z) \ne 0$,
$\{j, z\} = -\dfrac{j^2 - 1968 j + 2654208}{2 j^2 (j - 1728)^2}\, j'(z)^2$. -/
theorem schwarzian_kleinJ {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) (h6 : E6c z ≠ 0) :
    schwarzian kleinJ z =
      -((kleinJ z ^ 2 - 1968 * kleinJ z + 2654208) /
        (2 * kleinJ z ^ 2 * (kleinJ z - 1728) ^ 2)) * deriv kleinJ z ^ 2 := by
  rw [schwarzian, deriv_deriv_deriv_kleinJ_eq hz, deriv_deriv_kleinJ_eq hz,
    deriv_kleinJ_eq hz]
  simp only [j1, j2, j3, kleinJ]
  have := schwarzian_alg (2 * π * I) (E2c z) (E4c z) (E6c z) (Deltac z) two_pi_I_ne_zero h4 h6
    (Deltac_ne_zero hz) (E6c_sq hz)
  exact this

/-! ### Cusp behaviour -/

/-- **The cusp behaviour of $E_4$.** $E_4(z) \to 1$ as $\operatorname{Im} z \to \infty$. -/
theorem tendsto_E4c : Tendsto E4c (comap Complex.im atTop) (𝓝 1) :=
  (EisensteinSeries.tendsto_E_atImInfty (k := 4)).comp UpperHalfPlane.tendsto_comap_im_ofComplex

/-- **The cusp behaviour of $E_6$.** $E_6(z) \to 1$ as $\operatorname{Im} z \to \infty$. -/
theorem tendsto_E6c : Tendsto E6c (comap Complex.im atTop) (𝓝 1) :=
  (EisensteinSeries.tendsto_E_atImInfty (k := 6)).comp UpperHalfPlane.tendsto_comap_im_ofComplex

/-- **The cusp behaviour of $j$.** $j(z)\, e^{2\pi i z} \to 1$ as
$\operatorname{Im} z \to \infty$. -/
theorem tendsto_kleinJ_mul_q :
    Tendsto (fun z : ℂ => kleinJ z * cexp (2 * π * I * z)) (comap Complex.im atTop) (𝓝 1) := by
  set P : ℂ → ℂ := fun z =>
    ∏' n : ℕ, (1 - ModularForm.eta_q n (UpperHalfPlane.ofComplex z : ℂ)) ^ 24 with hP
  have hPlim : Tendsto P (comap Complex.im atTop) (𝓝 1) :=
    ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp
      UpperHalfPlane.tendsto_comap_im_ofComplex
  have hlim : Tendsto (fun z => E4c z ^ 3 / P z) (comap Complex.im atTop) (𝓝 1) := by
    have := (tendsto_E4c.pow 3).div hPlim one_ne_zero
    rw [one_pow, div_one] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with z hz
  have hz' : 0 < z.im := hz
  have hq : Deltac z = cexp (2 * π * I * z) * P z := by
    rw [Deltac_apply hz', ModularForm.discriminant_eq_q_prod, hP]
    simp [Function.Periodic.qParam, UpperHalfPlane.ofComplex_apply_of_im_pos hz']
  have hΔ := Deltac_ne_zero hz'
  have hPne : P z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hΔ hq
  rw [kleinJ, hq]
  field_simp [Complex.exp_ne_zero]

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
