/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Exponential decay of `f ḡ yᵏ` at every cusp of `Γ₀(N)`

For cusp forms `f` and `g` of weight `k` on `Γ₁(N)`, `N ≥ 1`, and `γ ∈ SL₂(ℤ)`:

* `CuspForm.natCast_mem_strictPeriods_conj`: `N` is a strict period of `γ⁻¹ Γ₁(N) γ`;
* `CuspForm.exists_bound_petersson_smul`: `|f(γz) conj(g(γz)) Im(γz)^k| ≤ C e^{-2π Im(z)/N}` for
  `Im(z)` large.

The decay at `∞` of a cusp form with a strict period is Mathlib's
`CuspFormClass.exp_decay_atImInfty`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups Pointwise Real ModularForm

namespace CuspForm

/-- For $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, $\gamma T^N \gamma^{-1} \in \Gamma_1(N)$, with
$T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$: $T^N$ lies in the normal subgroup $\Gamma(N)$,
which is contained in $\Gamma_1(N)$. -/
theorem conj_T_pow_mem_Gamma1 (N : ℕ) (γ : SL(2, ℤ)) :
    γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ ∈ Gamma1 N := by
  have hT : ModularGroup.T ^ (N : ℤ) ∈ Gamma N := by
    rw [Gamma_mem, ModularGroup.coe_T_zpow]
    simp
  have h := (Gamma_normal N).conj_mem _ hT γ
  rw [Gamma_mem] at h
  rw [Gamma1_mem]
  exact ⟨h.1, h.2.2.2, h.2.2.1⟩

/-- For $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, $N$ is a strict period of the conjugate
$\gamma^{-1} \Gamma_1(N) \gamma$ in $\mathrm{GL}_2(\mathbb{R})$, the group of the slashed form
$f \mid_k \gamma$ of a form $f$ on $\Gamma_1(N)$ (`CuspForm.translate`). -/
theorem natCast_mem_strictPeriods_conj (N : ℕ) (γ : SL(2, ℤ)) :
    (N : ℝ) ∈ (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ •
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
  refine Subgroup.mem_map.2 ⟨γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹, conj_T_pow_mem_Gamma1 N γ, ?_⟩
  rw [map_mul, map_mul, map_inv]
  congr 2
  ext i j
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    ModularGroup.coe_T_zpow, Matrix.GeneralLinearGroup.upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp

/--
$|\overline{f(\tau)}\, f'(\tau)\, \operatorname{Im}(\tau)^k| =
|f(\tau)|\, |f'(\tau)|\, \operatorname{Im}(\tau)^k$
for Mathlib's `UpperHalfPlane.petersson`. -/
theorem norm_petersson (k : ℤ) (f f' : ℍ → ℂ) (τ : ℍ) :
    ‖petersson k f f' τ‖ = ‖f τ‖ * ‖f' τ‖ * τ.im ^ k := by
  rw [petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg τ.im_pos.le]

/-- **Exponential decay of $f \bar g y^k$ at every cusp of $\Gamma_0(N)$.** Let $N \ge 1$, $k$ an
integer, and $f$, $g$ cusp forms of weight $k$ on $\Gamma_1(N)$, with
$F(z) = f(z) \overline{g(z)} \operatorname{Im}(z)^k$ (up to conjugation, Mathlib's
`UpperHalfPlane.petersson k f g`). Then for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ there are
constants $C$ and $A$ with
$$|F(\gamma z)| \le C e^{-2\pi \operatorname{Im}(z) / N} \qquad (\operatorname{Im}(z) \ge A).$$
Indeed $F(\gamma z) = (f \mid_k \gamma)(z) \overline{(g \mid_k \gamma)(z)} \operatorname{Im}(z)^k$
(`UpperHalfPlane.petersson_slash`), the slashed forms are cusp forms for
$\gamma^{-1} \Gamma_1(N) \gamma$, which has the strict period $N$, so each is
$O(e^{-2\pi \operatorname{Im}(z)/N})$ (`CuspFormClass.exp_decay_atImInfty`), and
$\operatorname{Im}(z)^k e^{-2\pi \operatorname{Im}(z)/N} \to 0$. -/
theorem exists_bound_petersson_smul {N : ℕ} (hN : 0 < N) {k : ℤ}
    (f g : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    ∃ C A : ℝ, ∀ τ : ℍ, A ≤ τ.im →
      ‖petersson k f g (γ • τ)‖ ≤ C * Real.exp (-(2 * π / N) * τ.im) := by
  set b : ℝ := 2 * π / N with hb
  have hb0 : 0 < b := by positivity
  have hper := natCast_mem_strictPeriods_conj N γ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨c₁, hc₁, hF⟩ := (CuspFormClass.exp_decay_atImInfty
    (CuspForm.translate f (mapGL ℝ γ)) hN' hper).exists_nonneg
  obtain ⟨c₂, hc₂, hG⟩ := (CuspFormClass.exp_decay_atImInfty
    (CuspForm.translate g (mapGL ℝ γ)) hN' hper).exists_nonneg
  have him : Tendsto (fun τ : ℍ => τ.im ^ (k : ℝ) * Real.exp (-b * τ.im)) atImInfty (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) b hb0).comp tendsto_comap
  have hev := (hF.bound.and hG.bound).and (him.eventually (gt_mem_nhds one_pos))
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hev
  refine ⟨c₁ * c₂, A, fun τ hτ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hA τ hτ
  have hslash := petersson_slash k f g (mapGL ℝ γ) τ
  have hdet : (Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ) = 1 := by
    simp [Matrix.SpecialLinearGroup.mapGL]
  have hσ : UpperHalfPlane.σ (mapGL ℝ γ) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (by rw [hdet]; exact one_pos)]
  rw [hdet, hσ, abs_one] at hslash
  simp only [Complex.ofReal_one, one_zpow, one_mul, ContinuousAlgEquiv.refl_apply] at hslash
  have hact : (mapGL ℝ γ) • τ = γ • τ := rfl
  rw [hact] at hslash
  rw [← hslash, norm_petersson, ← CuspForm.coe_translate, ← CuspForm.coe_translate]
  have he : ‖Real.exp (-2 * π * τ.im / N)‖ = Real.exp (-b * τ.im) := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, hb]
    congr 1
    ring
  rw [he] at h1 h2
  have hk : τ.im ^ k = τ.im ^ (k : ℝ) := (Real.rpow_intCast _ _).symm
  rw [hk]
  have hpos : 0 ≤ τ.im ^ (k : ℝ) := Real.rpow_nonneg τ.im_pos.le _
  have hE : 0 < Real.exp (-b * τ.im) := Real.exp_pos _
  calc ‖CuspForm.translate f (mapGL ℝ γ) τ‖ * ‖CuspForm.translate g (mapGL ℝ γ) τ‖ *
        τ.im ^ (k : ℝ)
      ≤ (c₁ * Real.exp (-b * τ.im)) * (c₂ * Real.exp (-b * τ.im)) * τ.im ^ (k : ℝ) := by
        gcongr
    _ = c₁ * c₂ * Real.exp (-b * τ.im) * (τ.im ^ (k : ℝ) * Real.exp (-b * τ.im)) := by ring
    _ ≤ c₁ * c₂ * Real.exp (-b * τ.im) * 1 := by
        gcongr
    _ = c₁ * c₂ * Real.exp (-b * τ.im) := mul_one _

end CuspForm

end
