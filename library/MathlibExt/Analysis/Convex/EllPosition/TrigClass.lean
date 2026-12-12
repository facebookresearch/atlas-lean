/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import MathlibExt.Analysis.Convex.EllPosition.Gaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trigonometric polynomials and the Gaussian projection

A *trigonometric polynomial* `G : E → E` is a finite sum
`G x = ∑ⱼ (cos ⟪x, tⱼ⟫ • aⱼ + sin ⟪x, tⱼ⟫ • bⱼ)`. This file computes, against the standard
Gaussian measure `γ`:

* the `L²` pairing `∫ ⟪ψ x, G x⟫ dγ` of two trigonometric polynomials (`TrigPoly.inner2`);
* the Mehler average `∫ G (ρ x + σ y) dγ(y)` (`ρ² + σ² = 1`), again a trigonometric polynomial;
* the entire function `TrigPoly.pair ψ G : ℂ → ℂ` whose value at real `ρ` is the pairing of
  `ψ` with the Mehler average of `G`, and whose derivative at `0` is the pairing of `ψ` with the
  Gaussian projection of `G`.

The *Gaussian projection* of `F : E → E` is the linear map `x ↦ ∫ ⟪y, x⟫ F y dγ(y)`, written
in an orthonormal basis (`gaussProj`); `gaussPair ψ F = ∫ ⟪ψ x, gaussProj F x⟫ dγ(x)` for
square-integrable `ψ`.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University
  Press, 1989, Chapter 2.
-/

@[expose] public section

namespace MathlibExt.ConvexBody

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Helpers

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Products of two bounded trigonometric functions of linear forms are integrable. -/
theorem integrable_trig_mul_trig {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∀ u, |f u| ≤ 1) (hg1 : ∀ u, |g u| ≤ 1) (s t : E) (c : ℝ) :
    Integrable (fun x : E ↦ f ⟪x, s⟫ * g ⟪x, t⟫ * c) (stdGaussian E) :=
  integrable_stdGaussian_of_bounded (by fun_prop) |c| fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f ⟪x, s⟫| * |g ⟪x, t⟫| * |c| ≤ 1 * 1 * |c| := by
          gcongr
          · exact hf1 _
          · exact hg1 _
      _ = |c| := by ring

/-- `|cos u| ≤ 1`. -/
theorem abs_cos_le_one' (u : ℝ) : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
/-- `|sin u| ≤ 1`. -/
theorem abs_sin_le_one' (u : ℝ) : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u

/-- A trigonometric function of a linear form times a linear form is integrable. -/
theorem integrable_trig_mul_inner {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ u, |f u| ≤ 1)
    (s e : E) (c : ℝ) :
    Integrable (fun x : E ↦ f ⟪x, s⟫ * ⟪x, e⟫ * c) (stdGaussian E) := by
  refine ((integrable_norm_stdGaussian (E := E)).mul_const (‖e‖ * |c|)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hf1 ⟪x, s⟫
  have h2 : |⟪x, e⟫| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
  calc |f ⟪x, s⟫| * |⟪x, e⟫| * |c| ≤ 1 * (‖x‖ * ‖e‖) * |c| := by gcongr
    _ = ‖x‖ * (‖e‖ * |c|) := by ring

end Helpers

/-- A trigonometric polynomial `x ↦ ∑ⱼ (cos ⟪x, tⱼ⟫ • aⱼ + sin ⟪x, tⱼ⟫ • bⱼ)` with
frequencies `tⱼ = freq j`, cosine coefficients `aⱼ = cosCoef j` and sine coefficients
`bⱼ = sinCoef j`. -/
structure TrigPoly (E : Type*) where
  /-- The number of frequencies. -/
  m : ℕ
  /-- The frequencies. -/
  freq : Fin m → E
  /-- The cosine coefficients. -/
  cosCoef : Fin m → E
  /-- The sine coefficients. -/
  sinCoef : Fin m → E

namespace TrigPoly

/-- The function defined by a trigonometric polynomial. -/
noncomputable def eval (G : TrigPoly E) (x : E) : E :=
  ∑ j, (Real.cos ⟪x, G.freq j⟫ • G.cosCoef j + Real.sin ⟪x, G.freq j⟫ • G.sinCoef j)

/-- A trigonometric polynomial is continuous. -/
theorem continuous_eval (G : TrigPoly E) : Continuous G.eval := by
  unfold eval; fun_prop

/-- A trigonometric polynomial is bounded by the sum of the norms of its coefficients. -/
theorem norm_eval_le (G : TrigPoly E) (x : E) :
    ‖G.eval x‖ ≤ ∑ j, (‖G.cosCoef j‖ + ‖G.sinCoef j‖) := by
  unfold eval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)


/-- The image of a trigonometric polynomial under a linear map `S`, applied to the
coefficients. -/
def map (G : TrigPoly E) (S : E →L[ℝ] E) : TrigPoly E :=
  ⟨G.m, G.freq, fun j ↦ S (G.cosCoef j), fun j ↦ S (G.sinCoef j)⟩

/-- Mapping the coefficients by `S` applies `S` to the values. -/
theorem eval_map (G : TrigPoly E) (S : E →L[ℝ] E) (x : E) :
    (G.map S).eval x = S (G.eval x) := by
  simp only [eval, map, map_sum, map_add, map_smul]
  rfl

/-- The Gaussian weight `exp (-‖tⱼ‖² / 2)` of the `j`-th frequency. -/
noncomputable def wt (G : TrigPoly E) (j : Fin G.m) : ℝ := Real.exp (-(‖G.freq j‖ ^ 2 / 2))

omit [InnerProductSpace ℝ E] in
/-- The Gaussian weights are positive. -/
theorem wt_pos (G : TrigPoly E) (j : Fin G.m) : 0 < G.wt j := Real.exp_pos _

/-- The `L²(γ)` pairing of two trigonometric polynomials, in closed form. -/
noncomputable def inner2 (ψ G : TrigPoly E) : ℝ :=
  ∑ l, ∑ j, ψ.wt l * G.wt j *
    (⟪ψ.cosCoef l, G.cosCoef j⟫ * Real.cosh ⟪ψ.freq l, G.freq j⟫ +
      ⟪ψ.sinCoef l, G.sinCoef j⟫ * Real.sinh ⟪ψ.freq l, G.freq j⟫)

omit [InnerProductSpace ℝ E] in
/-- `exp (-(‖s‖² + ‖t‖²) / 2) = exp (-‖s‖² / 2) exp (-‖t‖² / 2)`. -/
theorem exp_neg_sum_sq (s t : E) :
    Real.exp (-((‖s‖ ^ 2 + ‖t‖ ^ 2) / 2)) =
      Real.exp (-(‖s‖ ^ 2 / 2)) * Real.exp (-(‖t‖ ^ 2 / 2)) := by
  rw [← Real.exp_add]; ring_nf

/-- The Mehler average of a trigonometric polynomial: frequencies scaled by `ρ`, coefficients
scaled by `exp (-(1 - ρ²) ‖tⱼ‖² / 2)`. -/
noncomputable def mehler (G : TrigPoly E) (ρ : ℝ) : TrigPoly E :=
  ⟨G.m, fun j ↦ ρ • G.freq j,
    fun j ↦ Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.cosCoef j,
    fun j ↦ Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.sinCoef j⟩

/-- The closed form of the pairing of `ψ` with the Mehler average of `G`, extended to complex
`z`: `∑ wₗ wⱼ (⟪αₗ, aⱼ⟫ cosh (z ⟪sₗ, tⱼ⟫) + ⟪βₗ, bⱼ⟫ sinh (z ⟪sₗ, tⱼ⟫))`. -/
noncomputable def pair (ψ G : TrigPoly E) (z : ℂ) : ℂ :=
  ∑ l, ∑ j, ((ψ.wt l * G.wt j : ℝ) : ℂ) *
    ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) * Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) +
      (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) * Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫))

/-- At real `ρ ∈ [-1, 1]`, `pair ψ G ρ` is the pairing of `ψ` with the Mehler average of `G`. -/
theorem pair_ofReal (ψ G : TrigPoly E) (ρ : ℝ) :
    pair ψ G ρ = (inner2 ψ (G.mehler ρ) : ℂ) := by
  rw [inner2, Complex.ofReal_sum]
  unfold pair
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (G.mehler ρ).wt j = Real.exp (-(ρ ^ 2 * ‖G.freq j‖ ^ 2 / 2)) := by
    change Real.exp (-(‖ρ • G.freq j‖ ^ 2 / 2)) = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : (G.mehler ρ).cosCoef j =
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.cosCoef j := rfl
  have h3 : (G.mehler ρ).sinCoef j =
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.sinCoef j := rfl
  have h4 : (G.mehler ρ).freq j = ρ • G.freq j := rfl
  have hw : Real.exp (-(ρ ^ 2 * ‖G.freq j‖ ^ 2 / 2)) *
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) = G.wt j := by
    rw [wt, ← Real.exp_add]; ring_nf
  have key : ψ.wt l * (G.mehler ρ).wt j *
      (⟪ψ.cosCoef l, (G.mehler ρ).cosCoef j⟫ * Real.cosh ⟪ψ.freq l, (G.mehler ρ).freq j⟫ +
        ⟪ψ.sinCoef l, (G.mehler ρ).sinCoef j⟫ * Real.sinh ⟪ψ.freq l, (G.mehler ρ).freq j⟫) =
      ψ.wt l * G.wt j * (⟪ψ.cosCoef l, G.cosCoef j⟫ * Real.cosh (ρ * ⟪ψ.freq l, G.freq j⟫) +
        ⟪ψ.sinCoef l, G.sinCoef j⟫ * Real.sinh (ρ * ⟪ψ.freq l, G.freq j⟫)) := by
    rw [h1, h2, h3, h4, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (ψ.wt l * (⟪ψ.cosCoef l, G.cosCoef j⟫ *
      Real.cosh (ρ * ⟪ψ.freq l, G.freq j⟫) + ⟪ψ.sinCoef l, G.sinCoef j⟫ *
        Real.sinh (ρ * ⟪ψ.freq l, G.freq j⟫))) * hw
  rw [key]
  push_cast
  ring

/-- `pair` only depends on the coefficients through their inner products. -/
theorem pair_map (ψ G : TrigPoly E) (S' S : E →L[ℝ] E) (hS : ∀ u v, ⟪S' u, S v⟫ = ⟪u, v⟫)
    (z : ℂ) : pair (ψ.map S') (G.map S) z = pair ψ G z := by
  simp only [pair, map, wt, hS]
  rfl

/-- `pair` is conjugation-equivariant. -/
theorem pair_conj (ψ G : TrigPoly E) (z : ℂ) :
    pair ψ G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pair ψ G z) := by
  simp only [pair, map_sum, map_mul, map_add, Complex.conj_ofReal, ← Complex.cosh_conj,
    ← Complex.sinh_conj]

/-- The derivative of `pair`. -/
theorem hasDerivAt_pair (ψ G : TrigPoly E) (z : ℂ) :
    HasDerivAt (pair ψ G) (∑ l, ∑ j, ((ψ.wt l * G.wt j : ℝ) : ℂ) *
      ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) *
          (Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫) * ⟪ψ.freq l, G.freq j⟫) +
        (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) *
          (Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) * ⟪ψ.freq l, G.freq j⟫))) z := by
  unfold pair
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasDerivAt (fun w : ℂ ↦ w * (⟪ψ.freq l, G.freq j⟫ : ℂ)) ⟪ψ.freq l, G.freq j⟫ z := by
    simpa using (hasDerivAt_id z).mul_const (⟪ψ.freq l, G.freq j⟫ : ℂ)
  exact ((hlin.ccosh.const_mul _).add (hlin.csinh.const_mul _)).const_mul _

/-- `pair ψ G` is entire. -/
theorem differentiable_pair (ψ G : TrigPoly E) : Differentiable ℂ (pair ψ G) :=
  fun z ↦ (hasDerivAt_pair ψ G z).differentiableAt

/-- The derivative of `pair ψ G` at `0` in closed form. -/
theorem deriv_pair_zero (ψ G : TrigPoly E) :
    deriv (pair ψ G) 0 = ((∑ l, ∑ j, ψ.wt l * G.wt j *
      (⟪ψ.sinCoef l, G.sinCoef j⟫ * ⟪ψ.freq l, G.freq j⟫) : ℝ) : ℂ) := by
  rw [(hasDerivAt_pair ψ G 0).deriv]
  push_cast
  simp

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A trigonometric polynomial is integrable against the standard Gaussian measure. -/
theorem integrable_eval (G : TrigPoly E) : Integrable G.eval (stdGaussian E) :=
  integrable_stdGaussian_of_bounded G.continuous_eval _ G.norm_eval_le

/-- `∫ ⟪ψ x, G x⟫ dγ(x) = inner2 ψ G`. -/
theorem integral_inner_eval (ψ G : TrigPoly E) :
    ∫ x, ⟪ψ.eval x, G.eval x⟫ ∂(stdGaussian E) = inner2 ψ G := by
  have hexp : ∀ x, ⟪ψ.eval x, G.eval x⟫ = ∑ l, ∑ j,
      (Real.cos ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.cosCoef j⟫ +
        Real.cos ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.sinCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.cosCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.sinCoef j⟫) := by
    intro x
    simp only [eval]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hcc := integrable_trig_mul_trig (E := E) Real.continuous_cos Real.continuous_cos
    abs_cos_le_one' abs_cos_le_one'
  have hcs := integrable_trig_mul_trig (E := E) Real.continuous_cos Real.continuous_sin
    abs_cos_le_one' abs_sin_le_one'
  have hsc := integrable_trig_mul_trig (E := E) Real.continuous_sin Real.continuous_cos
    abs_sin_le_one' abs_cos_le_one'
  have hss := integrable_trig_mul_trig (E := E) Real.continuous_sin Real.continuous_sin
    abs_sin_le_one' abs_sin_le_one'
  have hterm : ∀ l j, Integrable (fun x : E ↦
      Real.cos ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.cosCoef j⟫ +
        Real.cos ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.sinCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.cosCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.sinCoef j⟫)
      (stdGaussian E) := fun l j ↦
    (((hcc _ _ _).fun_add (hcs _ _ _)).fun_add (hsc _ _ _)).fun_add (hss _ _ _)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ hterm l j]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm l j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (((hcc _ _ _).fun_add (hcs _ _ _)).fun_add (hsc _ _ _)) (hss _ _ _),
    integral_add ((hcc _ _ _).fun_add (hcs _ _ _)) (hsc _ _ _),
    integral_add (hcc _ _ _) (hcs _ _ _), integral_mul_const, integral_mul_const,
    integral_mul_const, integral_mul_const, integral_cos_mul_cos_stdGaussian,
    integral_cos_mul_sin_stdGaussian, integral_sin_mul_cos_stdGaussian,
    integral_sin_mul_sin_stdGaussian, exp_neg_sum_sq, wt, wt]
  ring

/-- **Mehler's formula** for trigonometric polynomials: for `ρ² + σ² = 1`,
`∫ G (ρ x + σ y) dγ(y) = (G.mehler ρ).eval x`. -/
theorem integral_eval_rotation (G : TrigPoly E) {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (x : E) :
    ∫ y, G.eval (ρ • x + σ • y) ∂(stdGaussian E) = (G.mehler ρ).eval x := by
  have hexp : ∀ y, G.eval (ρ • x + σ • y) = ∑ j,
      (Real.cos ⟪y, σ • G.freq j⟫ • (Real.cos ⟪x, ρ • G.freq j⟫ • G.cosCoef j +
          Real.sin ⟪x, ρ • G.freq j⟫ • G.sinCoef j) +
        Real.sin ⟪y, σ • G.freq j⟫ • (Real.cos ⟪x, ρ • G.freq j⟫ • G.sinCoef j -
          Real.sin ⟪x, ρ • G.freq j⟫ • G.cosCoef j)) := by
    intro y
    simp only [eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪ρ • x + σ • y, G.freq j⟫ = ⟪x, ρ • G.freq j⟫ + ⟪y, σ • G.freq j⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right]
    rw [h1, Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_sub, smul_smul, sub_smul, add_smul]
    have e1 : Real.cos ⟪y, σ • G.freq j⟫ * Real.cos ⟪x, ρ • G.freq j⟫ =
      Real.cos ⟪x, ρ • G.freq j⟫ * Real.cos ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e2 : Real.cos ⟪y, σ • G.freq j⟫ * Real.sin ⟪x, ρ • G.freq j⟫ =
      Real.sin ⟪x, ρ • G.freq j⟫ * Real.cos ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e3 : Real.sin ⟪y, σ • G.freq j⟫ * Real.cos ⟪x, ρ • G.freq j⟫ =
      Real.cos ⟪x, ρ • G.freq j⟫ * Real.sin ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e4 : Real.sin ⟪y, σ • G.freq j⟫ * Real.sin ⟪x, ρ • G.freq j⟫ =
      Real.sin ⟪x, ρ • G.freq j⟫ * Real.sin ⟪y, σ • G.freq j⟫ := mul_comm _ _
    rw [e1, e2, e3, e4]
    abel
  simp_rw [hexp]
  have hc : ∀ (t : E) (v : E), Integrable (fun y : E ↦ Real.cos ⟪y, t⟫ • v) (stdGaussian E) :=
    fun t v ↦ (integrable_cos_inner_stdGaussian t).smul_const v
  have hs : ∀ (t : E) (v : E), Integrable (fun y : E ↦ Real.sin ⟪y, t⟫ • v) (stdGaussian E) :=
    fun t v ↦ (integrable_sin_inner_stdGaussian t).smul_const v
  rw [integral_finsetSum _ fun j _ ↦ (hc _ _).fun_add (hs _ _)]
  simp only [eval, mehler]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (hc _ _) (hs _ _), integral_smul_const, integral_smul_const,
    integral_cos_inner_stdGaussian, integral_sin_inner_stdGaussian, zero_smul, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, show σ ^ 2 = 1 - ρ ^ 2 by linarith,
    smul_add, smul_smul, smul_smul]
  module

end Measure

end TrigPoly

/-- Reordering a quadruple finite sum. -/
theorem sum_sum_sum_sum_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

section GaussProj

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coefficient `∫ ⟪y, eᵢ⟫ ⟪eₖ, F y⟫ dγ(y)` of the Gaussian projection of `F` in the
standard orthonormal basis `e`. -/
noncomputable def gaussCoef (F : E → E) (i k : Fin (finrank ℝ E)) : ℝ :=
  ∫ y, ⟪y, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E k, F y⟫ ∂(stdGaussian E)

/-- The **Gaussian projection** of `F : E → E`: the linear map
`x ↦ ∑ᵢₖ ⟪eᵢ, x⟫ (gaussCoef F i k) eₖ`, which equals `x ↦ ∫ ⟪y, x⟫ F y dγ(y)` when this
integral exists. -/
noncomputable def gaussProj (F : E → E) : E →L[ℝ] E :=
  ∑ i, ∑ k, gaussCoef F i k •
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight (stdOrthonormalBasis ℝ E k)

/-- The bilinear form `∑ᵢₖ gaussCoef ψ i k * gaussCoef F i k`, which equals
`∫ ⟪ψ x, gaussProj F x⟫ dγ(x)`. -/
noncomputable def gaussPair (ψ F : E → E) : ℝ :=
  ∑ i, ∑ k, gaussCoef ψ i k * gaussCoef F i k

omit [BorelSpace E] in
/-- The Gaussian projection in coordinates of the standard orthonormal basis. -/
theorem gaussProj_apply (F : E → E) (x : E) :
    gaussProj F x = ∑ i, ∑ k, (gaussCoef F i k * ⟪stdOrthonormalBasis ℝ E i, x⟫) •
      stdOrthonormalBasis ℝ E k := by
  simp [gaussProj, smul_smul]

/-- The coefficients of the Gaussian projection of a trigonometric polynomial. -/
theorem gaussCoef_eval (G : TrigPoly E) (i k : Fin (finrank ℝ E)) :
    gaussCoef G.eval i k = ∑ j, G.wt j * ⟪G.freq j, stdOrthonormalBasis ℝ E i⟫ *
      ⟪stdOrthonormalBasis ℝ E k, G.sinCoef j⟫ := by
  unfold gaussCoef
  set b := stdOrthonormalBasis ℝ E
  have hexp : ∀ y, ⟪y, b i⟫ * ⟪b k, G.eval y⟫ = ∑ j,
      (Real.cos ⟪y, G.freq j⟫ * ⟪y, b i⟫ * ⟪b k, G.cosCoef j⟫ +
        Real.sin ⟪y, G.freq j⟫ * ⟪y, b i⟫ * ⟪b k, G.sinCoef j⟫) := by
    intro y
    rw [TrigPoly.eval, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hc := integrable_trig_mul_inner (E := E) Real.continuous_cos abs_cos_le_one'
  have hs := integrable_trig_mul_inner (E := E) Real.continuous_sin abs_sin_le_one'
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ (hc _ _ _).fun_add (hs _ _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (hc _ _ _) (hs _ _ _), integral_mul_const, integral_mul_const,
    integral_cos_inner_mul_inner_stdGaussian, integral_sin_inner_mul_inner_stdGaussian,
    TrigPoly.wt]
  ring

/-- `gaussPair` of two trigonometric polynomials in closed form. -/
theorem gaussPair_eval (ψ G : TrigPoly E) :
    gaussPair ψ.eval G.eval = ∑ l, ∑ j, ψ.wt l * G.wt j *
      (⟪ψ.sinCoef l, G.sinCoef j⟫ * ⟪ψ.freq l, G.freq j⟫) := by
  set b := stdOrthonormalBasis ℝ E
  unfold gaussPair
  simp_rw [gaussCoef_eval, Finset.sum_mul_sum]
  rw [sum_sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∑ i, ⟪ψ.freq l, b i⟫ * ⟪G.freq j, b i⟫ = ⟪ψ.freq l, G.freq j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (G.freq j)]
  have h2 : ∑ k, ⟪b k, ψ.sinCoef l⟫ * ⟪b k, G.sinCoef j⟫ = ⟪ψ.sinCoef l, G.sinCoef j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b k) (ψ.sinCoef l)]
  calc ∑ i, ∑ k, ψ.wt l * ⟪ψ.freq l, b i⟫ * ⟪b k, ψ.sinCoef l⟫ *
          (G.wt j * ⟪G.freq j, b i⟫ * ⟪b k, G.sinCoef j⟫)
      = ψ.wt l * G.wt j * ((∑ i, ⟪ψ.freq l, b i⟫ * ⟪G.freq j, b i⟫) *
          (∑ k, ⟪b k, ψ.sinCoef l⟫ * ⟪b k, G.sinCoef j⟫)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [h1, h2]; ring

/-- The derivative of `pair ψ G` at `0` is `gaussPair ψ G`. -/
theorem deriv_pair_zero_eq_gaussPair (ψ G : TrigPoly E) :
    deriv (TrigPoly.pair ψ G) 0 = (gaussPair ψ.eval G.eval : ℂ) := by
  rw [TrigPoly.deriv_pair_zero, gaussPair_eval]

end GaussProj

end MathlibExt.ConvexBody
