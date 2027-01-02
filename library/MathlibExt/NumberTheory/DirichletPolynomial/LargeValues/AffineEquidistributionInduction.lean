/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.AffineEquidistributionSmoothing

/-!
# Equidistribution over affine transformations from the iterative bound

This file deduces Proposition 9.1 of [Guth and Maynard, *New large value estimates for Dirichlet
polynomials*][guth2024largevalues] from Lemma 9.2 by downward induction on the exponent of the loss.
Write $P(\delta)$ for the statement of Proposition 9.1 with loss $T^{\delta}$.

* $P(3)$ holds by the trivial bound $\int \Sigma_f^2 \le 576 M^6 \int f^2$, since
  $\int f^2 \le S \int f$ and $S \ll T^{\theta + 2} \int f$.
* $P(3\delta/2)$ and Lemma 9.2 with exponent $\delta/16$ give $P(\delta)$ for $0 < \delta \le 2$:
  for large $T$ the smoothing $\tilde f$ again satisfies the hypotheses, with support in
  $[1/(2c), 2c]$ and with Fourier decay without any loss (for $|\xi| > T$ the factor
  $\hat\beta(T^{\delta/16 - 1}\xi)$ gains arbitrary powers of $T$, and the maximum of
  $\tilde f$ is at least $S/T^{O(1)}$), while $\int \tilde f \le 4 T^{\delta/16} \int f$ and
  $\int \tilde f^2 \le 16 T^{\delta/8} \int f^2$; for bounded $T$ the trivial bound suffices.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

-- The statement of Proposition 9.1 for a fixed exponent `δ` of the loss.
private def EquiAt (δ : ℝ) : Prop :=
  ∀ c ≥ (1 : ℝ), ∃ θ > (0 : ℝ), ∀ A : ℕ → ℝ, ∃ C : ℝ, ∀ (T S : ℝ) (M : ℕ) (f : ℝ → ℝ),
    AffineHyp c θ A T S f → 1 ≤ M → ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → M₃ ≤ M →
      affineIntegral f M₁ M₂ M₃ ≤
        C * T ^ δ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2)

namespace AffineHyp

variable {c θ T S : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}

-- A larger loss exponent and nonnegative constants preserve the hypotheses.
private theorem abs_mono (h : AffineHyp c θ A T S f) {θ₂ : ℝ} (hθ : θ ≤ θ₂) :
    AffineHyp c θ₂ (fun j => |A j|) T S f where
  one_le := h.one_le
  cont := h.cont
  nonneg := h.nonneg
  supp := h.supp
  le_sup := h.le_sup
  attain := h.attain
  decay j ξ := by
    refine (h.decay j ξ).trans ?_
    have hT0 : 0 < T := by linarith [h.one_le]
    have hS := h.sup_nonneg
    have h1 : T ^ θ ≤ T ^ θ₂ := Real.rpow_le_rpow_of_exponent_le h.one_le hθ
    have h2 : 0 ≤ T ^ θ := (Real.rpow_pos_of_pos hT0 θ).le
    have h3 : 0 ≤ T ^ j := pow_nonneg hT0.le j
    calc A j * T ^ θ * T ^ j * S ≤ |A j| * T ^ θ * T ^ j * S := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) h2) h3) hS
      _ ≤ |A j| * T ^ θ₂ * T ^ j * S := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h3) hS

-- The trivial bound in the form `∫ Σ_f² ≤ 1152 (K + 1) T^θ T² M⁶ (∫ f)²`.
private theorem affineIntegral_le_mass (h : AffineHyp c θ A T S f) (hθ : 0 ≤ θ) {M : ℕ}
    (hM : 1 ≤ M) {M₁ M₂ M₃ : ℕ} (h₁ : M₁ ≤ M) (h₂ : M₂ ≤ M) (h₃ : M₃ ≤ M) :
    affineIntegral f M₁ M₂ M₃ ≤ 1152 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ θ * T ^ 2 *
      ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by
  have hJ := h.affineIntegral_le_trivial hM h₁ h₂ h₃
  have hsq := h.integral_sq_le
  have hS := h.sup_le_mul_integral hθ
  have hI := h.integral_nonneg
  have hM6 : (0 : ℝ) ≤ (M : ℝ) ^ 6 := by positivity
  calc affineIntegral f M₁ M₂ M₃ ≤ 576 * (M : ℝ) ^ 6 * ∫ u, f u ^ 2 := hJ
    _ ≤ 576 * (M : ℝ) ^ 6 * (S * ∫ u, f u) := by gcongr
    _ ≤ 576 * (M : ℝ) ^ 6 * ((2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ θ * T ^ 2 *
          ∫ u, f u) * ∫ u, f u) := by gcongr
    _ = 1152 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ θ * T ^ 2 *
          ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2) := by ring

-- The maximum of `f` is controlled by the smoothing at the maximum point:
-- `S ≤ 2 (K + 1) T^θ T f̃(u₀)`.
private theorem S_le_smoothing (h : AffineHyp c θ A T S f) (hθ : 0 ≤ θ) {δ₀ : ℝ}
    (hδ₀ : 0 ≤ δ₀) {u₀ : ℝ} (hu₀ : f u₀ = S) :
    S ≤ 2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ θ * T * scaleSmoothing f T δ₀ u₀ := by
  have hT : 0 < T := by linarith [h.one_le]
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hTθ : 1 ≤ T ^ θ := Real.one_le_rpow h.one_le hθ
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ h.one_le
  set Λ := (K + 1) * T ^ θ * T ^ 2 with hΛ
  have hΛpos : 0 < Λ := by positivity
  have hKΛ : K * T ^ θ * T ^ 2 ≤ Λ := by
    rw [hΛ]
    have : 0 ≤ T ^ θ * T ^ 2 := by positivity
    nlinarith
  set r := 1 / (2 * Λ) with hr
  have hr0 : 0 < r := by positivity
  have hS := h.sup_nonneg
  have hlow : ∀ u ∈ Set.Icc (u₀ - r) (u₀ + r), S / 2 ≤ f u := by
    intro u hu
    have hl := h.lipschitz u u₀
    have hur : |u - u₀| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hu₀] at hl
    have h1 : K * T ^ θ * T ^ 2 * S * |u - u₀| ≤ Λ * S * r :=
      calc K * T ^ θ * T ^ 2 * S * |u - u₀| ≤ Λ * S * |u - u₀| := by gcongr
        _ ≤ Λ * S * r := by gcongr
    have h2 : Λ * S * r = S / 2 := by
      rw [hr]
      field_simp
    have := (abs_le.mp hl).1
    linarith
  -- `r ≤ T^(δ₀ - 1)`
  have hrT : r ≤ T ^ (δ₀ - 1) := by
    have e : T ^ (δ₀ - 1) = T ^ δ₀ / T := Real.rpow_sub_one hT.ne' δ₀
    have h1 : 1 ≤ T ^ δ₀ := Real.one_le_rpow h.one_le hδ₀
    rw [e, hr, div_le_div_iff₀ (by positivity) hT]
    have : T ≤ 2 * Λ := by
      rw [hΛ]
      have : T ≤ T ^ 2 := by nlinarith [h.one_le]
      have : 1 ≤ (K + 1) * T ^ θ := one_le_mul_of_one_le_of_one_le (by linarith) hTθ
      nlinarith
    nlinarith
  have hset := setIntegral_ge_of_const_le (μ := volume) measurableSet_Icc (by simp) hlow
    h.integrable.integrableOn
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hset
  have hsub : ∫ u in Set.Icc (u₀ - r) (u₀ + r), f u ≤
      ∫ u in Set.Icc (u₀ - T ^ (δ₀ - 1)) (u₀ + T ^ (δ₀ - 1)), f u :=
    setIntegral_mono_set h.integrable.integrableOn
      (Eventually.of_forall fun u => h.nonneg u)
      (Eventually.of_forall (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have hle := h.le_scaleSmoothing δ₀ u₀
  have e : S = 2 * (K + 1) * T ^ θ * T * (T * ((u₀ + r - (u₀ - r)) * (S / 2))) := by
    rw [hr, hΛ]
    field_simp
    ring
  calc S = 2 * (K + 1) * T ^ θ * T * (T * ((u₀ + r - (u₀ - r)) * (S / 2))) := e
    _ ≤ 2 * (K + 1) * T ^ θ * T * scaleSmoothing f T δ₀ u₀ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left (hset.trans hsub) hT.le).trans hle

end AffineHyp

/-! ### Base case and monotonicity -/

private theorem equiAt_three : EquiAt 3 := by
  intro c _
  refine ⟨1, one_pos, fun A => ⟨1152 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1),
    fun T S M f h hM M₁ M₂ M₃ h₁ h₂ h₃ => ?_⟩⟩
  have hT : 0 < T := by linarith [h.one_le]
  refine (h.affineIntegral_le_mass zero_le_one hM h₁ h₂ h₃).trans ?_
  have e : T ^ (3 : ℝ) = T ^ (1 : ℝ) * T ^ 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
    ring
  rw [e]
  have hY : 0 ≤ (M : ℝ) ^ 4 * ∫ u, f u ^ 2 :=
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
  have hpos : 0 ≤ 1152 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * T ^ (1 : ℝ) * T ^ 2 := by
    rw [Real.rpow_one]
    positivity
  nlinarith

private theorem equiAt_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hP : EquiAt δ₁) : EquiAt δ₂ := by
  intro c hc
  obtain ⟨θ, hθ, hA⟩ := hP c hc
  refine ⟨θ, hθ, fun A => ?_⟩
  obtain ⟨C, hC⟩ := hA A
  refine ⟨max C 0, fun T S M f h hM M₁ M₂ M₃ h₁ h₂ h₃ =>
    (hC T S M f h hM M₁ M₂ M₃ h₁ h₂ h₃).trans ?_⟩
  have hT : 0 < T := by linarith [h.one_le]
  have hX : 0 ≤ (M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2 :=
    add_nonneg (by positivity)
      (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun u => sq_nonneg _))
  have h1 : T ^ δ₁ ≤ T ^ δ₂ := Real.rpow_le_rpow_of_exponent_le h.one_le hδ
  have h2 : 0 ≤ T ^ δ₁ := (Real.rpow_pos_of_pos hT _).le
  calc C * T ^ δ₁ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2)
      ≤ max C 0 * T ^ δ₁ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h2) hX
    _ ≤ max C 0 * T ^ δ₂ * ((M : ℝ) ^ 6 * (∫ u, f u) ^ 2 + (M : ℝ) ^ 4 * ∫ u, f u ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) hX


/-! ### The smoothing satisfies the hypotheses again -/

-- Decay constants of the Fourier transform of the bump.
private def bumpConst (k : ℕ) : ℝ := Classical.choose (exists_fourier_symBump_decay k)

private theorem bumpConst_nonneg (k : ℕ) : 0 ≤ bumpConst k :=
  (Classical.choose_spec (exists_fourier_symBump_decay k)).1

private theorem bumpConst_spec (k : ℕ) (y : ℝ) :
    (1 + |y|) ^ k * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖ ≤ bumpConst k :=
  (Classical.choose_spec (exists_fourier_symBump_decay k)).2 y

-- The decay constants of the smoothing.
private def smoothConst (A : ℕ → ℝ) (c δ₀ : ℝ) (j : ℕ) : ℝ :=
  2 * c + 2 * (2 * π ^ 2 * (|A 1| + |A 3|) + 1) * c * bumpConst (j + ⌈2 / δ₀⌉₊ + 1)

private theorem smoothing_hyp {c θ T S δ₀ θ' : ℝ} {A : ℕ → ℝ} {f : ℝ → ℝ}
    (h : AffineHyp c θ A T S f) (hc : 1 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ₀ : 0 < δ₀)
    (hθ' : 0 ≤ θ') (hTs : T ^ (δ₀ - 1) ≤ (4 * c)⁻¹) :
    ∃ S', AffineHyp (2 * c) θ' (smoothConst A c δ₀) T S' (scaleSmoothing f T δ₀) := by
  have hT : 0 < T := by linarith [h.one_le]
  set g := scaleSmoothing f T δ₀ with hg
  have hgc : Continuous g := h.continuous_scaleSmoothing δ₀
  have hgnn : ∀ u, 0 ≤ g u := h.scaleSmoothing_nonneg δ₀
  have hc0 : 0 < c := by linarith
  have hgsupp : ∀ u, g u ≠ 0 → u ∈ Set.Icc (2 * c)⁻¹ (2 * c) := by
    intro u hu
    have hm := h.scaleSmoothing_supp δ₀ u hu
    have h2 : 2 * T ^ (δ₀ - 1) ≤ (2 * c)⁻¹ := by
      have : (2 * c)⁻¹ = 2 * (4 * c)⁻¹ := by field_simp; ring
      rw [this]
      linarith
    have h3 : c⁻¹ = 2 * (2 * c)⁻¹ := by field_simp
    have h4 : (2 * c)⁻¹ ≤ c := by
      rw [inv_le_comm₀ (by positivity) hc0]
      calc c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
        _ ≤ 2 * c := by linarith
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hgcs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := (2 * c)⁻¹) (b := 2 * c)) fun u hu =>
      by_contra fun h' => hu (hgsupp u h')
  obtain ⟨u₁, hu₁⟩ := hgc.exists_forall_ge_of_hasCompactSupport hgcs
  refine ⟨g u₁, ?_⟩
  set S' := g u₁ with hS'
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hS'0 : 0 ≤ S' := hgnn u₁
  -- `∫ g ≤ 2 c S'`
  have hgint : Integrable g := hgc.integrable_of_hasCompactSupport hgcs
  have hint : ∫ u, g u ≤ 2 * c * S' := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (2 * c)⁻¹ (2 * c))
      fun u hu => by_contra fun h' => hu (hgsupp u h')]
    refine (setIntegral_mono_on hgint.integrableOn (integrableOn_const (by simp))
      measurableSet_Icc fun u _ => hu₁ u).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    have : (0 : ℝ) ≤ (2 * c)⁻¹ := by positivity
    rw [ENNReal.toReal_ofReal
      (by nlinarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 2 * c)])]
    nlinarith
  have hFg : ∀ ξ, ‖𝓕 (fun u : ℝ => (g u : ℂ)) ξ‖ ≤ 2 * c * S' := by
    intro ξ
    refine ((VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans_eq ?_).trans
      hint
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [abs_of_nonneg (hgnn u)]
  -- the maximum of `f` against that of `g`
  obtain ⟨u₀, hu₀⟩ := h.attain
  have hSS' : S ≤ 2 * (K + 1) * T ^ 2 * S' := by
    have h1 := h.S_le_smoothing hθ0 hδ₀.le hu₀
    have h2 : T ^ θ ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le h.one_le hθ1
    calc S ≤ 2 * (K + 1) * T ^ θ * T * g u₀ := h1
      _ ≤ 2 * (K + 1) * T * T * g u₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity)) hT.le) (hgnn u₀)
      _ ≤ 2 * (K + 1) * T * T * S' := mul_le_mul_of_nonneg_left (hu₁ u₀) (by positivity)
      _ = 2 * (K + 1) * T ^ 2 * S' := by ring
  refine ⟨h.one_le, hgc, hgnn, hgsupp, hu₁, ⟨u₁, rfl⟩, fun j ξ => ?_⟩
  set m := ⌈2 / δ₀⌉₊ with hm
  set B := bumpConst (j + m + 1)
  have hB0 : 0 ≤ B := bumpConst_nonneg _
  have hconst : 2 * c ≤ smoothConst A c δ₀ j := by
    unfold smoothConst
    have : 0 ≤ 2 * (K + 1) * c * bumpConst (j + ⌈2 / δ₀⌉₊ + 1) := by
      have := bumpConst_nonneg (j + ⌈2 / δ₀⌉₊ + 1)
      positivity
    linarith
  have hconst' : 2 * (K + 1) * c * B ≤ smoothConst A c δ₀ j := by
    unfold smoothConst
    linarith
  have hTθ' : 1 ≤ T ^ θ' := Real.one_le_rpow h.one_le hθ'
  have hTj : 0 ≤ T ^ j := pow_nonneg hT.le j
  suffices H : |ξ| ^ j * ‖𝓕 (fun u : ℝ => (g u : ℂ)) ξ‖ ≤ smoothConst A c δ₀ j * T ^ j * S' by
    refine H.trans ?_
    have h0 : 0 ≤ smoothConst A c δ₀ j := by linarith
    calc smoothConst A c δ₀ j * T ^ j * S' = smoothConst A c δ₀ j * 1 * T ^ j * S' := by ring
      _ ≤ smoothConst A c δ₀ j * T ^ θ' * T ^ j * S' := by gcongr
  by_cases hξ : |ξ| ≤ T
  · calc |ξ| ^ j * ‖𝓕 (fun u : ℝ => (g u : ℂ)) ξ‖ ≤ T ^ j * (2 * c * S') :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hξ j) (hFg ξ) (norm_nonneg _) hTj
      _ ≤ smoothConst A c δ₀ j * T ^ j * S' := by
          have := mul_le_mul_of_nonneg_right hconst (mul_nonneg hTj hS'0)
          linarith
  · push Not at hξ
    have hTd : 0 < T ^ δ₀ := Real.rpow_pos_of_pos hT δ₀
    have hTd1 : 1 ≤ T ^ δ₀ := Real.one_le_rpow h.one_le hδ₀.le
    have hξ0 : 0 < |ξ| := hT.trans hξ
    set y := T ^ δ₀ * ξ / T with hy
    have hyabs : |y| = T ^ δ₀ * |ξ| / T := by
      rw [hy, abs_div, abs_mul, abs_of_pos hTd, abs_of_pos hT]
    have hy1 : T ^ δ₀ ≤ |y| := by
      rw [hyabs, le_div_iff₀ hT]
      exact mul_le_mul_of_nonneg_left hξ.le hTd.le
    have hy0 : 0 < |y| := hTd.trans_le hy1
    have hyξ : |ξ| ≤ T * |y| := by
      rw [hyabs]
      field_simp
      nlinarith
    -- `T^δ₀ (T^δ₀)^m ≥ T^δ₀ T²`
    have hm2 : T ^ 2 ≤ (T ^ δ₀) ^ m := by
      rw [← Real.rpow_natCast (T ^ δ₀) m, ← Real.rpow_mul hT.le]
      have : (2 : ℝ) ≤ δ₀ * m := by
        have := Nat.le_ceil (2 / δ₀)
        rw [div_le_iff₀ hδ₀] at this
        linarith
      calc T ^ 2 = T ^ (2 : ℝ) := by norm_num
        _ ≤ T ^ (δ₀ * m) := Real.rpow_le_rpow_of_exponent_le h.one_le this
    have hyk : |ξ| ^ j * T ^ δ₀ * T ^ 2 ≤ T ^ j * |y| ^ (j + m + 1) := by
      have e : T ^ j * |y| ^ (j + m + 1) = (T * |y|) ^ j * (|y| * |y| ^ m) := by ring
      rw [e, mul_assoc]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hyξ j) ?_ (by positivity)
        (by positivity)
      exact mul_le_mul hy1 (hm2.trans (pow_le_pow_left₀ hTd.le hy1 m)) (by positivity)
        hy0.le
    have hβ : ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖ ≤ B / |y| ^ (j + m + 1) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine le_trans ?_ (bumpConst_spec (j + m + 1) y)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0.le (by linarith) _)
        (norm_nonneg _)
    have hf : ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ ≤ 2 * (K + 1) * c * T ^ 2 * S' := by
      refine (h.norm_fourier_le ξ).trans ((h.integral_le hc).trans ?_)
      calc c * S ≤ c * (2 * (K + 1) * T ^ 2 * S') := mul_le_mul_of_nonneg_left hSS' hc0.le
        _ = 2 * (K + 1) * c * T ^ 2 * S' := by ring
    rw [h.norm_fourier_scaleSmoothing δ₀ ξ]
    have hkey : |ξ| ^ j * (T ^ δ₀ * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖) ≤
        B * T ^ j / T ^ 2 := by
      calc |ξ| ^ j * (T ^ δ₀ * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖)
          ≤ |ξ| ^ j * (T ^ δ₀ * (B / |y| ^ (j + m + 1))) := by gcongr
        _ = B * (|ξ| ^ j * T ^ δ₀) / |y| ^ (j + m + 1) := by ring
        _ ≤ B * T ^ j / T ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left hyk hB0
            nlinarith
    calc |ξ| ^ j * (T ^ δ₀ * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖ *
          ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖)
        = |ξ| ^ j * (T ^ δ₀ * ‖𝓕 (fun x : ℝ => (symBump x : ℂ)) y‖) *
            ‖𝓕 (fun u : ℝ => (f u : ℂ)) ξ‖ := by ring
      _ ≤ B * T ^ j / T ^ 2 * (2 * (K + 1) * c * T ^ 2 * S') :=
          mul_le_mul hkey hf (norm_nonneg _) (by positivity)
      _ = 2 * (K + 1) * c * B * T ^ j * S' := by field_simp
      _ ≤ smoothConst A c δ₀ j * T ^ j * S' := by gcongr



/-! ### The induction step and the conclusion -/

-- The bound for the smoothed integrals in the induction step.
private theorem kv_algebra {N M a Ig Ig2 If If2 : ℝ} (hN : 1 ≤ N)
    (hg : Ig ^ 2 ≤ 16 * a ^ 2 * If ^ 2) (hg2 : Ig2 ≤ 16 * a ^ 2 * If2) (hf2 : 0 ≤ If2) :
    (N * M) ^ 6 * Ig ^ 2 + (N * M) ^ 4 * Ig2 ≤
      16 * N ^ 6 * a ^ 2 * (M ^ 6 * If ^ 2 + M ^ 4 * If2) := by
  have hN6 : N ^ 4 ≤ N ^ 6 := pow_le_pow_right₀ hN (by norm_num)
  have e1 : (N * M) ^ 6 * Ig ^ 2 ≤ (N * M) ^ 6 * (16 * a ^ 2 * If ^ 2) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have e2 : (N * M) ^ 4 * Ig2 ≤ N ^ 6 * M ^ 4 * (16 * a ^ 2 * If2) := by
    calc (N * M) ^ 4 * Ig2 ≤ (N * M) ^ 4 * (16 * a ^ 2 * If2) :=
          mul_le_mul_of_nonneg_left hg2 (by positivity)
      _ = N ^ 4 * (M ^ 4 * (16 * a ^ 2 * If2)) := by ring
      _ ≤ N ^ 6 * (M ^ 4 * (16 * a ^ 2 * If2)) :=
          mul_le_mul_of_nonneg_right hN6 (by positivity)
      _ = N ^ 6 * M ^ 4 * (16 * a ^ 2 * If2) := by ring
  refine (add_le_add e1 e2).trans (le_of_eq ?_)
  ring

-- The final algebra of the induction step.
private theorem final_algebra {C₂ D a b X Y Kv J Tδ : ℝ} (hD0 : 0 ≤ D) (ha1 : 1 ≤ a)
    (hb1 : 1 ≤ b) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hKv0 : 0 ≤ Kv)
    (hKvle : Kv ≤ D * b ^ 2 * a ^ 2 * (X + Y)) (hab : a * a * b ≤ Tδ)
    (hJ : J ≤ C₂ * a * (X + Real.sqrt (Y * Kv))) :
    J ≤ max C₂ 0 * (2 + D) * Tδ * (X + Y) := by
  have hXY : 0 ≤ X + Y := add_nonneg hX0 hY0
  have hsqrtD : Real.sqrt D ≤ 1 + D := by
    calc Real.sqrt D ≤ Real.sqrt ((1 + D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + D := Real.sqrt_sq (by linarith)
  have hba : 0 ≤ b * a * (X + Y) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hXY
  have hsq : Real.sqrt (Y * Kv) ≤ (1 + D) * (b * a * (X + Y)) := by
    have h1 : Y * Kv ≤ D * (b * a * (X + Y)) ^ 2 := by
      calc Y * Kv ≤ (X + Y) * (D * b ^ 2 * a ^ 2 * (X + Y)) :=
            mul_le_mul (by linarith) hKvle hKv0 hXY
        _ = D * (b * a * (X + Y)) ^ 2 := by ring
    calc Real.sqrt (Y * Kv) ≤ Real.sqrt (D * (b * a * (X + Y)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt D * (b * a * (X + Y)) := by
          rw [Real.sqrt_mul hD0, Real.sqrt_sq hba]
      _ ≤ (1 + D) * (b * a * (X + Y)) := mul_le_mul_of_nonneg_right hsqrtD hba
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  have hfin : a * (X + (1 + D) * (b * a * (X + Y))) ≤ (2 + D) * (a * a * b) * (X + Y) := by
    have h1 : a * X ≤ a * a * b * (X + Y) := by
      calc a * X = a * X * 1 := by ring
        _ ≤ a * (X + Y) * (a * b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hab1
              (by norm_num) (mul_nonneg (by linarith) hXY)
        _ = a * a * b * (X + Y) := by ring
    calc a * (X + (1 + D) * (b * a * (X + Y))) = a * X + (1 + D) * (a * a * b * (X + Y)) := by
          ring
      _ ≤ a * a * b * (X + Y) + (1 + D) * (a * a * b * (X + Y)) := by linarith
      _ = (2 + D) * (a * a * b) * (X + Y) := by ring
  have hS0 : 0 ≤ Real.sqrt (Y * Kv) := Real.sqrt_nonneg _
  have hm0 : 0 ≤ max C₂ 0 := le_max_right _ _
  calc J ≤ C₂ * a * (X + Real.sqrt (Y * Kv)) := hJ
    _ ≤ max C₂ 0 * a * (X + Real.sqrt (Y * Kv)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by linarith)) (by linarith)
    _ ≤ max C₂ 0 * a * (X + (1 + D) * (b * a * (X + Y))) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hm0 (by linarith))
    _ = max C₂ 0 * (a * (X + (1 + D) * (b * a * (X + Y)))) := by ring
    _ ≤ max C₂ 0 * ((2 + D) * (a * a * b) * (X + Y)) := mul_le_mul_of_nonneg_left hfin hm0
    _ ≤ max C₂ 0 * ((2 + D) * Tδ * (X + Y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hab (by linarith)) hXY) hm0
    _ = max C₂ 0 * (2 + D) * Tδ * (X + Y) := by ring

private theorem equiAt_step (hI : AffineIteration) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hP : EquiAt (3 * δ / 2)) : EquiAt δ := by
  intro c hc
  set δ₀ := δ / 16 with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  have hδ₀1 : δ₀ < 1 := by linarith
  obtain ⟨θ₂, hθ₂, hI'⟩ := hI c hc δ₀ hδ₀
  obtain ⟨θ', hθ', hP'⟩ := hP (2 * c) (by linarith)
  refine ⟨min θ₂ 1, lt_min hθ₂ one_pos, fun A => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hI' (fun j => |A j|)
  obtain ⟨C', hC'⟩ := hP' (smoothConst A c δ₀)
  set K := 2 * π ^ 2 * (|A 1| + |A 3|) with hK
  set N := ⌈8 * c⌉₊ with hN
  set D := 16 * max C' 0 * (N : ℝ) ^ 6 with hD
  set T₀ := (4 * c) ^ (1 / (1 - δ₀)) with hT₀
  have hK0 : 0 ≤ K := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hT₀0 : 0 ≤ T₀ := by positivity
  refine ⟨max (max C₂ 0 * (2 + D)) (1152 * (K + 1) * T₀ ^ 3),
    fun T S M f h hM M₁ M₂ M₃ h₁ h₂ h₃ => ?_⟩
  have hT : 0 < T := by linarith [h.one_le]
  have hθ0 : 0 ≤ min θ₂ 1 := (lt_min hθ₂ one_pos).le
  have hθ1 : min θ₂ 1 ≤ 1 := min_le_right _ _
  set X := (M : ℝ) ^ 6 * (∫ u, f u) ^ 2 with hX
  set Y := (M : ℝ) ^ 4 * ∫ u, f u ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y :=
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
  have hTδ : 1 ≤ T ^ δ := Real.one_le_rpow h.one_le hδ.le
  have hXY : 0 ≤ X + Y := add_nonneg hX0 hY0
  by_cases hTT : T ≤ T₀
  · -- bounded `T`: the trivial bound
    have hJ := h.affineIntegral_le_mass hθ0 hM h₁ h₂ h₃
    have hTθ : T ^ min θ₂ 1 ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le h.one_le hθ1
    have hT3 : T ^ min θ₂ 1 * T ^ 2 ≤ T₀ ^ 3 := by
      calc T ^ min θ₂ 1 * T ^ 2 ≤ T * T ^ 2 := by gcongr
        _ = T ^ 3 := by ring
        _ ≤ T₀ ^ 3 := by gcongr
    calc affineIntegral f M₁ M₂ M₃
        ≤ 1152 * (K + 1) * T ^ min θ₂ 1 * T ^ 2 * X := hJ
      _ = 1152 * (K + 1) * (T ^ min θ₂ 1 * T ^ 2) * X := by ring
      _ ≤ 1152 * (K + 1) * T₀ ^ 3 * X := by gcongr
      _ ≤ max (max C₂ 0 * (2 + D)) (1152 * (K + 1) * T₀ ^ 3) * T ^ δ * (X + Y) := by
          have h1 : 1152 * (K + 1) * T₀ ^ 3 ≤
              max (max C₂ 0 * (2 + D)) (1152 * (K + 1) * T₀ ^ 3) := le_max_right _ _
          have h2 : 0 ≤ 1152 * (K + 1) * T₀ ^ 3 := by positivity
          calc 1152 * (K + 1) * T₀ ^ 3 * X ≤ 1152 * (K + 1) * T₀ ^ 3 * 1 * (X + Y) := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) h2
            _ ≤ max (max C₂ 0 * (2 + D)) (1152 * (K + 1) * T₀ ^ 3) * T ^ δ * (X + Y) := by
                gcongr
  · push Not at hTT
    -- for large `T` the smoothing has support in `[1/(2c), 2c]`
    have hTs : T ^ (δ₀ - 1) ≤ (4 * c)⁻¹ := by
      have h1 : 4 * c ≤ T ^ (1 - δ₀) := by
        have e : T₀ ^ (1 - δ₀) = 4 * c := by
          rw [hT₀, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
            Real.rpow_one]
        rw [← e]
        exact Real.rpow_le_rpow hT₀0 hTT.le (by linarith)
      rw [show δ₀ - 1 = -(1 - δ₀) by ring, Real.rpow_neg hT.le]
      exact inv_anti₀ (by positivity) h1
    obtain ⟨S', hg⟩ := smoothing_hyp h hc hθ0 hθ1 hδ₀ hθ'.le hTs
    set g := scaleSmoothing f T δ₀ with hgdef
    have hN1 : 1 ≤ N := by
      rw [hN, Nat.one_le_ceil_iff]
      linarith
    set M' := N * M with hM'def
    have hM' : 1 ≤ M' := by
      have := Nat.mul_le_mul hN1 hM
      simpa using this
    have hMM' : M ≤ M' := Nat.le_mul_of_pos_left M hN1
    set a := T ^ δ₀ with ha
    set b := T ^ (3 * δ / 4) with hb
    have ha1 : 1 ≤ a := Real.one_le_rpow h.one_le hδ₀.le
    have hb1 : 1 ≤ b := Real.one_le_rpow h.one_le (by positivity)
    have hb2 : T ^ (3 * δ / 2) = b ^ 2 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      norm_num
      ring_nf
    have hab : a * a * b ≤ T ^ δ := by
      rw [ha, hb, ← Real.rpow_add hT, ← Real.rpow_add hT]
      exact Real.rpow_le_rpow_of_exponent_le h.one_le (by rw [hδ₀def]; linarith)
    set Kv := max C' 0 * T ^ (3 * δ / 2) *
      ((M' : ℝ) ^ 6 * (∫ u, g u) ^ 2 + (M' : ℝ) ^ 4 * ∫ u, g u ^ 2) with hKv
    have hg0 : 0 ≤ ∫ u, g u := MeasureTheory.integral_nonneg (h.scaleSmoothing_nonneg δ₀)
    have hKv0 : 0 ≤ Kv := by
      rw [hKv, hb2]
      have : 0 ≤ ∫ u, g u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
      positivity
    have hKbound : ∀ M₁ M₂ M₃ : ℕ, M₁ ≤ M → M₂ ≤ M → (M₃ : ℝ) ≤ 8 * c * M →
        affineIntegral g M₁ M₂ M₃ ≤ Kv := by
      intro p q d hp hq hd
      have hdM : d ≤ M' := by
        have : (d : ℝ) ≤ ((N * M : ℕ) : ℝ) := by
          push_cast
          calc (d : ℝ) ≤ 8 * c * M := hd
            _ ≤ N * M := by gcongr; exact Nat.le_ceil _
        exact_mod_cast this
      refine (hC' T S' M' g hg hM' p q d (hp.trans hMM') (hq.trans hMM') hdM).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos hT _).le) ?_
      have : 0 ≤ ∫ u, g u ^ 2 := MeasureTheory.integral_nonneg fun u => sq_nonneg _
      positivity
    have hJ := hC₂ T S Kv M f h.one_le hM h.cont h.nonneg h.supp h.le_sup h.attain
      (h.abs_mono (min_le_left _ _)).decay hKv0 hKbound M₁ M₂ M₃ h₁ h₂ h₃
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hY0] at hJ
    -- bound for `Kv`
    have hgi : (∫ u, g u) ^ 2 ≤ 16 * a ^ 2 * (∫ u, f u) ^ 2 := by
      have := h.integral_scaleSmoothing_le δ₀
      have h0 := h.integral_nonneg
      nlinarith
    have hKvle : Kv ≤ D * b ^ 2 * a ^ 2 * (X + Y) := by
      rw [hKv, hb2, hD]
      have := kv_algebra (N := (N : ℝ)) (M := (M : ℝ)) (by exact_mod_cast hN1)
        (a := a) hgi (h.integral_scaleSmoothing_sq_le_sixteen_mul δ₀)
        (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
      have hM' : ((M' : ℕ) : ℝ) = (N : ℝ) * M := by rw [hM'def]; push_cast; ring
      rw [hM']
      calc max C' 0 * b ^ 2 * (((N : ℝ) * M) ^ 6 * (∫ u, g u) ^ 2 +
            ((N : ℝ) * M) ^ 4 * ∫ u, g u ^ 2)
          ≤ max C' 0 * b ^ 2 * (16 * (N : ℝ) ^ 6 * a ^ 2 * (X + Y)) :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (le_max_right _ _) (sq_nonneg _))
        _ = 16 * max C' 0 * (N : ℝ) ^ 6 * b ^ 2 * a ^ 2 * (X + Y) := by ring
    refine (final_algebra hD0 ha1 hb1 hX0 hY0 hKv0 hKvle hab hJ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)) hXY

/-- **Equidistribution over affine transformations from the iterative bound.** The iterative
bound for sums of affine images implies the equidistribution over affine transformations: for
$f$ as there and natural
$M_1, M_2, M_3 \le M$, the integral of
$\bigl(\sum_{m_1, m_2, m_3} f\bigl(\frac{m_1 u + m_3}{m_2}\bigr)\bigr)^2$ is at most
$C T^{\delta} \bigl(M^6 (\int f)^2 + M^4 \int f^2\bigr)$. The proof is a downward induction on
the exponent: from loss $T^{3\delta/2}$ to loss $T^{\delta}$, starting from the trivial bound
with loss $T^3$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§9, Proposition 9.1 deduced from Lemma 9.2)][guth2024largevalues]. -/
public theorem affineEquidistribution_of_affineIteration (h : AffineIteration) :
    AffineEquidistribution := by
  have hn : ∀ n : ℕ, EquiAt (3 * (2 / 3) ^ n) := by
    intro n
    induction n with
    | zero => simpa using equiAt_three
    | succ n ih =>
      refine equiAt_step h (by positivity) ?_ ?_
      · have : (2 / 3 : ℝ) ^ (n + 1) ≤ 2 / 3 :=
          pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      · have e : 3 * (3 * (2 / 3 : ℝ) ^ (n + 1)) / 2 = 3 * (2 / 3) ^ n := by
          rw [pow_succ]
          ring
        rwa [e]
  intro c hc δ hδ
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 3 by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨θ, hθ, hA⟩ := equiAt_mono (show 3 * (2 / 3 : ℝ) ^ n ≤ δ by linarith) (hn n) c hc
  refine ⟨θ, hθ, fun A => ?_⟩
  obtain ⟨C, hC⟩ := hA A
  exact ⟨C, fun T S M f hT hM hcont hnn hsupp hle hatt hdec M₁ M₂ M₃ h₁ h₂ h₃ =>
    hC T S M f ⟨hT, hcont, hnn, hsupp, hle, hatt, hdec⟩ hM M₁ M₂ M₃ h₁ h₂ h₃⟩

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
