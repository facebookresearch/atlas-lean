/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.LSeries.RiemannXi

/-!
# The classical zero-free region with constant `34.82`

The Riemann zeta function has no zero `σ + i t` with `|t| ≥ 2` and
`σ > 1 - 1 / (34.82 log |t|)`. Hence the classical zero-free-region constant `C₈` of
Optimization Problem 8a, the infimum of the admissible constants, is at most `34.82`.

## Main result

* `upperBound_dlVP1899_holds`: `classicalZeroFreeRegionConstant ≤ 34.82`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

open Complex Metric Set RiemannXi Filter Topology

/-- The classical zero-free boundary `1 - 1 / (R * log t)`. -/
noncomputable def classicalZeroFreeThreshold (R t : ℝ) : ℝ :=
  1 - 1 / (R * Real.log t)

/-- A complex number lies in the open region excluded by a candidate `R` when
its ordinate satisfies `|t| ≥ 2` and its real part satisfies the source's
strict inequality `σ > 1 - 1 / (R * log |t|)`.

Binder map: `R` is the candidate constant; `s.re` is `σ`; `s.im` is `t`.
The first conjunct is also the domain guard making `Real.log |t|` positive.
-/
def InClassicalZeroFreeRegion (R : ℝ) (s : ℂ) : Prop :=
  2 ≤ |s.im| ∧ classicalZeroFreeThreshold R |s.im| < s.re

/-- A candidate constant is admitted exactly when it is positive and the
Riemann zeta function has no zero in its associated open region.

Binder map: `R` is the source's constant and `s` ranges over every complex
number `σ + it`.  Positivity excludes the totalized-division degeneration at
`R = 0`.
-/
def IsAdmissibleConstant (R : ℝ) : Prop :=
  0 < R ∧ ∀ s : ℂ, InClassicalZeroFreeRegion R s → riemannZeta s ≠ 0

/-- The set of all positive constants satisfying the source's zero-free
condition. -/
def admissibleConstants : Set ℝ :=
  {R | IsAdmissibleConstant R}

/-- `C₈ = R`, the optimized object itself: the infimum of all admissible
classical zero-free-region constants. -/
noncomputable def classicalZeroFreeRegionConstant : ℝ :=
  sInf admissibleConstants

/-- The statement that `C₈ ≤ 34.82`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_dlVP1899 : Prop :=
  classicalZeroFreeRegionConstant ≤ 34.82

/-- A holomorphic logarithm of a zero-free function on a disc, normalised at the centre. -/
private lemma exists_log_ball {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball c r)) (hg0 : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ z ∈ ball c r, HasDerivAt h (deriv g z / g z) z) ∧
      ∀ z ∈ ball c r, Complex.exp (h z) * g c = g z := by
  have hdg : DifferentiableOn ℂ (deriv g) (ball c r) := hg.deriv isOpen_ball
  obtain ⟨L, hL⟩ := (hdg.div hg hg0).isExactOn_ball
  refine ⟨fun z => L z - L c, by simp, fun z hz => (hL z hz).sub_const _, ?_⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  -- `z ↦ exp (-(L z)) * g z` has zero derivative, hence is constant on the ball
  have hD : ∀ z ∈ ball c r, HasDerivAt (fun w => Complex.exp (-L w) * g w) 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert ((hL z hz).neg.cexp).mul hgz using 1
    rw [Pi.div_apply]
    field_simp [hg0 z hz]
    ring
  have hconst : ∀ z ∈ ball c r, Complex.exp (-L z) * g z = Complex.exp (-L c) * g c :=
    fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD w hw).deriv) hz hc
  intro z hz
  have h1 := hconst z hz
  rw [Complex.exp_sub]
  have e1 : Complex.exp (-L z) = (Complex.exp (L z))⁻¹ := Complex.exp_neg _
  have e2 : Complex.exp (-L c) = (Complex.exp (L c))⁻¹ := Complex.exp_neg _
  rw [e1, e2] at h1
  have hz0 := Complex.exp_ne_zero (L z)
  have hc0 := Complex.exp_ne_zero (L c)
  field_simp at h1 ⊢
  linear_combination -h1

/-- Borel–Carathéodory on a disc around `c`: if `Re h ≤ M` on `ball c r` and `h c = 0`, then
`‖h z‖ ≤ 2M` on `ball c (r / 2)`. -/
private lemma norm_le_of_re_le {h : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hh : DifferentiableOn ℂ h (ball c r)) (hre : ∀ z ∈ ball c r, (h z).re ≤ M) (hc : h c = 0) :
    ∀ z ∈ closedBall c (r / 2), ‖h z‖ ≤ 2 * M := by
  intro z hz
  set H : ℂ → ℂ := fun w => h (w + c)
  have hmaps : MapsTo (fun w : ℂ => w + c) (ball 0 r) (ball c r) := by
    intro w hw
    simpa [mem_ball, dist_eq] using hw
  have hH : DifferentiableOn ℂ H (ball 0 r) :=
    hh.comp (differentiable_id.add_const c).differentiableOn hmaps
  have hzr : ‖z - c‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq] using hz
  have hz' : z - c ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]; linarith
  have key := Complex.borelCaratheodory_zero hM hH (fun w hw => hre _ (hmaps hw)) hr hz'
    (by simp [H, hc])
  simp only [H, sub_add_cancel] at key
  refine key.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (z - c)]

/-- Cauchy's estimate for the derivative on a closed disc contained in an open set where the
function is differentiable. -/
private lemma norm_deriv_le_of_closedBall {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hsub : closedBall z ρ ⊆ U)
    (hC : ∀ w ∈ closedBall z ρ, ‖f w‖ ≤ C) : ‖deriv f z‖ ≤ C / ρ := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ.ne']
    exact hf.mono hsub
  · exact fun w hw => hC w (sphere_subset_closedBall hw)

/-- **Difference of log-derivatives of a zero-free function.** Let `g` be differentiable on
`closedBall c r`, without zeros on `ball c r`, with `‖g z‖ ≤ exp M * ‖g c‖` on `ball c r`. Then
for `z₁, z₂` in `closedBall c (r / 16)`,
`‖g'/g (z₁) - g'/g (z₂)‖ ≤ 1024 * M * ‖z₁ - z₂‖ / r ^ 2`. -/
private lemma norm_logDeriv_sub_le {g : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball c r)) (hg0 : ∀ z ∈ ball c r, g z ≠ 0)
    (hB : ∀ z ∈ ball c r, ‖g z‖ ≤ Real.exp M * ‖g c‖)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedBall c (r / 16)) (hz₂ : z₂ ∈ closedBall c (r / 16)) :
    ‖deriv g z₁ / g z₁ - deriv g z₂ / g z₂‖ ≤ 1024 * M * ‖z₁ - z₂‖ / r ^ 2 := by
  obtain ⟨h, hc, hd, hexp⟩ := exists_log_ball hr hg hg0
  have hgc : g c ≠ 0 := hg0 c (mem_ball_self hr)
  have hhd : DifferentiableOn ℂ h (ball c r) :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have hre : ∀ z ∈ ball c r, (h z).re ≤ M := by
    intro z hz
    have h1 : Real.exp (h z).re * ‖g c‖ = ‖g z‖ := by
      rw [← Complex.norm_exp, ← norm_mul, hexp z hz]
    have h2 := hB z hz
    rw [← h1] at h2
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h2 (norm_pos_iff.mpr hgc))
  have hbd := norm_le_of_re_le hr hM hhd hre hc
  -- first derivative bound on `closedBall c (r / 4)`
  have hd1 : ∀ w ∈ closedBall c (r / 4), ‖deriv h w‖ ≤ 2 * M / (r / 4) := by
    intro w hw
    apply norm_deriv_le_of_closedBall hhd (by positivity)
    · intro v hv
      rw [mem_closedBall, dist_eq] at hv hw
      rw [mem_ball, dist_eq]
      calc ‖v - c‖ ≤ ‖v - w‖ + ‖w - c‖ := norm_sub_le_norm_sub_add_norm_sub v w c
        _ < r := by linarith
    · intro v hv
      apply hbd
      rw [mem_closedBall, dist_eq] at hv hw ⊢
      calc ‖v - c‖ ≤ ‖v - w‖ + ‖w - c‖ := norm_sub_le_norm_sub_add_norm_sub v w c
        _ ≤ r / 2 := by linarith
  -- `deriv h` is differentiable on the ball
  have hdd : DifferentiableOn ℂ (deriv h) (ball c r) := hhd.deriv isOpen_ball
  -- second derivative bound on `closedBall c (r / 8)`
  have hd2 : ∀ w ∈ closedBall c (r / 8), ‖deriv (deriv h) w‖ ≤ 2 * M / (r / 4) / (r / 8) := by
    intro w hw
    apply norm_deriv_le_of_closedBall hdd (by positivity)
    · intro v hv
      rw [mem_closedBall, dist_eq] at hv hw
      rw [mem_ball, dist_eq]
      calc ‖v - c‖ ≤ ‖v - w‖ + ‖w - c‖ := norm_sub_le_norm_sub_add_norm_sub v w c
        _ < r := by linarith
    · intro v hv
      apply hd1
      rw [mem_closedBall, dist_eq] at hv hw ⊢
      calc ‖v - c‖ ≤ ‖v - w‖ + ‖w - c‖ := norm_sub_le_norm_sub_add_norm_sub v w c
        _ ≤ r / 4 := by linarith
  -- mean value inequality on the convex set `closedBall c (r / 16)`
  have hmv := (convex_closedBall c (r / 16)).norm_image_sub_le_of_norm_deriv_le
    (f := deriv h) (C := 2 * M / (r / 4) / (r / 8))
    (fun w hw => (hdd.differentiableAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith) hw))))
    (fun w hw => hd2 w (closedBall_subset_closedBall (by linarith) hw)) hz₂ hz₁
  have hz₁' : z₁ ∈ ball c r := closedBall_subset_ball (by linarith) hz₁
  have hz₂' : z₂ ∈ ball c r := closedBall_subset_ball (by linarith) hz₂
  rw [← (hd z₁ hz₁').deriv, ← (hd z₂ hz₂').deriv]
  calc ‖deriv h z₁ - deriv h z₂‖ ≤ 2 * M / (r / 4) / (r / 8) * ‖z₁ - z₂‖ := hmv
    _ = 64 * M * ‖z₁ - z₂‖ / r ^ 2 := by field_simp; ring
    _ ≤ 1024 * M * ‖z₁ - z₂‖ / r ^ 2 := by
        gcongr
        linarith

/-- Maximum modulus on a closed disc. -/
private lemma norm_le_of_sphere {f : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ∀ z ∈ closedBall c R, ‖f z‖ ≤ C := by
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have hfr : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
  exact fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl_ball subset_rfl) (fun w hw => hC w (hfr ▸ hw)) (hcl ▸ hz)

/-- One zero removed with `dslope`: the bound constant on the circle halves, and the
log-derivative splits off `1 / (z - ρ)`. -/
private lemma remove_zero {f : ℂ → ℂ} {c ρ : ℂ} {R A : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hρ : ρ ∈ closedBall c (R / 3)) (hfρ : f ρ = 0)
    (hB : ∀ z ∈ sphere c R, ‖f z‖ ≤ A * ‖f c‖) (hA : 0 ≤ A) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall c R) ∧ (∀ z, f z = (z - ρ) * dslope f ρ z) ∧
      (∀ z ∈ sphere c R, ‖dslope f ρ z‖ ≤ (A / 2) * ‖dslope f ρ c‖) ∧
      (∀ z ∈ ball c R, f z ≠ 0 →
        deriv f z / f z = 1 / (z - ρ) + deriv (dslope f ρ) z / dslope f ρ z) := by
  set f₁ := dslope f ρ
  have hρR : ρ ∈ ball c R := by
    rw [mem_closedBall] at hρ; rw [mem_ball]; linarith
  have hd₁ : DifferentiableOn ℂ f₁ (closedBall c R) :=
    (differentiableOn_dslope (closedBall_mem_nhds_of_mem hρR)).2 hf
  have hfz : ∀ z, f z = (z - ρ) * f₁ z := by
    intro z
    have := sub_smul_dslope f ρ z
    rw [hfρ, sub_zero, smul_eq_mul] at this
    exact this.symm
  refine ⟨hd₁, hfz, ?_, ?_⟩
  · intro z hz
    rw [mem_closedBall, dist_eq] at hρ
    rw [mem_sphere, dist_eq] at hz
    have hzρ : 2 * R / 3 ≤ ‖z - ρ‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z ρ c
      linarith
    have h1 := hB z (by rw [mem_sphere, dist_eq]; exact hz)
    rw [hfz z, hfz c, norm_mul, norm_mul] at h1
    have h2 : ‖c - ρ‖ ≤ R / 3 := by rw [norm_sub_rev]; exact hρ
    have h3 : 2 * R / 3 * ‖f₁ z‖ ≤ 2 * R / 3 * ((A / 2) * ‖f₁ c‖) := by
      calc 2 * R / 3 * ‖f₁ z‖ ≤ ‖z - ρ‖ * ‖f₁ z‖ := by gcongr
        _ ≤ A * (‖c - ρ‖ * ‖f₁ c‖) := h1
        _ ≤ A * (R / 3 * ‖f₁ c‖) := by gcongr
        _ = 2 * R / 3 * ((A / 2) * ‖f₁ c‖) := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  · intro z hz hfz0
    have hzρ : z - ρ ≠ 0 := by
      intro h; apply hfz0; rw [hfz z, h, zero_mul]
    have hf₁z : f₁ z ≠ 0 := by
      intro h; apply hfz0; rw [hfz z, h, mul_zero]
    have hdf₁ : DifferentiableAt ℂ f₁ z :=
      hd₁.differentiableAt (closedBall_mem_nhds_of_mem hz)
    have hfeq : f = fun w => (w - ρ) * f₁ w := funext hfz
    have hd : deriv f z = f₁ z + (z - ρ) * deriv f₁ z := by
      rw [hfeq]
      have := ((hasDerivAt_id z).sub_const ρ).mul hdf₁.hasDerivAt
      simp only [id, one_mul] at this
      exact this.deriv
    rw [hd, hfz z]
    field_simp

/-- At the centre, a bound `‖f z‖ ≤ A * ‖f c‖` on the circle forces `1 ≤ A`. -/
private lemma one_le_of_sphere {f : ℂ → ℂ} {c : ℂ} {R A : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hB : ∀ z ∈ sphere c R, ‖f z‖ ≤ A * ‖f c‖) : 1 ≤ A :=
  le_of_mul_le_mul_right (by simpa using norm_le_of_sphere hR hf hB c (mem_closedBall_self hR.le))
    (norm_pos_iff.mpr hfc)

/-- **Zero removal, all zeros.** Let `f` be differentiable on `closedBall c R`, with `f c ≠ 0`,
`‖f z‖ ≤ A * ‖f c‖` on the circle, `A < 2 ^ n`, `A ≤ exp M`, and let `z₁, z₂` lie in
`closedBall c (R / 48)` with `f z₁ ≠ 0`, `f z₂ ≠ 0`. If every zero `ρ` of `f` in
`closedBall c (R / 3)` has `0 ≤ Re (1 / (z₁ - ρ) - 1 / (z₂ - ρ))`, then
`-(9216 * M * ‖z₁ - z₂‖ / R ^ 2) ≤ Re (f'/f (z₁) - f'/f (z₂))`. -/
private lemma re_logDeriv_sub_ge_aux {c z₁ z₂ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hz₁ : z₁ ∈ closedBall c (R / 48)) (hz₂ : z₂ ∈ closedBall c (R / 48)) :
    ∀ n : ℕ, ∀ (f : ℂ → ℂ) (A : ℝ), A < 2 ^ n → A ≤ Real.exp M →
      DifferentiableOn ℂ f (closedBall c R) → f c ≠ 0 → f z₁ ≠ 0 → f z₂ ≠ 0 →
      (∀ z ∈ sphere c R, ‖f z‖ ≤ A * ‖f c‖) →
      (∀ ρ ∈ closedBall c (R / 3), f ρ = 0 → 0 ≤ (1 / (z₁ - ρ) - 1 / (z₂ - ρ)).re) →
      -(9216 * M * ‖z₁ - z₂‖ / R ^ 2) ≤ (deriv f z₁ / f z₁ - deriv f z₂ / f z₂).re := by
  have hz₁R : z₁ ∈ ball c R := closedBall_subset_ball (by linarith) hz₁
  have hz₂R : z₂ ∈ ball c R := closedBall_subset_ball (by linarith) hz₂
  intro n
  induction n with
  | zero =>
    intro f A hA _ hf hfc _ _ hB _
    have := one_le_of_sphere hR hf hfc hB
    norm_num at hA
    linarith
  | succ k ih =>
    intro f A hA hAM hf hfc hf₁ hf₂ hB hz
    by_cases h0 : ∀ z ∈ closedBall c (R / 3), f z ≠ 0
    · -- zero-free case
      have hball : ∀ z ∈ ball c (R / 3), ‖f z‖ ≤ Real.exp M * ‖f c‖ := by
        intro z hz'
        refine (norm_le_of_sphere hR hf hB z
          (ball_subset_closedBall (ball_subset_ball (by linarith) hz'))).trans ?_
        exact mul_le_mul_of_nonneg_right hAM (norm_nonneg _)
      have key := norm_logDeriv_sub_le (r := R / 3) (by positivity) hM
        (hf.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
        (fun z hz' => h0 z (ball_subset_closedBall hz')) hball
        (by convert hz₁ using 2; ring) (by convert hz₂ using 2; ring)
      have e : 1024 * M * ‖z₁ - z₂‖ / (R / 3) ^ 2 = 9216 * M * ‖z₁ - z₂‖ / R ^ 2 := by
        field_simp; ring
      rw [e] at key
      have h1 := Complex.abs_re_le_norm (deriv f z₁ / f z₁ - deriv f z₂ / f z₂)
      have h2 := neg_abs_le (deriv f z₁ / f z₁ - deriv f z₂ / f z₂).re
      linarith
    · push Not at h0
      obtain ⟨ρ, hρ, hfρ⟩ := h0
      have hA1 := one_le_of_sphere hR hf hfc hB
      obtain ⟨hd₁, hfz, hB₁, hlog⟩ := remove_zero hR hf hρ hfρ hB (by linarith)
      have hne : ∀ z, f z ≠ 0 → dslope f ρ z ≠ 0 := fun z hz0 h => hz0 (by rw [hfz z, h, mul_zero])
      have hih := ih (dslope f ρ) (A / 2) (by rw [pow_succ] at hA; linarith) (by linarith)
        hd₁ (hne c hfc) (hne z₁ hf₁) (hne z₂ hf₂) hB₁
        (fun ρ' hρ' h => hz ρ' hρ' (by rw [hfz ρ', h, mul_zero]))
      rw [hlog z₁ hz₁R hf₁, hlog z₂ hz₂R hf₂]
      have hT := hz ρ hρ hfρ
      have : (1 / (z₁ - ρ) + deriv (dslope f ρ) z₁ / dslope f ρ z₁ -
          (1 / (z₂ - ρ) + deriv (dslope f ρ) z₂ / dslope f ρ z₂)).re =
          (1 / (z₁ - ρ) - 1 / (z₂ - ρ)).re +
          (deriv (dslope f ρ) z₁ / dslope f ρ z₁ - deriv (dslope f ρ) z₂ / dslope f ρ z₂).re := by
        simp only [Complex.sub_re, Complex.add_re]; ring
      rw [this]
      linarith

/-- **Zero removal with two chosen zeros.** Under the hypotheses of `re_logDeriv_sub_ge_aux`
(with `A ≤ exp M` only), two distinct zeros `ρ₀, ρ₁` of `f` in `closedBall c (R / 3)` improve the
bound by their terms. -/
private lemma re_logDeriv_sub_ge_of_two_zeros {f : ℂ → ℂ} {c z₁ z₂ ρ₀ ρ₁ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : 0 < M) (hz₁ : z₁ ∈ closedBall c (R / 48)) (hz₂ : z₂ ∈ closedBall c (R / 48))
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hfc : f c ≠ 0) (hf₁ : f z₁ ≠ 0)
    (hf₂ : f z₂ ≠ 0) (hB : ∀ z ∈ sphere c R, ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hz : ∀ ρ ∈ closedBall c (R / 3), f ρ = 0 → 0 ≤ (1 / (z₁ - ρ) - 1 / (z₂ - ρ)).re)
    (hρ₀ : ρ₀ ∈ closedBall c (R / 3)) (hfρ₀ : f ρ₀ = 0)
    (hρ₁ : ρ₁ ∈ closedBall c (R / 3)) (hfρ₁ : f ρ₁ = 0) (hne : ρ₁ ≠ ρ₀) :
    (1 / (z₁ - ρ₀) - 1 / (z₂ - ρ₀)).re + (1 / (z₁ - ρ₁) - 1 / (z₂ - ρ₁)).re
      - 9216 * M * ‖z₁ - z₂‖ / R ^ 2 ≤ (deriv f z₁ / f z₁ - deriv f z₂ / f z₂).re := by
  have hz₁R : z₁ ∈ ball c R := closedBall_subset_ball (by linarith) hz₁
  have hz₂R : z₂ ∈ ball c R := closedBall_subset_ball (by linarith) hz₂
  have hA0 : 0 ≤ Real.exp M := (Real.exp_pos M).le
  -- remove `ρ₀`
  obtain ⟨hd₁, hfz, hB₁, hlog⟩ := remove_zero hR hf hρ₀ hfρ₀ hB hA0
  set f₁ := dslope f ρ₀
  have hne₁ : ∀ z, f z ≠ 0 → f₁ z ≠ 0 := fun z hz0 h => hz0 (by rw [hfz z, h, mul_zero])
  have hf₁ρ₁ : f₁ ρ₁ = 0 := by
    have := hfz ρ₁
    rw [hfρ₁] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  -- remove `ρ₁`
  obtain ⟨hd₂, hfz₂, hB₂, hlog₂⟩ := remove_zero hR hd₁ hρ₁ hf₁ρ₁ hB₁ (by positivity)
  set f₂ := dslope f₁ ρ₁
  have hne₂ : ∀ z, f₁ z ≠ 0 → f₂ z ≠ 0 := fun z hz0 h => hz0 (by rw [hfz₂ z, h, mul_zero])
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M / 2 / 2) (by norm_num : (1 : ℝ) < 2)
  have hih := re_logDeriv_sub_ge_aux hR hM hz₁ hz₂ n f₂ _ hn (by linarith) hd₂
    (hne₂ c (hne₁ c hfc)) (hne₂ z₁ (hne₁ z₁ hf₁)) (hne₂ z₂ (hne₁ z₂ hf₂)) hB₂
    (fun ρ hρ h => hz ρ hρ (by rw [hfz ρ, hfz₂ ρ, h, mul_zero, mul_zero]))
  rw [hlog z₁ hz₁R hf₁, hlog z₂ hz₂R hf₂, hlog₂ z₁ hz₁R (hne₁ z₁ hf₁),
    hlog₂ z₂ hz₂R (hne₁ z₂ hf₂)]
  simp only [Complex.sub_re, Complex.add_re] at hih ⊢
  linarith

/-- **Zero removal with one chosen zero.** -/
private lemma re_logDeriv_sub_ge_of_zero {f : ℂ → ℂ} {c z₁ z₂ ρ₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : 0 < M) (hz₁ : z₁ ∈ closedBall c (R / 48)) (hz₂ : z₂ ∈ closedBall c (R / 48))
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hfc : f c ≠ 0) (hf₁ : f z₁ ≠ 0)
    (hf₂ : f z₂ ≠ 0) (hB : ∀ z ∈ sphere c R, ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hz : ∀ ρ ∈ closedBall c (R / 3), f ρ = 0 → 0 ≤ (1 / (z₁ - ρ) - 1 / (z₂ - ρ)).re)
    (hρ₀ : ρ₀ ∈ closedBall c (R / 3)) (hfρ₀ : f ρ₀ = 0) :
    (1 / (z₁ - ρ₀) - 1 / (z₂ - ρ₀)).re
      - 9216 * M * ‖z₁ - z₂‖ / R ^ 2 ≤ (deriv f z₁ / f z₁ - deriv f z₂ / f z₂).re := by
  have hz₁R : z₁ ∈ ball c R := closedBall_subset_ball (by linarith) hz₁
  have hz₂R : z₂ ∈ ball c R := closedBall_subset_ball (by linarith) hz₂
  obtain ⟨hd₁, hfz, hB₁, hlog⟩ := remove_zero hR hf hρ₀ hfρ₀ hB (Real.exp_pos M).le
  set f₁ := dslope f ρ₀
  have hne₁ : ∀ z, f z ≠ 0 → f₁ z ≠ 0 := fun z hz0 h => hz0 (by rw [hfz z, h, mul_zero])
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M / 2) (by norm_num : (1 : ℝ) < 2)
  have hih := re_logDeriv_sub_ge_aux hR hM hz₁ hz₂ n f₁ _ hn (by linarith [Real.exp_pos M]) hd₁
    (hne₁ c hfc) (hne₁ z₁ hf₁) (hne₁ z₂ hf₂) hB₁
    (fun ρ hρ h => hz ρ hρ (by rw [hfz ρ, h, mul_zero]))
  rw [hlog z₁ hz₁R hf₁, hlog z₂ hz₂R hf₂]
  simp only [Complex.sub_re, Complex.add_re] at hih ⊢
  linarith


private lemma re_one_div_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  simpa [Complex.div_re] using div_pos hw (Complex.normSq_pos.mpr fun h => by simp [h] at hw)

/-- `ξ'(s) = -ξ'(1 - s)`. -/
private lemma deriv_riemannXi_one_sub (s : ℂ) : deriv riemannXi s = -deriv riemannXi (1 - s) := by
  have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h := (differentiable_riemannXi (1 - s)).hasDerivAt.comp s h1
  have hfun : riemannXi ∘ (fun z : ℂ => 1 - z) = riemannXi := funext fun z => riemannXi_one_sub z
  rw [hfun] at h
  rw [h.deriv]
  ring

/-- `ξ'/ξ (s) - ξ'/ξ (1 - s) = 2 ξ'/ξ (s)`. -/
private lemma logDeriv_riemannXi_sub_one_sub (s : ℂ) :
    deriv riemannXi s / riemannXi s - deriv riemannXi (1 - s) / riemannXi (1 - s) =
      2 * (deriv riemannXi s / riemannXi s) := by
  have h1 : deriv riemannXi (1 - s) = -deriv riemannXi s := by
    rw [deriv_riemannXi_one_sub (1 - s), sub_sub_cancel]
  rw [h1, riemannXi_one_sub]
  ring

/-- **The limit `R → ∞`.** If `Y` minus the error term of zero removal on discs of every large
radius `R` around `s` bounds `Re (ξ'/ξ (s) - ξ'/ξ (1 - s))`, then `Y ≤ 2 Re (ξ'/ξ (s))`. -/
private lemma le_two_mul_re_logDeriv_riemannXi {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, ‖riemannXi z‖ ≤ Real.exp (C * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖))))
    {s : ℂ} (hs : 1 < s.re) (Y R₀ : ℝ)
    (H : ∀ R M : ℝ, 0 < R → 0 < M → R₀ ≤ R → 48 * ‖s - (1 - s)‖ ≤ R →
      (∀ z ∈ sphere s R, ‖riemannXi z‖ ≤ Real.exp M * ‖riemannXi s‖) →
      Y - 9216 * M * ‖s - (1 - s)‖ / R ^ 2 ≤
        (deriv riemannXi s / riemannXi s - deriv riemannXi (1 - s) / riemannXi (1 - s)).re) :
    Y ≤ 2 * (deriv riemannXi s / riemannXi s).re := by
  have hξs : riemannXi s ≠ 0 := riemannXi_ne_zero_of_one_le_re hs.le
  have e2 : (2 * (deriv riemannXi s / riemannXi s)).re =
      2 * (deriv riemannXi s / riemannXi s).re := by
    simp
  set D : ℝ := ‖s - (1 - s)‖
  set K : ℝ := 4608 * (4 * C + |Real.log ‖riemannXi s‖| + 1) * D
  have hK : 0 ≤ K := by positivity
  suffices Hε : ∀ ε > 0, Y - 2 * ε ≤ 2 * (deriv riemannXi s / riemannXi s).re by
    by_contra hcon
    push Not at hcon
    have := Hε ((Y - 2 * (deriv riemannXi s / riemannXi s).re) / 4) (by linarith)
    linarith
  intro ε hε
  set R : ℝ := max (max (48 * D) R₀) (max (1 + ‖s‖) ((K / ε) ^ 2)) + 1
  have hR1 : 1 + ‖s‖ ≤ R := by
    have := le_max_left (1 + ‖s‖) ((K / ε) ^ 2)
    have := le_max_right (max (48 * D) R₀) (max (1 + ‖s‖) ((K / ε) ^ 2))
    linarith
  have hRpos : 0 < R := by linarith [norm_nonneg s]
  have hR48 : 48 * D ≤ R := by
    have := le_max_left (48 * D) R₀
    have := le_max_left (max (48 * D) R₀) (max (1 + ‖s‖) ((K / ε) ^ 2))
    linarith
  have hR0 : R₀ ≤ R := by
    have := le_max_right (48 * D) R₀
    have := le_max_left (max (48 * D) R₀) (max (1 + ‖s‖) ((K / ε) ^ 2))
    linarith
  have hRK : (K / ε) ^ 2 ≤ R := by
    have := le_max_right (1 + ‖s‖) ((K / ε) ^ 2)
    have := le_max_right (max (48 * D) R₀) (max (1 + ‖s‖) ((K / ε) ^ 2))
    linarith
  set M : ℝ := C * ((1 + ‖s‖ + R) * Real.sqrt (1 + ‖s‖ + R)) - Real.log ‖riemannXi s‖ + 1
  have hlogs : Real.log ‖riemannXi s‖ ≤ C * ((1 + ‖s‖ + R) * Real.sqrt (1 + ‖s‖ + R)) := by
    have h1 := hg s
    have h2 : Real.log ‖riemannXi s‖ ≤ C * ((1 + ‖s‖) * Real.sqrt (1 + ‖s‖)) := by
      rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr hξs)]; exact h1
    refine h2.trans ?_
    have hss : 1 + ‖s‖ ≤ 1 + ‖s‖ + R := by linarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul hss (Real.sqrt_le_sqrt hss) (Real.sqrt_nonneg _)
      (by linarith [norm_nonneg s])) hC.le
  have hM : 0 < M := by linarith
  have hB : ∀ z ∈ sphere s R, ‖riemannXi z‖ ≤ Real.exp M * ‖riemannXi s‖ := by
    intro z hz
    have hzR : ‖z‖ ≤ ‖s‖ + R := by
      have := norm_sub_norm_le z s
      rw [mem_sphere, dist_eq] at hz
      linarith
    refine (hg z).trans ?_
    have e : Real.exp M * ‖riemannXi s‖ =
        Real.exp (C * ((1 + ‖s‖ + R) * Real.sqrt (1 + ‖s‖ + R)) + 1) := by
      have hpos := norm_pos_iff.mpr hξs
      calc Real.exp M * ‖riemannXi s‖ = Real.exp M * Real.exp (Real.log ‖riemannXi s‖) := by
            rw [Real.exp_log hpos]
        _ = Real.exp (M + Real.log ‖riemannXi s‖) := (Real.exp_add _ _).symm
        _ = _ := by congr 1; simp only [M]; ring
    rw [e, Real.exp_le_exp]
    have : C * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖)) ≤
        C * ((1 + ‖s‖ + R) * Real.sqrt (1 + ‖s‖ + R)) := by
      have hzz : 1 + ‖z‖ ≤ 1 + ‖s‖ + R := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul hzz (Real.sqrt_le_sqrt hzz) (Real.sqrt_nonneg _)
        (by linarith [norm_nonneg s])) hC.le
    linarith
  have herr : 9216 * M * ‖s - (1 - s)‖ / R ^ 2 ≤ 2 * ε := by
    have hsq : Real.sqrt (1 + ‖s‖ + R) ≤ 2 * Real.sqrt R := by
      rw [show (2 : ℝ) * Real.sqrt R = Real.sqrt (4 * R) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsR : 1 ≤ Real.sqrt R := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [norm_nonneg s])
    have hM' : M ≤ (4 * C + |Real.log ‖riemannXi s‖| + 1) * (R * Real.sqrt R) := by
      have h1 : C * ((1 + ‖s‖ + R) * Real.sqrt (1 + ‖s‖ + R)) ≤
          C * ((2 * R) * (2 * Real.sqrt R)) := by
        have h2R : 1 + ‖s‖ + R ≤ 2 * R := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul h2R hsq (Real.sqrt_nonneg _) (by linarith))
          hC.le
      have h2 := neg_abs_le (Real.log ‖riemannXi s‖)
      have h3 : 1 ≤ R * Real.sqrt R :=
        one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg s]) hsR
      have h4 : (|Real.log ‖riemannXi s‖| + 1) * 1 ≤
          (|Real.log ‖riemannXi s‖| + 1) * (R * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h1' : C * ((2 * R) * (2 * Real.sqrt R)) = 4 * C * (R * Real.sqrt R) := by ring
      have h5 : M ≤ 4 * C * (R * Real.sqrt R) +
          (|Real.log ‖riemannXi s‖| + 1) * (R * Real.sqrt R) := by
        simp only [M]; linarith
      calc M ≤ _ := h5
        _ = (4 * C + |Real.log ‖riemannXi s‖| + 1) * (R * Real.sqrt R) := by ring
    have hKe : K / ε ≤ Real.sqrt R := by
      rw [show K / ε = Real.sqrt ((K / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hRK
    have hsqR : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
    have hRsq : 0 < Real.sqrt R := by linarith
    calc 9216 * M * ‖s - (1 - s)‖ / R ^ 2
        ≤ 9216 * ((4 * C + |Real.log ‖riemannXi s‖| + 1) * (R * Real.sqrt R)) * D / R ^ 2 := by
          gcongr
      _ = 9216 * (4 * C + |Real.log ‖riemannXi s‖| + 1) * D * ((R * Real.sqrt R) / R ^ 2) := by
          ring
      _ = 2 * (K / Real.sqrt R) := by
          have key : (R * Real.sqrt R) / R ^ 2 = 1 / Real.sqrt R := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc R * Real.sqrt R * Real.sqrt R = R * (Real.sqrt R * Real.sqrt R) := by ring
              _ = R * R := by rw [hsqR]
              _ = 1 * R ^ 2 := by ring
          rw [key]
          simp only [K]
          ring
      _ ≤ 2 * ε := by
          have : K / Real.sqrt R ≤ ε := by
            rw [div_le_iff₀ hRsq]
            rw [div_le_iff₀ hε] at hKe
            linarith
          linarith
  have key := H R M hRpos hM hR0 hR48 hB
  rw [logDeriv_riemannXi_sub_one_sub, e2] at key
  linarith

/-- Every zero of `ξ` contributes a positive term. -/
private lemma re_term_pos {s ρ : ℂ} (hs : 1 < s.re) (hρ : riemannXi ρ = 0) :
    0 < (1 / (s - ρ)).re ∧ 0 < (1 / (s - (1 - ρ))).re ∧
      (1 / (s - ρ) - 1 / ((1 - s) - ρ)).re = (1 / (s - ρ)).re + (1 / (s - (1 - ρ))).re := by
  have h1 := re_pos_of_riemannXi_eq_zero hρ
  have h2 := re_lt_one_of_riemannXi_eq_zero hρ
  refine ⟨re_one_div_pos_of_re_pos ?_, re_one_div_pos_of_re_pos ?_, ?_⟩
  · simp only [Complex.sub_re]; linarith
  · simp only [Complex.sub_re, Complex.one_re]; linarith
  · have e : (1 - s) - ρ = -(s - (1 - ρ)) := by ring
    rw [e, one_div_neg_eq_neg_one_div, sub_neg_eq_add, Complex.add_re]

/-- **Hadamard-type lower bound for `Re (ξ'/ξ)`**, assuming growth of order less than two. -/
private lemma re_one_div_le_re_logDeriv_riemannXi_of_growth {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, ‖riemannXi z‖ ≤ Real.exp (C * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖))))
    {s ρ : ℂ} (hs : 1 < s.re) (hρ : riemannXi ρ = 0) :
    (1 / (s - ρ)).re ≤ (deriv riemannXi s / riemannXi s).re := by
  have hξs : riemannXi s ≠ 0 := riemannXi_ne_zero_of_one_le_re hs.le
  have hξ1s : riemannXi (1 - s) ≠ 0 := by rw [riemannXi_one_sub]; exact hξs
  have hρ' : riemannXi (1 - ρ) = 0 := by rw [riemannXi_one_sub]; exact hρ
  have hT0' : ∀ ρ' : ℂ, riemannXi ρ' = 0 → 0 ≤ (1 / (s - ρ') - 1 / ((1 - s) - ρ')).re := by
    intro ρ' h
    obtain ⟨h1, h2, h3⟩ := re_term_pos hs h
    rw [h3]; linarith
  have hmain := le_two_mul_re_logDeriv_riemannXi hC hg hs (2 * (1 / (s - ρ)).re)
    (3 * (‖ρ - s‖ + ‖(1 - ρ) - s‖)) (by
      intro R M hR hM hR0 hR48 hB
      have hz₁ : s ∈ closedBall s (R / 48) := mem_closedBall_self (by positivity)
      have hz₂ : 1 - s ∈ closedBall s (R / 48) := by
        rw [mem_closedBall, dist_eq]
        have : ‖1 - s - s‖ = ‖s - (1 - s)‖ := by rw [← norm_neg]; congr 1; ring
        rw [this]; linarith
      have hρin : ρ ∈ closedBall s (R / 3) := by
        rw [mem_closedBall, dist_eq]; linarith [norm_nonneg ((1 - ρ) - s)]
      have hρ'in : 1 - ρ ∈ closedBall s (R / 3) := by
        rw [mem_closedBall, dist_eq]; linarith [norm_nonneg (ρ - s)]
      have hdiff : DifferentiableOn ℂ riemannXi (closedBall s R) :=
        differentiable_riemannXi.differentiableOn
      obtain ⟨p1, p2, p3⟩ := re_term_pos hs hρ
      rcases eq_or_ne (1 - ρ) ρ with heq | hne
      · have key := re_logDeriv_sub_ge_of_zero hR hM hz₁ hz₂ hdiff hξs hξs hξ1s hB
          (fun ρ' _ h => hT0' ρ' h) hρin hρ
        rw [p3, heq] at key
        linarith
      · have key := re_logDeriv_sub_ge_of_two_zeros hR hM hz₁ hz₂ hdiff hξs hξs hξ1s hB
          (fun ρ' _ h => hT0' ρ' h) hρin hρ hρ'in hρ' hne
        obtain ⟨q1, q2, q3⟩ := re_term_pos hs hρ'
        have e3 : (1 : ℂ) - (1 - ρ) = ρ := by ring
        rw [p3, q3, e3] at key
        linarith)
  linarith

/-- `Re (ξ'/ξ) ≥ 0` on `Re s > 1`, assuming growth of order less than two. -/
private lemma re_logDeriv_riemannXi_nonneg_of_growth {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, ‖riemannXi z‖ ≤ Real.exp (C * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖))))
    {s : ℂ} (hs : 1 < s.re) : 0 ≤ (deriv riemannXi s / riemannXi s).re := by
  have hξs : riemannXi s ≠ 0 := riemannXi_ne_zero_of_one_le_re hs.le
  have hξ1s : riemannXi (1 - s) ≠ 0 := by rw [riemannXi_one_sub]; exact hξs
  have hmain := le_two_mul_re_logDeriv_riemannXi hC hg hs 0 0 (by
    intro R M hR hM _ hR48 hB
    have hz₁ : s ∈ closedBall s (R / 48) := mem_closedBall_self (by positivity)
    have hz₂ : 1 - s ∈ closedBall s (R / 48) := by
      rw [mem_closedBall, dist_eq]
      have : ‖1 - s - s‖ = ‖s - (1 - s)‖ := by rw [← norm_neg]; congr 1; ring
      rw [this]; linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) (by norm_num : (1 : ℝ) < 2)
    have key := re_logDeriv_sub_ge_aux hR hM hz₁ hz₂ n riemannXi _ hn le_rfl
      differentiable_riemannXi.differentiableOn hξs hξs hξ1s hB (by
        intro ρ' _ h
        obtain ⟨h1, h2, h3⟩ := re_term_pos hs h
        rw [h3]; linarith)
    linarith)
  linarith


/-- `Γ ≤ 2` on `[1, 3]`, by convexity. -/
private lemma Gamma_le_two_of_mem {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) : Real.Gamma u ≤ 2 := by
  have hc := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ (3 - u) / 2 by linarith)
    (show (0 : ℝ) ≤ (u - 1) / 2 by linarith) (by ring)
  have e : ((3 - u) / 2) • (1 : ℝ) + ((u - 1) / 2) • (3 : ℝ) = u := by
    simp only [smul_eq_mul]; ring
  rw [e] at hc
  have g1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  simp only [smul_eq_mul, g1, g3] at hc
  linarith

/-- `Γ (u) ≤ 2 (u + 1) ^ n` for `1 ≤ u ≤ n + 3`. -/
private lemma Gamma_le_pow :
    ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ n + 3 → Real.Gamma u ≤ 2 * (u + 1) ^ n := by
  intro n
  induction n with
  | zero => intro u h1 h3; simpa using Gamma_le_two_of_mem h1 (by simpa using h3)
  | succ k ih =>
    intro u h1 h3
    by_cases hu : u ≤ k + 3
    · have := ih u h1 hu
      have hp : (u + 1) ^ k ≤ (u + 1) ^ (k + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
      linarith
    · push Not at hu
      have hu1 : u - 1 + 1 = u := by ring
      have hΓ : Real.Gamma u = (u - 1) * Real.Gamma (u - 1) := by
        rw [← Real.Gamma_add_one (by linarith : u - 1 ≠ 0), hu1]
      have h := ih (u - 1) (by linarith) (by push_cast at h3 ⊢; linarith)
      rw [hu1] at h
      rw [hΓ, pow_succ]
      have hu0 : 0 ≤ u - 1 := by linarith
      have hpow : 0 ≤ (u + 1) ^ k := by positivity
      have hpow' : u ^ k ≤ (u + 1) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      calc (u - 1) * Real.Gamma (u - 1) ≤ (u - 1) * (2 * u ^ k) :=
            mul_le_mul_of_nonneg_left h hu0
        _ ≤ (u + 1) * (2 * (u + 1) ^ k) := by
            apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        _ = 2 * ((u + 1) ^ k * (u + 1)) := by ring

/-- `log x ≤ 2 √x` for `x > 0`. -/
private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- A real Gamma bound: `Γ (u) ≤ 8 exp (2 u √(u + 1))` for `u ≥ 1 / 4`. -/
private lemma Gamma_le_exp {u : ℝ} (hu : 1 / 4 ≤ u) :
    Real.Gamma u ≤ 8 * Real.exp (2 * u * Real.sqrt (u + 1)) := by
  have hE : 1 ≤ Real.exp (2 * u * Real.sqrt (u + 1)) := Real.one_le_exp (by positivity)
  rcases le_or_gt u 1 with hu1 | hu1
  · -- `Γ (u) = Γ (u + 1) / u ≤ 2 / u ≤ 8`
    have h := Gamma_le_two_of_mem (u := u + 1) (by linarith) (by linarith)
    have hΓ : Real.Gamma (u + 1) = u * Real.Gamma u := Real.Gamma_add_one (by linarith)
    have hpos := Real.Gamma_pos_of_pos (by linarith : 0 < u)
    have : Real.Gamma u ≤ 8 := by nlinarith
    nlinarith
  · set n := ⌊u⌋₊ with hn
    have hnu : (n : ℝ) ≤ u := Nat.floor_le (by linarith)
    have hun : u < n + 1 := Nat.lt_floor_add_one u
    have h := Gamma_le_pow n u hu1.le (by linarith)
    have hpow : (u + 1) ^ n ≤ Real.exp (2 * u * Real.sqrt (u + 1)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
      have hl := log_le_two_sqrt (by linarith : (0 : ℝ) < u + 1)
      have hl0 : 0 ≤ Real.log (u + 1) := Real.log_nonneg (by linarith)
      calc Real.log (u + 1) * n ≤ Real.log (u + 1) * u := mul_le_mul_of_nonneg_left hnu hl0
        _ ≤ 2 * Real.sqrt (u + 1) * u := mul_le_mul_of_nonneg_right hl (by linarith)
        _ = 2 * u * Real.sqrt (u + 1) := by ring
    nlinarith

/-- Growth of `ξ` on `Re z ≥ 1 / 2`. -/
private lemma norm_riemannXi_le_of_half_le_re {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖riemannXi z‖ ≤ Real.exp (11 * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖))) := by
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg z
  have hsq1 : 1 ≤ Real.sqrt (1 + r) := Real.one_le_sqrt.mpr (by linarith)
  have hzr : z.re ≤ r := Complex.re_le_norm z
  rcases eq_or_ne z 1 with rfl | hz1
  · have : riemannXi 1 = 1 / 2 := by simp [riemannXi]
    rw [this]
    have : (1 : ℝ) ≤ Real.exp (11 * ((1 + ‖(1 : ℂ)‖) * Real.sqrt (1 + ‖(1 : ℂ)‖))) :=
      Real.one_le_exp (by positivity)
    simp only [norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have hre : 0 < z.re := by linarith
  -- `ξ z = z (z - 1) / 2 * Γℝ z * ζ z`
  have hΛ : completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
    rw [riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)]
  rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1, hΛ]
  -- the pieces
  have hG : ‖Gammaℝ z‖ ≤ Real.Gamma (z.re / 2) := by
    rw [Gammaℝ_def, norm_mul]
    have h1 : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp; linarith
    have h2 : ‖Complex.Gamma (z / 2)‖ ≤ Real.Gamma (z.re / 2) := by
      have := MetaMathlibExt.norm_Gamma_le_Gamma_re (s := z / 2) (by simp; linarith)
      simpa using this
    calc ‖(Real.pi : ℂ) ^ (-z / 2)‖ * ‖Complex.Gamma (z / 2)‖ ≤ 1 * Real.Gamma (z.re / 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hZ := MetaMathlibExt.norm_riemannZeta_le_of_re_pos hre hz1
  have hz1n : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hzm1 : ‖z - 1‖ ≤ r + 1 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = r + 1 := by simp [r]
  have hΓ := Gamma_le_exp (u := z.re / 2) (by linarith)
  have hΓpos : 0 < Real.Gamma (z.re / 2) := Real.Gamma_pos_of_pos (by linarith)
  -- assemble
  have hP : ‖z * (z - 1) / 2‖ = r * ‖z - 1‖ / 2 := by
    rw [norm_div, norm_mul]; simp [r]
  have hzeta : ‖riemannZeta z‖ ≤ 1 / ‖z - 1‖ + 1 + 2 * r := by
    have : ‖z‖ / z.re ≤ 2 * r := by
      rw [div_le_iff₀ hre]; nlinarith
    linarith
  have hprod : ‖z * (z - 1) / 2 * (Gammaℝ z * riemannZeta z)‖ ≤
      Real.Gamma (z.re / 2) * (2 * (1 + r) ^ 3) := by
    rw [norm_mul, norm_mul, hP]
    have h1 : r * ‖z - 1‖ / 2 * ‖riemannZeta z‖ ≤ 2 * (1 + r) ^ 3 := by
      calc r * ‖z - 1‖ / 2 * ‖riemannZeta z‖
          ≤ r * ‖z - 1‖ / 2 * (1 / ‖z - 1‖ + 1 + 2 * r) :=
            mul_le_mul_of_nonneg_left hzeta (by positivity)
        _ = r / 2 + r * ‖z - 1‖ / 2 * (1 + 2 * r) := by field_simp; ring
        _ ≤ r / 2 + r * (r + 1) / 2 * (1 + 2 * r) := by gcongr
        _ ≤ 2 * (1 + r) ^ 3 := by nlinarith [sq_nonneg r]
    calc r * ‖z - 1‖ / 2 * (‖Gammaℝ z‖ * ‖riemannZeta z‖)
        = ‖Gammaℝ z‖ * (r * ‖z - 1‖ / 2 * ‖riemannZeta z‖) := by ring
      _ ≤ Real.Gamma (z.re / 2) * (2 * (1 + r) ^ 3) :=
          mul_le_mul hG h1 (by positivity) hΓpos.le
  refine hprod.trans ?_
  -- `Γ (x / 2) * 2 (1 + r) ^ 3 ≤ exp (11 (1 + r) √(1 + r))`
  have hE1 : Real.exp (2 * (z.re / 2) * Real.sqrt (z.re / 2 + 1)) ≤
      Real.exp (2 * (r * Real.sqrt (1 + r))) := by
    rw [Real.exp_le_exp]
    have : Real.sqrt (z.re / 2 + 1) ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt (by linarith)
    have : z.re / 2 ≤ r := by linarith
    nlinarith [Real.sqrt_nonneg (z.re / 2 + 1)]
  have hcube : (1 + r) ^ 3 ≤ Real.exp (6 * Real.sqrt (1 + r)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 + r) ^ 3), Real.exp_le_exp, Real.log_pow]
    have := log_le_two_sqrt (by linarith : (0 : ℝ) < 1 + r)
    push_cast
    linarith
  have h16 : (16 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp 3
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    rw [h2]
    have h4 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    norm_num at h4
    linarith
  calc Real.Gamma (z.re / 2) * (2 * (1 + r) ^ 3)
      ≤ 8 * Real.exp (2 * (r * Real.sqrt (1 + r))) * (2 * Real.exp (6 * Real.sqrt (1 + r))) := by
        apply mul_le_mul (hΓ.trans (by linarith)) (by linarith) (by positivity) (by positivity)
    _ = 16 * Real.exp (2 * (r * Real.sqrt (1 + r)) + 6 * Real.sqrt (1 + r)) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp 3 * Real.exp (2 * (r * Real.sqrt (1 + r)) + 6 * Real.sqrt (1 + r)) := by
        gcongr
    _ = Real.exp (3 + 2 * (r * Real.sqrt (1 + r)) + 6 * Real.sqrt (1 + r)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (11 * ((1 + r) * Real.sqrt (1 + r))) := by
        rw [Real.exp_le_exp]; nlinarith

/-- Growth of `ξ`: order less than two. -/
private lemma riemannXi_growth : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, ‖riemannXi z‖ ≤ Real.exp (C * ((1 + ‖z‖) * Real.sqrt (1 + ‖z‖))) := by
  refine ⟨44, by norm_num, fun z => ?_⟩
  have hsq1 : 1 ≤ Real.sqrt (1 + ‖z‖) := Real.one_le_sqrt.mpr (by linarith [norm_nonneg z])
  rcases le_or_gt (1 / 2) z.re with hz | hz
  · refine (norm_riemannXi_le_of_half_le_re hz).trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ (1 + ‖z‖) * Real.sqrt (1 + ‖z‖) := by positivity
    linarith
  · rw [← riemannXi_one_sub]
    have h := norm_riemannXi_le_of_half_le_re (z := 1 - z) (by simp; linarith)
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hn : ‖1 - z‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ := by simp
    have h2 : 1 + ‖1 - z‖ ≤ 2 * (1 + ‖z‖) := by linarith [norm_nonneg z]
    have h3 : Real.sqrt (1 + ‖1 - z‖) ≤ 2 * Real.sqrt (1 + ‖z‖) := by
      calc Real.sqrt (1 + ‖1 - z‖) ≤ Real.sqrt (4 * (1 + ‖z‖)) :=
            Real.sqrt_le_sqrt (by linarith [norm_nonneg z])
        _ = 2 * Real.sqrt (1 + ‖z‖) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h4 : (1 + ‖1 - z‖) * Real.sqrt (1 + ‖1 - z‖) ≤
        (2 * (1 + ‖z‖)) * (2 * Real.sqrt (1 + ‖z‖)) :=
      mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
    nlinarith

/-- **Hadamard-type lower bound for `Re (ξ'/ξ)`.** For `Re s > 1` and a zero `ρ` of `ξ`,
`Re (1 / (s - ρ)) ≤ Re (ξ'/ξ (s))`. -/
private lemma re_one_div_le_re_logDeriv_riemannXi {s ρ : ℂ} (hs : 1 < s.re)
    (hρ : riemannXi ρ = 0) : (1 / (s - ρ)).re ≤ (deriv riemannXi s / riemannXi s).re := by
  obtain ⟨C, hC, hg⟩ := riemannXi_growth
  exact re_one_div_le_re_logDeriv_riemannXi_of_growth hC hg hs hρ

/-- `Re (ξ'/ξ (s)) ≥ 0` for `Re s > 1`. -/
private lemma re_logDeriv_riemannXi_nonneg {s : ℂ} (hs : 1 < s.re) :
    0 ≤ (deriv riemannXi s / riemannXi s).re := by
  obtain ⟨C, hC, hg⟩ := riemannXi_growth
  exact re_logDeriv_riemannXi_nonneg_of_growth hC hg hs

private lemma riemannXi_eq_zero_of_riemannZeta_eq_zero {ρ : ℂ} (h : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) : riemannXi ρ = 0 := by
  have hρ0 : ρ ≠ 0 := fun e => by rw [e] at h0; simp at h0
  have hρ1 : ρ ≠ 1 := fun e => riemannZeta_one_ne_zero (e ▸ h)
  rw [riemannXi_eq_mul_completedRiemannZeta hρ0 hρ1]
  have hΛ : completedRiemannZeta ρ = 0 := by
    have := riemannZeta_def_of_ne_zero hρ0
    rw [h, eq_comm, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 (Gammaℝ_ne_zero_of_re_pos h0)
  rw [hΛ, mul_zero]

private lemma logDeriv_riemannXi_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannXi s / riemannXi s = deriv riemannZeta s / riemannZeta s + 1 / (s - 1)
      + Complex.digamma (s / 2 + 1) / 2 - (Real.log Real.pi : ℂ) / 2 := by
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs0 : s ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  have hs1 : s ≠ 1 := fun e => by rw [e] at hs; norm_num at hs
  have heq : riemannXi =ᶠ[𝓝 s] fun z => z * (z - 1) / 2 * (Gammaℝ z * riemannZeta z) := by
    filter_upwards [hU.mem_nhds hs] with z hz
    have hz : 1 < z.re := hz
    have hz0 : z ≠ 0 := fun e => by rw [e] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun e => by rw [e] at hz; norm_num at hz
    rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1, riemannZeta_def_of_ne_zero hz0,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hval : riemannXi s = s * (s - 1) / 2 * (Gammaℝ s * riemannZeta s) := heq.eq_of_nhds
  rw [← logDeriv_apply, ← logDeriv_apply, logDeriv_apply, heq.deriv_eq, hval, ← logDeriv_apply]
  have hG0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hZ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hP0 : s * (s - 1) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) two_ne_zero
  have hs2 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m e
    have := congrArg Complex.re e
    simp only [Complex.div_re, Complex.neg_re, Complex.natCast_re] at this
    norm_num at this
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Complex.normSq_nonneg s]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdb : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact h1.const_cpow (Or.inl hπ)
  have hdc : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const 2
  have hb0 : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hc0 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs2
  have hGfun : Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
    funext Gammaℝ_def
  have hdcG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs2).comp s hdc.differentiableAt
  have hdG : DifferentiableAt ℂ Gammaℝ s := by
    rw [hGfun]; exact hdb.differentiableAt.mul hdcG
  have hdZ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hdP : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1) / 2) s := by fun_prop
  have hlogG : logDeriv Gammaℝ s = -(Complex.log Real.pi) / 2 + Complex.digamma (s / 2) / 2 := by
    rw [hGfun, logDeriv_fun_mul s hb0 hc0 hdb.differentiableAt hdcG, logDeriv_apply,
      hdb.deriv, hdc.logDeriv_Gamma hs2]
    field_simp
  have hlogP : logDeriv (fun z : ℂ => z * (z - 1) / 2) s = 1 / s + 1 / (s - 1) := by
    have hd : HasDerivAt (fun z : ℂ => z * (z - 1) / 2) ((2 * s - 1) / 2) s := by
      have h1 := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 2
      convert h1 using 1
      ring
    rw [logDeriv_apply, hd.deriv]
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
    ring
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1) / 2)
      (g := fun z => Gammaℝ z * riemannZeta z) s hP0 (mul_ne_zero hG0 hZ0) hdP (hdG.mul hdZ),
    logDeriv_fun_mul (f := Gammaℝ) (g := riemannZeta) s hG0 hZ0 hdG hdZ, hlogG, hlogP,
    logDeriv_apply]
  have hψ := Complex.digamma_apply_add_one (s / 2) hs2
  rw [hψ, ← Complex.ofReal_log Real.pi_pos.le]
  field_simp
  ring

/-- `ψ (x) ≤ log x` for real `x > 0`, from the convexity of `log Γ`. -/
private lemma deriv_Gamma_div_le_log {x : ℝ} (hx : 0 < x) :
    deriv Real.Gamma x / Real.Gamma x ≤ Real.log x := by
  have hU : ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro m h
    have : x ≤ 0 := by rw [h]; exact neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  have hΓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hdiff : DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
    (Real.differentiableAt_Gamma hU).log hΓ.ne'
  have h := Real.convexOn_log_Gamma.deriv_le_slope (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1)) (by linarith) hdiff
  rw [slope_def_field, show x + 1 - x = 1 by ring, div_one] at h
  simp only [Function.comp_apply] at h
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hΓ.ne', add_sub_cancel_right] at h
  have e : (Real.log ∘ Real.Gamma) = fun t => Real.log (Real.Gamma t) := rfl
  rw [e, Real.deriv_log_Gamma x hx] at h
  exact h

/-- One step of the integral comparison: `g (a + 1) ≤ H (a) - H (a + 1)` for
`g v = y² / (v (v² + y²))` and `H v = log (1 + y² / v²) / 2`. -/
private lemma sq_div_le_half_log_sub {y a : ℝ} (ha : 0 < a) :
    y ^ 2 / ((a + 1) * ((a + 1) ^ 2 + y ^ 2)) ≤
      Real.log (1 + y ^ 2 / a ^ 2) / 2 - Real.log (1 + y ^ 2 / (a + 1) ^ 2) / 2 := by
  set f : ℝ → ℝ := fun v => -(Real.log (1 + y ^ 2 / v ^ 2) / 2)
  have hderiv : ∀ v : ℝ, 0 < v → HasDerivAt f (y ^ 2 / (v * (v ^ 2 + y ^ 2))) v := by
    intro v hv
    have h1 : HasDerivAt (fun v : ℝ => 1 + y ^ 2 / v ^ 2) (-(2 * y ^ 2 / v ^ 3)) v := by
      have h0 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by
        simpa using hasDerivAt_pow 2 v
      have := (h0.inv (by positivity)).const_mul (y ^ 2) |>.const_add 1
      convert this using 1
      · funext w; simp [div_eq_mul_inv]
      · field_simp
    have hpos : 0 < 1 + y ^ 2 / v ^ 2 := by positivity
    have h2 := ((h1.log hpos.ne').div_const 2).neg
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := fun v hv =>
    (hderiv v (by linarith [hv.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a (a + 1))) := by
    rw [interior_Icc]
    exact fun v hv => (hderiv v (by linarith [hv.1])).differentiableAt.differentiableWithinAt
  have hle : ∀ v ∈ interior (Set.Icc a (a + 1)),
      y ^ 2 / ((a + 1) * ((a + 1) ^ 2 + y ^ 2)) ≤ deriv f v := by
    rw [interior_Icc]
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    rw [(hderiv v hv0).deriv]
    apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    have h1 : v ≤ a + 1 := hv.2.le
    have h2 : v ^ 2 + y ^ 2 ≤ (a + 1) ^ 2 + y ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have key := (convex_Icc a (a + 1)).mul_sub_le_image_sub_of_le_deriv hcont hdiff hle a
    ⟨le_refl _, by linarith⟩ (a + 1) ⟨by linarith, le_refl _⟩ (by linarith)
  simp only [f] at key
  linarith

/-- **Digamma bound.** `Re ψ (w) ≤ log ‖w‖ + 1 / Re w` for `Re w > 1`. -/
private lemma re_digamma_le {w : ℂ} (hw : 1 < w.re) :
    (Complex.digamma w).re ≤ Real.log ‖w‖ + 1 / w.re := by
  set x := w.re with hx
  set y := w.im with hy
  have hx0 : 0 < x := by linarith
  set g : ℕ → ℝ := fun j => y ^ 2 / ((x + j) * ((x + j) ^ 2 + y ^ 2))
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  -- the series for `Re ψ (w) - ψ (x)`
  have hxc : 1 < ((x : ℂ)).re := by simpa using hw
  have hS := (Complex.hasSum_digamma_series w hw).sub (Complex.hasSum_digamma_series (x : ℂ) hxc)
  have hS' := Complex.hasSum_re hS
  have hterm : ∀ j : ℕ, (Complex.digammaSeriesTerm j w - Complex.digammaSeriesTerm j (x : ℂ)).re =
      g j := by
    intro j
    have hxj : 0 < x + j := by positivity
    have e0 : Complex.digammaSeriesTerm j w - Complex.digammaSeriesTerm j (x : ℂ) =
        1 / ((j : ℂ) + x) - 1 / ((j : ℂ) + w) := by
      simp only [Complex.digammaSeriesTerm]; ring
    have e1 : (j : ℂ) + w = ⟨x + j, y⟩ := by
      apply Complex.ext
      · simp [x]; ring
      · simp [y]
    have e2 : (j : ℂ) + (x : ℂ) = ⟨x + j, 0⟩ := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [e0, e1, e2, Complex.sub_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
      Complex.normSq_mk, Complex.normSq_mk]
    simp only [g]
    have : (x + j) * (x + j) + y * y ≠ 0 := by
      have := mul_pos hxj hxj
      nlinarith [mul_self_nonneg y]
    field_simp
    ring
  simp only [hterm] at hS'
  -- partial sums of `g`
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), g j ≤
      g 0 + Real.log (1 + y ^ 2 / x ^ 2) / 2 - Real.log (1 + y ^ 2 / (x + n) ^ 2) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := sq_div_le_half_log_sub (y := y) (a := x + k) (by positivity)
      have e : g (k + 1) = y ^ 2 / ((x + k + 1) * ((x + k + 1) ^ 2 + y ^ 2)) := by
        simp only [g]; push_cast; ring_nf
      push_cast
      rw [e, show x + ((k : ℝ) + 1) = x + k + 1 by ring]
      linarith
  have hbound : ∑' j, g j ≤ g 0 + Real.log (1 + y ^ 2 / x ^ 2) / 2 := by
    apply Real.tsum_le_of_sum_range_le hg0
    intro n
    rcases n with _ | n
    · simp only [Finset.range_zero, Finset.sum_empty]
      have := hg0 0
      have : 0 ≤ Real.log (1 + y ^ 2 / x ^ 2) := Real.log_nonneg (by
        have : 0 ≤ y ^ 2 / x ^ 2 := by positivity
        linarith)
      linarith
    · have h1 := hpart n
      have h2 : 0 ≤ Real.log (1 + y ^ 2 / (x + n) ^ 2) := Real.log_nonneg (by
        have : 0 ≤ y ^ 2 / (x + n) ^ 2 := by positivity
        linarith)
      linarith
  -- `Re ψ (x) ≤ log x`
  have hψx : (Complex.digamma (x : ℂ)).re ≤ Real.log x := by
    rw [Complex.digamma_ofReal_of_pos x hx0, Complex.ofReal_re]
    exact deriv_Gamma_div_le_log hx0
  have hsum : (Complex.digamma w - Complex.digamma (x : ℂ)).re = ∑' j, g j := by
    have := hS'.tsum_eq
    rw [this]
    simp only [Complex.sub_re, Complex.add_re]
    ring
  have hnorm : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hlogw : Real.log ‖w‖ = Real.log x + Real.log (1 + y ^ 2 / x ^ 2) / 2 := by
    have hw0 : 0 < ‖w‖ := by
      apply norm_pos_iff.mpr
      intro h
      have : w.re = 0 := by rw [h]; simp
      linarith
    have e1 : 1 + y ^ 2 / x ^ 2 = ‖w‖ ^ 2 / x ^ 2 := by rw [hnorm]; field_simp
    rw [e1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hg0x : g 0 ≤ 1 / x := by
    simp only [g, Nat.cast_zero, add_zero]
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have : (Complex.digamma w).re = (Complex.digamma (x : ℂ)).re + ∑' j, g j := by
    rw [← hsum, Complex.sub_re]; ring
  rw [this, hlogw]
  linarith

/-- Real part of a term of the von Mangoldt `L`-series on a vertical line. -/
private lemma re_term_vonMangoldt (σ u : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ + u * I) n).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((σ : ℂ) + u * I) =
      (((n : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp ((u * Real.log n : ℝ) * I) := by
    rw [Complex.cpow_add _ _ hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnpos.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnpos.ne'),
      ← Complex.ofReal_log hnpos.le]
    push_cast
    ring_nf
  rw [hpow]
  have hv : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnpos σ
  have e : (ArithmeticFunction.vonMangoldt n : ℂ) /
      ((((n : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp ((u * Real.log n : ℝ) * I)) =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) *
        Complex.exp ((-(u * Real.log n) : ℝ) * I) := by
    rw [show ((-(u * Real.log n) : ℝ) : ℂ) * I = -(((u * Real.log n : ℝ) : ℂ) * I) by
        push_cast; ring,
      Complex.exp_neg]
    have := Complex.exp_ne_zero (((u * Real.log n : ℝ) : ℂ) * I)
    have hv' : (((n : ℝ) ^ σ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    push_cast
    field_simp
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- **The `5`–`8`–`4`–`1` inequality.** For real `σ > 1` and `t`,
`5 Re (-ζ'/ζ (σ)) + 8 Re (-ζ'/ζ (σ + i t)) + 4 Re (-ζ'/ζ (σ + 2 i t)) + Re (-ζ'/ζ (σ + 3 i t)) ≥ 0`,
since `5 + 8 cos θ + 4 cos 2θ + cos 3θ = 2 (1 + cos θ) (1 + 2 cos θ) ^ 2 ≥ 0`. -/
private lemma five_eight_four_one {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 5 * (-(deriv riemannZeta σ / riemannZeta σ)).re
      + 8 * (-(deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I))).re
      + 4 * (-(deriv riemannZeta (σ + 2 * t * I) / riemannZeta (σ + 2 * t * I))).re
      + (-(deriv riemannZeta (σ + 3 * t * I) / riemannZeta (σ + 3 * t * I))).re := by
  set Λ : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hL : ∀ u : ℝ, -(deriv riemannZeta ((σ : ℂ) + u * I) / riemannZeta ((σ : ℂ) + u * I)) =
      LSeries Λ (σ + u * I) := by
    intro u
    rw [← neg_div, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div]
    simpa using hσ
  have hsum : ∀ u : ℝ, LSeriesSummable Λ (σ + u * I) := fun u =>
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  have hre : ∀ u : ℝ, (LSeries Λ (σ + u * I)).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
    intro u
    rw [LSeries, Complex.re_tsum (hsum u)]
    exact tsum_congr fun n => re_term_vonMangoldt σ u n
  have hsr : ∀ u : ℝ, Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * Real.cos (u * Real.log n) := by
    intro u
    have := (Complex.reCLM.summable (hsum u))
    refine this.congr fun n => ?_
    simp only [Complex.reCLM_apply]
    exact re_term_vonMangoldt σ u n
  have hL0 : -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)) =
      LSeries Λ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    rw [← hL 0]; simp
  have e2 : (σ : ℂ) + 2 * t * I = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
  have e3 : (σ : ℂ) + 3 * t * I = (σ : ℂ) + ((3 * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e2, e3, hL0, hL t, hL (2 * t), hL (3 * t), hre 0, hre t, hre (2 * t), hre (3 * t),
    ← (hsr 0).tsum_mul_left, ← (hsr t).tsum_mul_left, ← (hsr (2 * t)).tsum_mul_left,
    ← ((hsr 0).mul_left 5).tsum_add ((hsr t).mul_left 8),
    ← (((hsr 0).mul_left 5).add ((hsr t).mul_left 8)).tsum_add ((hsr (2 * t)).mul_left 4),
    ← ((((hsr 0).mul_left 5).add ((hsr t).mul_left 8)).add ((hsr (2 * t)).mul_left 4)).tsum_add
      (hsr (3 * t))]
  refine tsum_nonneg fun n => ?_
  set θ := t * Real.log n
  have hq : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have h2 : Real.cos (2 * t * Real.log n) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [show 2 * t * Real.log n = 2 * θ by ring, Real.cos_two_mul]
  have h3 : Real.cos (3 * t * Real.log n) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    rw [show 3 * t * Real.log n = 3 * θ by ring, Real.cos_three_mul]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [h2, h3]
  have hc := Real.neg_one_le_cos θ
  have hp : 0 ≤ 5 + 8 * Real.cos θ + 4 * (2 * Real.cos θ ^ 2 - 1)
      + (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) := by
    have : 5 + 8 * Real.cos θ + 4 * (2 * Real.cos θ ^ 2 - 1) + (4 * Real.cos θ ^ 3 - 3 * Real.cos θ)
        = (1 + Real.cos θ) * (1 + 2 * Real.cos θ) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [mul_nonneg hq hp]

/-- `-Re ζ'/ζ (σ) ≤ 1 / (σ - 1)` for `1 < σ ≤ 2`. -/
private lemma neg_re_logDeriv_riemannZeta_real_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    -(deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / (σ - 1) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hf := logDeriv_riemannXi_eq hs
  have hpos := re_logDeriv_riemannXi_nonneg hs
  have hψ : (Complex.digamma ((σ : ℂ) / 2 + 1)).re ≤ Real.log 2 := by
    have e : (σ : ℂ) / 2 + 1 = ((σ / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.digamma_ofReal_of_pos _ (by linarith), Complex.ofReal_re]
    exact (deriv_Gamma_div_le_log (by linarith)).trans
      (Real.log_le_log (by linarith) (by linarith))
  have hπ : Real.log 2 ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have h1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have key : deriv riemannZeta σ / riemannZeta σ = deriv riemannXi σ / riemannXi σ
      - 1 / ((σ : ℂ) - 1) - Complex.digamma ((σ : ℂ) / 2 + 1) / 2
      + (Real.log Real.pi : ℂ) / 2 := by
    rw [hf]; ring
  have hre2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by simp
  rw [key]
  simp only [Complex.sub_re, Complex.add_re, hre2, h1, Complex.ofReal_re]
  linarith

/-- `log 3 ≥ 2 log 2 - 1 / 3`. -/
private lemma log_three_ge : 2 * Real.log 2 - 1 / 3 ≤ Real.log 3 := by
  have h1 : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (4 / 3) = Real.log 4 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  linarith

/-- `-Re ζ'/ζ (σ + i y) ≤ log |y| / 2 + 1 / 8` for `1 < σ ≤ 2`, `|y| ≥ 2`, improved by
`1 / (σ - β)` when `β + i y` is a zero of `ζ` with `β > 0`. -/
private lemma neg_re_logDeriv_riemannZeta_le {σ y : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2)
    (hy : 2 ≤ |y|) :
    -(deriv riemannZeta (σ + y * I) / riemannZeta (σ + y * I)).re ≤ Real.log |y| / 2 + 1 / 8 ∧
    ∀ β : ℝ, 0 < β → riemannZeta (β + y * I) = 0 →
      -(deriv riemannZeta (σ + y * I) / riemannZeta (σ + y * I)).re ≤
        Real.log |y| / 2 + 1 / 8 - 1 / (σ - β) := by
  set s : ℂ := σ + y * I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; exact hσ
  have hf := logDeriv_riemannXi_eq hs
  have hre2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by simp
  have key : deriv riemannZeta s / riemannZeta s = deriv riemannXi s / riemannXi s
      - 1 / (s - 1) - Complex.digamma (s / 2 + 1) / 2 + (Real.log Real.pi : ℂ) / 2 := by
    rw [hf]; ring
  have hy2 : 4 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  -- the pole term
  have hpole : (1 / (s - 1)).re ≤ 1 / 4 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hsre, hsim,
      sub_zero]
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  -- the digamma term
  set w : ℂ := s / 2 + 1 with hw
  have hwre : w.re = σ / 2 + 1 := by simp [w, hsre]
  have hwim : w.im = y / 2 := by simp [w, hsim]
  have hψ := re_digamma_le (w := w) (by rw [hwre]; linarith)
  have hwnorm : ‖w‖ ≤ 9 / 8 * |y| := by
    have h1 : ‖w‖ ^ 2 = (σ / 2 + 1) ^ 2 + (y / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwre, hwim]; ring
    have h2 : ‖w‖ ^ 2 ≤ (9 / 8 * |y|) ^ 2 := by
      rw [h1]; nlinarith [sq_abs y]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2
  have hy0 : 0 < |y| := by linarith
  have hlogw : Real.log ‖w‖ ≤ Real.log |y| + 1 / 8 := by
    have hw0 : 0 < ‖w‖ := by
      apply norm_pos_iff.mpr
      intro h
      have := congrArg Complex.re h
      rw [hwre] at this
      simp at this
      linarith
    have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    calc Real.log ‖w‖ ≤ Real.log (9 / 8 * |y|) := Real.log_le_log hw0 hwnorm
      _ = Real.log (9 / 8) + Real.log |y| := Real.log_mul (by norm_num) hy0.ne'
      _ ≤ Real.log |y| + 1 / 8 := by linarith
  have hinv : 1 / w.re ≤ 2 / 3 := by
    rw [hwre, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hπ : 2 * Real.log 2 - 1 / 3 ≤ Real.log Real.pi :=
    log_three_ge.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three]))
  have hl2 := Real.log_two_gt_d9
  have hA := re_logDeriv_riemannXi_nonneg hs
  constructor
  · rw [key]
    simp only [Complex.sub_re, Complex.add_re, hre2, Complex.ofReal_re]
    linarith
  · intro β hβ hζ
    have hρ : riemannXi (β + y * I) = 0 :=
      riemannXi_eq_zero_of_riemannZeta_eq_zero hζ (by simpa using hβ)
    have hB := re_one_div_le_re_logDeriv_riemannXi hs hρ
    have e : (1 / (s - (β + y * I))).re = 1 / (σ - β) := by
      rw [show s - (β + y * I) = ((σ - β : ℝ) : ℂ) by simp only [s]; push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [e] at hB
    rw [key]
    simp only [Complex.sub_re, Complex.add_re, hre2, Complex.ofReal_re]
    linarith

/-- The closing real inequality. -/
private lemma final_arith {L β : ℝ} (hL : Real.log 2 ≤ L) (hβ : β < 1)
    (H : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 8 / (σ - β) ≤ 5 / (σ - 1) + 13 / 2 * L + 15 / 4) :
    β ≤ 1 - 1 / (34.82 * L) := by
  have hl2 := Real.log_two_gt_d9
  have hL0 : 0.69 < L := by linarith
  set Λ := L + 15 / 26 with hΛdef
  have hΛ : 0 < Λ := by linarith
  set σ := 1 + 1 / (5 * Λ) with hσdef
  have hpos : 0 < 1 / (5 * Λ) := by positivity
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by
    have : 1 / (5 * Λ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h := H σ hσ1 hσ2
  have e1 : 5 / (σ - 1) = 25 * Λ := by
    rw [hσdef, add_sub_cancel_left]; field_simp; ring
  rw [e1] at h
  have hσβ : 0 < σ - β := by linarith
  have h' : 8 / (σ - β) ≤ 63 / 2 * Λ := by rw [hΛdef] at h ⊢; linarith
  have h'' : 16 / (63 * Λ) ≤ σ - β := by
    rw [div_le_iff₀ hσβ] at h'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : 1 / (34.82 * L) ≤ 17 / (315 * Λ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hΛdef]
    nlinarith
  have e2 : 17 / (315 * Λ) = 16 / (63 * Λ) - 1 / (5 * Λ) := by field_simp; ring
  rw [hσdef] at h''
  linarith

/-- The zero-free region with constant `34.82`. -/
private lemma isAdmissibleConstant_3482 : IsAdmissibleConstant 34.82 := by
  refine ⟨by norm_num, fun s hs hζ => ?_⟩
  obtain ⟨h2, hlt⟩ := hs
  unfold classicalZeroFreeThreshold at hlt
  set t := s.im with ht
  set β := s.re with hβ
  set L := Real.log |t| with hLdef
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hLpos : 0 < L := by linarith
  have hβ1 : β < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hζ
  have hβ0 : 0 < β := by
    have : 1 / (34.82 * L) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hs_eq : s = (β : ℂ) + t * I := (Complex.re_add_im s).symm
  have hζ' : riemannZeta ((β : ℂ) + t * I) = 0 := by rw [← hs_eq]; exact hζ
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at h2; norm_num at h2
  have hl2t : Real.log |2 * t| = Real.log 2 + L := by
    rw [abs_mul, abs_two, Real.log_mul (by norm_num) (abs_ne_zero.mpr ht0)]
  have hl3t : Real.log |3 * t| = Real.log 3 + L := by
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num, Real.log_mul (by norm_num) (abs_ne_zero.mpr ht0)]
  have H : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → 8 / (σ - β) ≤ 5 / (σ - 1) + 13 / 2 * L + 15 / 4 := by
    intro σ hσ1 hσ2
    have h841 := five_eight_four_one (σ := σ) (t := t) hσ1
    have hr := neg_re_logDeriv_riemannZeta_real_le hσ1 hσ2
    have ht1 := (neg_re_logDeriv_riemannZeta_le (y := t) hσ1 hσ2 h2).2 β hβ0 hζ'
    have ht2 := (neg_re_logDeriv_riemannZeta_le (y := 2 * t) hσ1 hσ2
      (by rw [abs_mul, abs_two]; linarith)).1
    have ht3 := (neg_re_logDeriv_riemannZeta_le (y := 3 * t) hσ1 hσ2
      (by rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; linarith)).1
    rw [hl2t] at ht2
    rw [hl3t] at ht3
    have e2 : ((2 * t : ℝ) : ℂ) = 2 * (t : ℂ) := by push_cast; ring
    have e3 : ((3 * t : ℝ) : ℂ) = 3 * (t : ℂ) := by push_cast; ring
    rw [e2] at ht2
    rw [e3] at ht3
    simp only [Complex.neg_re] at h841
    have hσβ : 0 < σ - β := by linarith
    have hσ1' : 0 < σ - 1 := by linarith
    have e5 : 5 * (1 / (σ - 1)) = 5 / (σ - 1) := by ring
    have e8 : 8 * (1 / (σ - β)) = 8 / (σ - β) := by ring
    nlinarith
  have hfin := final_arith hL hβ1 H
  linarith

/--
The statement that `classicalZeroFreeRegionConstant ≤ 34.82` (`upperBound_dlVP1899`).

Mossinghoff and Trudgian (2015, §1) write (reference number omitted) that "de la Vallée Poussin
established in 1899 that ζ(s) ≠ 0 in a region of the form σ > 1 − 1/(R₀ log|t|), where R₀ is a
particular constant and |t| is sufficiently large", and list his value as R₀ = 30.4679 (Table 1).
Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) show "that the zeta-function has
no zeros in the region σ ≥ 1 − 1/(5.558691 log|t|) for |t| ≥ 2".

Source: C. J. de la Vallée Poussin, Sur la fonction ζ(s) de Riemann et le nombre des nombres
premiers inférieurs à une limite donnée, Mém. Couronnés Acad. Roy. Belgique 59 (1899), 1–74; M. J.
Mossinghoff and T. S. Trudgian, Nonnegative trigonometric polynomials and a zero-free region for the
Riemann zeta-function, J. Number Theory 157 (2015), 329–349,
https://doi.org/10.1016/j.jnt.2015.05.010, §1 and Table 1 (quoted from arXiv:1410.3926); M. J.
Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function,
Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y.
-/
theorem upperBound_dlVP1899_holds : upperBound_dlVP1899 :=
  csInf_le ⟨0, fun _ hR => hR.1.le⟩ isAdmissibleConstant_3482

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
