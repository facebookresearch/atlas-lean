/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.KFull
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.Analysis.PerronKernel
import MathlibExt.NumberTheory.ArithmeticFunction.Internal.SquarefulTwoPowOmegaZetaBounds
import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmega
import MathlibExt.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq
import MathlibExt.NumberTheory.ShiftedZetaMoments.ZetaDisks

/-!
# The sum of `2 ^ ω(n)` over squareful `n`

For sufficiently large half-integers `x = m + 1 / 2`, we move a truncated Perron integral from
real part `1` to `1 / 4 + 1 / log x` at a height `x ^ 10 < T < 2 * x ^ 10`. The double poles at
`1 / 2` and `1 / 3` give the main terms. On the new line the fourth-moment bound for `ζ` controls
the integral; on the horizontal sides, a height where `ζ` is small bounds `ζ(2s)`, and the
Euler–Maclaurin expansion bounds `ζ(3s)`. Since `1 / ζ(4s)` is only needed where `re (4s) > 1`,
no zero-free region is used. We pass to large real `x` by using `⌊x⌋₊ + 1 / 2`.

The result is Theorem 1 of Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24 (2024), Article A110.
This formalization makes no claim of independence or priority.
-/

open Complex

namespace MetaMathlibExt
namespace SquarefulTwoPowOmegaAsymptotic

open Internal

noncomputable section

open Classical in
/-- The weight `2 ^ ω(n)` on squareful `n` and `0` elsewhere, as a real number. -/
private def f (n : ℕ) : ℝ :=
  if Nat.IsKFull 2 n then (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n else 0

open Classical in
private def fC (n : ℕ) : ℂ :=
  if Nat.IsKFull 2 n then (2 : ℂ) ^ ArithmeticFunction.cardDistinctFactors n else 0

private lemma fC_eq (n : ℕ) : fC n = (f n : ℂ) := by
  unfold fC f
  split_ifs <;> push_cast <;> rfl

private lemma f_nonneg (n : ℕ) : 0 ≤ f n := by
  unfold f
  split_ifs <;> positivity

/-- The coefficients of the remainder Dirichlet series in the coarse zeta factorization. -/
private def hc : ℕ → ℂ := squareful_two_pow_omega_LSeries_eq_zeta_quotient_five.choose

private lemma hc_summable {s : ℂ} (hs : 1 / 5 < s.re) : LSeriesSummable hc s :=
  squareful_two_pow_omega_LSeries_eq_zeta_quotient_five.choose_spec.1 s hs

private def H (s : ℂ) : ℂ := LSeries hc s

private def Φ (s : ℂ) : ℂ :=
  riemannZeta (2 * s) ^ 2 * riemannZeta (3 * s) ^ 2 / riemannZeta (4 * s) * H s

private lemma LSeries_fC {s : ℂ} (hs : 1 / 2 < s.re) : LSeries fC s = Φ s :=
  squareful_two_pow_omega_LSeries_eq_zeta_quotient_five.choose_spec.2 s hs

private lemma summable_fC {s : ℂ} (hs : 1 / 2 < s.re) : LSeriesSummable fC s :=
  Internal.summable_fC hs

/-- The factor independent of `x` in the numerator `V s * (x : ℂ) ^ s` after extracting the two
squared denominators. -/
private def V (s : ℂ) : ℂ :=
  riemannZeta₁ (2 * s) ^ 2 * riemannZeta₁ (3 * s) ^ 2 * H s / (36 * riemannZeta (4 * s) * s)

/-- The Perron integrand. -/
private def itg (x : ℝ) (s : ℂ) : ℂ := Φ s * (x : ℂ) ^ s / s

/-- The integral over the boundary of the rectangle `[σ₁, 1] × [-T, T]`. -/
private def bd (σ₁ T : ℝ) (g : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in σ₁..1, g (x + (-T : ℝ) * I)) - (∫ x : ℝ in σ₁..1, g (x + (T : ℝ) * I)) +
    I * (∫ y : ℝ in (-T)..T, g ((1 : ℝ) + y * I)) - I * ∫ y : ℝ in (-T)..T, g (σ₁ + y * I)

/-! ## Residues on the rectangle -/

/-- The half-plane `re s > 1 / 4` without the two poles. -/
private def W : Set ℂ := {s | 1 / 4 < s.re ∧ s ≠ 1 / 2 ∧ s ≠ 1 / 3}

private structure BdInt (σ₁ T : ℝ) (g : ℂ → ℂ) : Prop where
  bot : IntervalIntegrable (fun x : ℝ => g (x + (-T : ℝ) * I)) MeasureTheory.volume σ₁ 1
  top : IntervalIntegrable (fun x : ℝ => g (x + (T : ℝ) * I)) MeasureTheory.volume σ₁ 1
  right : IntervalIntegrable (fun y : ℝ => g ((1 : ℝ) + y * I)) MeasureTheory.volume (-T) T
  left : IntervalIntegrable (fun y : ℝ => g (σ₁ + y * I)) MeasureTheory.volume (-T) T

section Rect

variable {σ₁ T : ℝ}

private lemma le_of_mem_uIcc (h₂ : σ₁ < 1 / 3) {x : ℝ} (hx : x ∈ Set.uIcc σ₁ 1) : σ₁ ≤ x := by
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact hx.1

private lemma mem_W_horiz (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) {x : ℝ}
    (hx : x ∈ Set.uIcc σ₁ 1) {y : ℝ} (hy : y ≠ 0) : (x : ℂ) + (y : ℂ) * I ∈ W := by
  have hx' := le_of_mem_uIcc h₂ hx
  refine ⟨by simp; linarith, fun h => hy ?_, fun h => hy ?_⟩ <;>
  · have := congrArg Complex.im h
    simpa using this

private lemma mem_W_vert {c : ℝ} (hc : 1 / 4 < c) (h2 : c ≠ 1 / 2) (h3 : c ≠ 1 / 3) (y : ℝ) :
    (c : ℂ) + (y : ℂ) * I ∈ W := by
  refine ⟨by simpa using hc, fun h => h2 ?_, fun h => h3 ?_⟩
  · have := congrArg Complex.re h
    norm_num at this
    exact this
  · have := congrArg Complex.re h
    norm_num at this
    exact this

private lemma bdInt_of_continuousOn (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    {g : ℂ → ℂ} (hg : ContinuousOn g W) : BdInt σ₁ T g where
  bot := ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
      fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * I).continuousOn
    fun x hx => mem_W_horiz h₁ h₂ hx (by linarith))
  top := ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
      fun x : ℝ => (x : ℂ) + ((T : ℝ) : ℂ) * I).continuousOn
    fun x hx => mem_W_horiz h₁ h₂ hx (by linarith))
  right := ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
      fun y : ℝ => ((1 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn
    fun y _ => mem_W_vert (by norm_num) (by norm_num) (by norm_num) y)
  left := ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
      fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I).continuousOn
    fun y _ => mem_W_vert h₁ (by linarith) (by linarith) y)

private lemma BdInt.const_mul {g : ℂ → ℂ} (h : BdInt σ₁ T g) (c : ℂ) :
    BdInt σ₁ T (fun s => c * g s) :=
  ⟨h.bot.const_mul c, h.top.const_mul c, h.right.const_mul c, h.left.const_mul c⟩

private lemma BdInt.add {g₁ g₂ : ℂ → ℂ} (h₁ : BdInt σ₁ T g₁) (h₂ : BdInt σ₁ T g₂) :
    BdInt σ₁ T (fun s => g₁ s + g₂ s) :=
  ⟨h₁.bot.add h₂.bot, h₁.top.add h₂.top, h₁.right.add h₂.right, h₁.left.add h₂.left⟩

private lemma bd_add {g₁ g₂ : ℂ → ℂ} (h₁ : BdInt σ₁ T g₁) (h₂ : BdInt σ₁ T g₂) :
    bd σ₁ T (fun s => g₁ s + g₂ s) = bd σ₁ T g₁ + bd σ₁ T g₂ := by
  simp only [bd]
  rw [intervalIntegral.integral_add h₁.bot h₂.bot, intervalIntegral.integral_add h₁.top h₂.top,
    intervalIntegral.integral_add h₁.right h₂.right, intervalIntegral.integral_add h₁.left h₂.left]
  ring

private lemma bd_const_mul (c : ℂ) (g : ℂ → ℂ) :
    bd σ₁ T (fun s => c * g s) = c * bd σ₁ T g := by
  simp only [bd, intervalIntegral.integral_const_mul]
  ring

private lemma bd_congr (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T) {g₁ g₂ : ℂ → ℂ}
    (h : ∀ s ∈ W, g₁ s = g₂ s) : bd σ₁ T g₁ = bd σ₁ T g₂ := by
  have e1 : (∫ x : ℝ in σ₁..1, g₁ (x + (-T : ℝ) * I)) = ∫ x : ℝ in σ₁..1, g₂ (x + (-T : ℝ) * I) :=
    intervalIntegral.integral_congr fun x hx => h _ (mem_W_horiz h₁ h₂ hx (by linarith))
  have e2 : (∫ x : ℝ in σ₁..1, g₁ (x + (T : ℝ) * I)) = ∫ x : ℝ in σ₁..1, g₂ (x + (T : ℝ) * I) :=
    intervalIntegral.integral_congr fun x hx => h _ (mem_W_horiz h₁ h₂ hx (by linarith))
  have e3 : (∫ y : ℝ in (-T)..T, g₁ ((1 : ℝ) + y * I)) =
      ∫ y : ℝ in (-T)..T, g₂ ((1 : ℝ) + y * I) :=
    intervalIntegral.integral_congr fun y _ =>
      h _ (mem_W_vert (by norm_num) (by norm_num) (by norm_num) y)
  have e4 : (∫ y : ℝ in (-T)..T, g₁ (σ₁ + y * I)) = ∫ y : ℝ in (-T)..T, g₂ (σ₁ + y * I) :=
    intervalIntegral.integral_congr fun y _ => h _ (mem_W_vert h₁ (by linarith) (by linarith) y)
  simp only [bd, e1, e2, e3, e4]

private lemma bd_eq_zero (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {s | 1 / 4 < s.re}) : bd σ₁ T g = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨σ₁, -T⟩ ⟨1, T⟩
    (hg.mono fun s hs => by
      have := le_of_mem_uIcc h₂ (show s.re ∈ Set.uIcc σ₁ 1 from (Complex.mem_reProdIm.mp hs).1)
      change 1 / 4 < s.re
      linarith)
  simpa [bd, smul_eq_mul] using h

private lemma bd_eq_zero_of_hasDerivAt (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    {P g : ℂ → ℂ} (hP : ∀ s ∈ W, HasDerivAt P (g s) s) (hg : ContinuousOn g W) :
    bd σ₁ T g = 0 := by
  have hb := bdInt_of_continuousOn h₁ h₂ hT hg
  have horiz : ∀ y : ℝ, y ≠ 0 → ∫ x : ℝ in σ₁..1, g (x + y * I) =
      P ((1 : ℝ) + y * I) - P (σ₁ + y * I) := by
    intro y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => P (x + y * I)) ?_ ?_
    · intro x hx
      exact ((hP _ (mem_W_horiz h₁ h₂ hx hy)).comp_add_const (x : ℂ) (y * I)).comp_ofReal
    · exact ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
        fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
        fun x hx => mem_W_horiz h₁ h₂ hx hy)
  have vert : ∀ c : ℝ, 1 / 4 < c → c ≠ 1 / 2 → c ≠ 1 / 3 →
      I * ∫ y : ℝ in (-T)..T, g (c + y * I) = P (c + (T : ℝ) * I) - P (c + (-T : ℝ) * I) := by
    intro c hc h2 h3
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => P (c + y * I)) ?_ ?_
    · intro y _
      have hl : HasDerivAt (fun y : ℝ => (c : ℂ) + (y : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)
      exact ((hP _ (mem_W_vert hc h2 h3 y)).comp y hl).congr_deriv (mul_comm _ _)
    · exact (ContinuousOn.intervalIntegrable (hg.comp (by fun_prop : Continuous
        fun y : ℝ => (c : ℂ) + (y : ℂ) * I).continuousOn
        fun y _ => mem_W_vert hc h2 h3 y)).const_mul I
  have e1 := horiz (-T) (by linarith)
  have e2 := horiz T (by linarith)
  have e3 := vert 1 (by norm_num) (by norm_num) (by norm_num)
  have e4 := vert σ₁ h₁ (by linarith) (by linarith)
  simp only [bd]
  rw [e1, e2, e3, e4]
  ring

private lemma bd_inv_sub {p : ℝ} (hp₁ : σ₁ < p) (hp₂ : p < 1) (hT : 0 < T) :
    bd σ₁ T (fun s => 1 / (s - p)) = 2 * Real.pi * I := by
  have h := PerronKernel.boundary_rect_one_div (a := σ₁ - p) (b := 1 - p) (T := T)
    (by linarith) (by linarith) hT
  rw [← h]
  simp only [bd]
  have e1 : (∫ x : ℝ in σ₁..1, 1 / ((x : ℂ) + ((-T : ℝ) : ℂ) * I - p)) =
      ∫ x : ℝ in (σ₁ - p)..(1 - p), (1 : ℂ) / (x + -T * I) := by
    rw [← intervalIntegral.integral_comp_sub_right]
    congr 1
    funext x
    push_cast
    ring_nf
  have e2 : (∫ x : ℝ in σ₁..1, 1 / ((x : ℂ) + ((T : ℝ) : ℂ) * I - p)) =
      ∫ x : ℝ in (σ₁ - p)..(1 - p), (1 : ℂ) / (x + T * I) := by
    rw [← intervalIntegral.integral_comp_sub_right]
    congr 1
    funext x
    push_cast
    ring_nf
  have e3 : (∫ y : ℝ in (-T)..T, 1 / (((1 : ℝ) : ℂ) + (y : ℂ) * I - p)) =
      ∫ y : ℝ in (-T)..T, (1 : ℂ) / (((1 - p : ℝ) : ℂ) + y * I) := by
    congr 1
    funext y
    push_cast
    ring_nf
  have e4 : (∫ y : ℝ in (-T)..T, 1 / ((σ₁ : ℂ) + (y : ℂ) * I - p)) =
      ∫ y : ℝ in (-T)..T, (1 : ℂ) / (((σ₁ - p : ℝ) : ℂ) + y * I) := by
    congr 1
    funext y
    push_cast
    ring_nf
  rw [e1, e2, e3, e4]
  ring

private lemma bd_inv_sub_sq {p : ℝ} (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    (hp : p = 1 / 2 ∨ p = 1 / 3) : bd σ₁ T (fun s => 1 / (s - p) ^ 2) = 0 := by
  have hne : ∀ s ∈ W, s - p ≠ 0 := by
    intro s hs h
    rw [sub_eq_zero] at h
    rcases hp with rfl | rfl
    · exact hs.2.1 (by rw [h]; push_cast; ring)
    · exact hs.2.2 (by rw [h]; push_cast; ring)
  apply bd_eq_zero_of_hasDerivAt h₁ h₂ hT (P := fun s => -(s - p)⁻¹)
  · intro s hs
    have h := (((hasDerivAt_id s).sub_const (p : ℂ)).inv (hne s hs)).neg
    simp only [id] at h
    convert h using 1
    ring
  · intro s hs
    exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (hne s hs))).continuousWithinAt

private lemma W_subset : W ⊆ {s : ℂ | 1 / 4 < s.re} := fun _ hs => hs.1

private lemma bd_div_sub {p : ℝ} (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    (hp : p = 1 / 2 ∨ p = 1 / 3) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q {s | 1 / 4 < s.re}) :
    bd σ₁ T (fun s => Q s / (s - p)) = 2 * Real.pi * I * Q p := by
  have hU : {s : ℂ | 1 / 4 < s.re} ∈ nhds (p : ℂ) := by
    apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    change 1 / 4 < (p : ℂ).re
    rcases hp with rfl | rfl <;> norm_num
  have hd := (Complex.differentiableOn_dslope hU).mpr hQ
  have hne : ∀ s ∈ W, s ≠ p := by
    intro s hs h
    rcases hp with rfl | rfl
    · exact hs.2.1 (by rw [h]; push_cast; ring)
    · exact hs.2.2 (by rw [h]; push_cast; ring)
  have hpσ : σ₁ < p := by rcases hp with rfl | rfl <;> linarith
  have hp1 : p < 1 := by rcases hp with rfl | rfl <;> norm_num
  rw [bd_congr h₁ h₂ hT (g₂ := fun s => Q p * (1 / (s - p)) + dslope Q p s) fun s hs => by
    rw [dslope_of_ne _ (hne s hs), slope_def_field]
    have := sub_ne_zero.mpr (hne s hs)
    field_simp
    ring]
  rw [bd_add (bdInt_of_continuousOn h₁ h₂ hT ?_) (bdInt_of_continuousOn h₁ h₂ hT
    (hd.continuousOn.mono W_subset)), bd_const_mul, bd_inv_sub hpσ hp1 hT, bd_eq_zero h₁ h₂ hd]
  · ring
  · intro s hs
    exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hne s hs)))).continuousWithinAt

private lemma bd_div_sub_sq {p : ℝ} (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    (hp : p = 1 / 2 ∨ p = 1 / 3) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q {s | 1 / 4 < s.re}) :
    bd σ₁ T (fun s => Q s / (s - p) ^ 2) = 2 * Real.pi * I * deriv Q p := by
  have hU : {s : ℂ | 1 / 4 < s.re} ∈ nhds (p : ℂ) := by
    apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    change 1 / 4 < (p : ℂ).re
    rcases hp with rfl | rfl <;> norm_num
  have hd := (Complex.differentiableOn_dslope hU).mpr hQ
  have hne : ∀ s ∈ W, s ≠ p := by
    intro s hs h
    rcases hp with rfl | rfl
    · exact hs.2.1 (by rw [h]; push_cast; ring)
    · exact hs.2.2 (by rw [h]; push_cast; ring)
  rw [bd_congr h₁ h₂ hT (g₂ := fun s => Q p * (1 / (s - p) ^ 2) + dslope Q p s / (s - p))
    fun s hs => by
      rw [dslope_of_ne _ (hne s hs), slope_def_field]
      have := sub_ne_zero.mpr (hne s hs)
      field_simp
      ring]
  rw [bd_add (bdInt_of_continuousOn h₁ h₂ hT ?_) (bdInt_of_continuousOn h₁ h₂ hT ?_),
    bd_const_mul, bd_inv_sub_sq h₁ h₂ hT hp, bd_div_sub h₁ h₂ hT hp hd, dslope_same]
  · ring
  · intro s hs
    exact (continuousAt_const.mul (continuousAt_const.div
      ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr (hne s hs))))).continuousWithinAt
  · intro s hs
    exact ((hd.differentiableAt (hU' s hs)).continuousAt.div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (hne s hs))).continuousWithinAt
where hU' (s : ℂ) (hs : s ∈ W) : {s : ℂ | 1 / 4 < s.re} ∈ nhds s :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1

private lemma bd_residues (h₁ : 1 / 4 < σ₁) (h₂ : σ₁ < 1 / 3) (hT : 0 < T)
    {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q {s | 1 / 4 < s.re}) :
    bd σ₁ T (fun s => Q s / ((s - 1 / 2) ^ 2 * (s - 1 / 3) ^ 2)) =
      2 * Real.pi * I * (36 * deriv Q (1 / 2) - 432 * Q (1 / 2) + 36 * deriv Q (1 / 3) +
        432 * Q (1 / 3)) := by
  have ha : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have hb : ((1 / 3 : ℝ) : ℂ) = 1 / 3 := by push_cast; ring
  have hU' (s : ℂ) (hs : s ∈ W) : {s : ℂ | 1 / 4 < s.re} ∈ nhds s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1
  have hc : ∀ (p : ℝ) (k : ℕ), (p = 1 / 2 ∨ p = 1 / 3) →
      ContinuousOn (fun s => Q s / (s - p) ^ k) W := by
    intro p k hp s hs
    have hne : s - p ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rcases hp with rfl | rfl
      · exact hs.2.1 (by rw [h]; push_cast; ring)
      · exact hs.2.2 (by rw [h]; push_cast; ring)
    exact ((hQ.differentiableAt (hU' s hs)).continuousAt.div
      ((continuousAt_id.sub continuousAt_const).pow k) (pow_ne_zero k hne)).continuousWithinAt
  have i1 := bdInt_of_continuousOn h₁ h₂ hT (hc (1 / 2) 2 (Or.inl rfl))
  have i2 := bdInt_of_continuousOn h₁ h₂ hT (hc (1 / 2) 1 (Or.inl rfl))
  have i3 := bdInt_of_continuousOn h₁ h₂ hT (hc (1 / 3) 2 (Or.inr rfl))
  have i4 := bdInt_of_continuousOn h₁ h₂ hT (hc (1 / 3) 1 (Or.inr rfl))
  have r1 := bd_div_sub_sq h₁ h₂ hT (Or.inl rfl) hQ (p := 1 / 2)
  have r2 := bd_div_sub h₁ h₂ hT (Or.inl rfl) hQ (p := 1 / 2)
  have r3 := bd_div_sub_sq h₁ h₂ hT (Or.inr rfl) hQ (p := 1 / 3)
  have r4 := bd_div_sub h₁ h₂ hT (Or.inr rfl) hQ (p := 1 / 3)
  simp only [pow_one] at i2 i4
  rw [ha] at r1 r2 i1 i2
  rw [hb] at r3 r4 i3 i4
  rw [bd_congr h₁ h₂ hT (g₂ := fun s => (36 * (Q s / (s - 1 / 2) ^ 2) +
      (-432) * (Q s / (s - 1 / 2))) + (36 * (Q s / (s - 1 / 3) ^ 2) + 432 * (Q s / (s - 1 / 3))))
    fun s hs => by
      have key : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → v = u + 1 / 6 → ∀ q : ℂ, q / (u ^ 2 * v ^ 2) =
          36 * (q / u ^ 2) + (-432) * (q / u) + (36 * (q / v ^ 2) + 432 * (q / v)) := by
        intro u v hu hv huv q
        field_simp
        subst huv
        ring
      exact key _ _ (sub_ne_zero.mpr hs.2.1) (sub_ne_zero.mpr hs.2.2) (by ring) (Q s)]
  rw [bd_add ((i1.const_mul 36).add (i2.const_mul (-432))) ((i3.const_mul 36).add
    (i4.const_mul 432)), bd_add (i1.const_mul 36) (i2.const_mul (-432)),
    bd_add (i3.const_mul 36) (i4.const_mul 432), bd_const_mul, bd_const_mul, bd_const_mul,
    bd_const_mul, r1, r2, r3, r4]
  ring

end Rect

/-! ## The integrand -/

private lemma abscissa_hc : LSeries.abscissaOfAbsConv hc ≤ ((1 / 5 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    hc_summable (by simpa using hy)

private lemma H_differentiableOn : DifferentiableOn ℂ H {s | 1 / 4 < s.re} :=
  (LSeries_differentiableOn hc).mono fun s hs => by
    change LSeries.abscissaOfAbsConv hc < (s.re : EReal)
    refine abscissa_hc.trans_lt ?_
    have : (1 / 5 : ℝ) < s.re := by
      have : (1 / 4 : ℝ) < s.re := hs
      linarith
    exact_mod_cast this

private lemma four_mul_re {s : ℂ} (hs : 1 / 4 < s.re) : 1 < (4 * s).re := by
  have : (4 * s).re = 4 * s.re := by simp
  rw [this]
  linarith

private lemma zeta_four_ne_zero {s : ℂ} (hs : 1 / 4 < s.re) : riemannZeta (4 * s) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (four_mul_re hs)

private lemma ne_zero_of_re {s : ℂ} (hs : 1 / 4 < s.re) : s ≠ 0 := by
  rintro rfl
  norm_num at hs

private lemma V_differentiableOn : DifferentiableOn ℂ V {s | 1 / 4 < s.re} := by
  intro s hs
  have hs' : 1 / 4 < s.re := hs
  have h4 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (4 * s)) s := by
    have : 4 * s ≠ 1 := by
      intro h
      have := four_mul_re hs'
      rw [h] at this
      norm_num at this
    exact (differentiableAt_riemannZeta this).comp s (differentiableAt_id.const_mul 4)
  have hH : DifferentiableAt ℂ H s :=
    H_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (2 * s)) s :=
    differentiable_riemannZeta₁.differentiableAt.comp s (differentiableAt_id.const_mul 2)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta₁ (3 * s)) s :=
    differentiable_riemannZeta₁.differentiableAt.comp s (differentiableAt_id.const_mul 3)
  apply DifferentiableAt.differentiableWithinAt
  unfold V
  apply DifferentiableAt.div ((h2.pow 2).mul (h3.pow 2) |>.mul hH)
    ((h4.const_mul 36).mul differentiableAt_id)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (zeta_four_ne_zero hs')) (ne_zero_of_re hs')

private lemma itg_eq {x : ℝ} {s : ℂ} (hs : 1 / 4 < s.re) (ha : s ≠ 1 / 2) (hb : s ≠ 1 / 3) :
    itg x s = V s * (x : ℂ) ^ s / ((s - 1 / 2) ^ 2 * (s - 1 / 3) ^ 2) := by
  have h2 : 2 * s ≠ 1 := fun h => ha (by linear_combination h / 2)
  have h3 : 3 * s ≠ 1 := fun h => hb (by linear_combination h / 3)
  have ha' : s - 1 / 2 ≠ 0 := sub_ne_zero.mpr ha
  have hb' : s - 1 / 3 ≠ 0 := sub_ne_zero.mpr hb
  have h2' : 2 * s - 1 ≠ 0 := sub_ne_zero.mpr h2
  have h3' : 3 * s - 1 ≠ 0 := sub_ne_zero.mpr h3
  have h4 := zeta_four_ne_zero hs
  have h0 := ne_zero_of_re hs
  unfold itg Φ V
  rw [riemannZeta_eq_inv_sub_mul h2, riemannZeta_eq_inv_sub_mul h3]
  field_simp
  ring

/-! ## Perron's formula -/

private lemma f_zero : f 0 = 0 := by simp [f, Nat.not_isKFull_zero]

private lemma fC_zero : fC 0 = 0 := by simp [fC_eq, f_zero]

private lemma summable_f_div : Summable fun n : ℕ => f n / n := by
  have h := (summable_fC (s := 1) (by norm_num)).norm
  refine h.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f_zero]
  · rw [LSeries.norm_term_eq, ite_eq_right hn, fC_eq, Complex.norm_real,
      Real.norm_of_nonneg (f_nonneg n)]
    simp

private lemma log_ratio_ge (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    1 / (4 * ((m : ℝ) + 1 / 2)) ≤ |Real.log (((m : ℝ) + 1 / 2) / n)| := by
  set x : ℝ := (m : ℝ) + 1 / 2 with hx
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rcases le_or_gt n m with h | h
  · have hnm : (n : ℝ) ≤ m := by exact_mod_cast h
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
    rw [inv_div] at hlog
    have key : 1 / (4 * x) ≤ 1 - n / x := by
      have e : 1 - (n : ℝ) / x - 1 / (4 * x) = (x - n - 1 / 4) / x := by field_simp
      have : 0 ≤ (x - n - 1 / 4) / x := div_nonneg (by linarith) hx0.le
      linarith
    rw [abs_of_nonneg (by have : 0 < 1 / (4 * x) := by positivity
                          linarith)]
    linarith
  · have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hx0)
    rw [inv_div] at hlog
    have key : 1 / (4 * x) ≤ 1 - x / n := by
      have e : 1 - x / n - 1 / (4 * x) = (n * (4 * x - 1) - 4 * x ^ 2) / (4 * x * n) := by
        field_simp
        ring
      have h1 : 4 * x ^ 2 ≤ n * (4 * x - 1) := by nlinarith
      have : 0 ≤ (n * (4 * x - 1) - 4 * x ^ 2) / (4 * x * n) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    rw [Real.log_div hx0.ne' hn0.ne', abs_sub_comm, ← Real.log_div hn0.ne' hx0.ne',
      abs_of_nonneg (by have : 0 < 1 / (4 * x) := by positivity
                        linarith)]
    linarith

private lemma perron (m : ℕ) (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    ‖((∑ n ∈ Finset.Icc 1 ⌊(m + 1 / 2 : ℝ)⌋₊, f n : ℝ) : ℂ) -
      (1 / (2 * Real.pi)) * ∫ t : ℝ in (-T)..T, itg (m + 1 / 2) ((1 : ℝ) + t * I)‖ ≤
      4 * (m + 1 / 2 : ℝ) ^ 2 * (∑' n, f n / n) / (Real.pi * T) := by
  set x : ℝ := (m : ℝ) + 1 / 2 with hxdef
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 < x := by positivity
  have hfloor : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff hx0.le]
    constructor <;> linarith
  rw [hfloor]
  have hs_ne : ∀ t : ℝ, ((1 : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hs_re : ∀ t : ℝ, (((1 : ℝ) : ℂ) + (t : ℂ) * I).re = 1 := by intro t; simp
  let G : ℕ → ℝ → ℂ := fun n t => LSeries.term fC (((1 : ℝ) : ℂ) + (t : ℂ) * I) n *
    (x : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I) / (((1 : ℝ) : ℂ) + (t : ℂ) * I)
  have hlim : ∀ t : ℝ, HasSum (fun n => G n t) (itg x (((1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro t
    have hsum := (summable_fC (s := ((1 : ℝ) : ℂ) + (t : ℂ) * I)
      (by rw [hs_re]; norm_num)).hasSum
    have h2 := (hsum.mul_right ((x : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I))).div_const
      (((1 : ℝ) : ℂ) + (t : ℂ) * I)
    unfold itg
    rw [← LSeries_fC (by rw [hs_re]; norm_num)]
    exact h2
  have hbound : ∀ n t, ‖G n t‖ ≤ x * (f n / n) := by
    intro n t
    simp only [G]
    rw [norm_div, norm_mul, LSeries.norm_term_eq, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      hs_re, Real.rpow_one]
    have h1 : 1 ≤ ‖((1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.re_le_norm (((1 : ℝ) : ℂ) + (t : ℂ) * I)
      rw [hs_re] at this
      exact this
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f_zero]
    · rw [ite_eq_right hn, fC_eq, Complex.norm_real, Real.norm_of_nonneg (f_nonneg n),
        Real.rpow_one]
      have hfn : 0 ≤ f n / n := div_nonneg (f_nonneg n) (Nat.cast_nonneg n)
      rw [div_le_iff₀ (by linarith)]
      calc f n / n * x = x * (f n / n) * 1 := by ring
        _ ≤ x * (f n / n) * ‖((1 : ℝ) : ℂ) + (t : ℂ) * I‖ := by gcongr
  have hG : ∀ n, Continuous (G n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [G, LSeries.term_zero, zero_mul, zero_div]
      exact continuous_const
    · simp only [G, LSeries.term_of_ne_zero hn]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hc : Continuous fun t : ℝ => ((1 : ℝ) : ℂ) + (t : ℂ) * I := by fun_prop
      refine Continuous.div (Continuous.mul (continuous_const.div (hc.const_cpow (Or.inl hn0))
        fun t => (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))) (hc.const_cpow (Or.inl hx0')))
        hc hs_ne
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := -T) (b := T) (fun n _ => x * (f n / n))
    (fun n => (hG n).aestronglyMeasurable)
    (fun n => MeasureTheory.ae_of_all _ fun t _ => hbound n t)
    (MeasureTheory.ae_of_all _ fun t _ => summable_f_div.mul_left x)
    intervalIntegrable_const (MeasureTheory.ae_of_all _ fun t _ => hlim t)
  have hGint : ∀ n, ∫ t in (-T)..T, G n t =
      2 * Real.pi * (fC n * PerronKernel.perronKernel (x / n) 1 T) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G, LSeries.term_zero, fC_zero]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have e : ∀ t : ℝ, G n t = fC n * (((x / n : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) + (t : ℂ) * I) /
          (((1 : ℝ) : ℂ) + (t : ℂ) * I)) := by
        intro t
        simp only [G, LSeries.term_of_ne_zero hn]
        rw [Complex.ofReal_div, div_cpow_ofReal_nonneg hx0.le hn0.le, Complex.ofReal_natCast]
        ring
      simp_rw [e, intervalIntegral.integral_const_mul, PerronKernel.perronKernel]
      have : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have key : ∀ J : ℂ, fC n * J = 2 * (Real.pi : ℂ) * (fC n * (1 / (2 * Real.pi) * J)) := by
        intro J
        field_simp
      exact key _
  -- the sum as a series
  have hS : (((∑ n ∈ Finset.Icc 1 m, f n : ℝ)) : ℂ) =
      ∑' n, fC n * (if 1 < x / n then 1 else 0) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 m)]
    · push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'.1
      have h2 : (n : ℝ) ≤ m := by exact_mod_cast hn'.2
      rw [fC_eq, ite_eq_left ((one_lt_div (by linarith)).mpr (by linarith)), mul_one]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | h0
      · simp [fC_zero]
      · have : m < n := by
          by_contra hc
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, not_lt.mp hc⟩)
        have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast this
        have hnot : ¬ (1 < x / n) := by
          rw [not_lt, div_le_one (by linarith)]
          linarith
        rw [ite_eq_right hnot, mul_zero]
  have hP : (1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, itg x (((1 : ℝ) : ℂ) + (t : ℂ) * I) =
      ∑' n, fC n * PerronKernel.perronKernel (x / n) 1 T := by
    rw [← hint.tsum_eq, ← tsum_mul_left]
    congr 1
    funext n
    rw [hGint]
    have : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    generalize fC n * PerronKernel.perronKernel (x / n) 1 T = J
    field_simp
  have hsum1 : Summable fun n => fC n * (if 1 < x / n then (1 : ℂ) else 0) := by
    apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
    intro n hn
    rcases eq_or_ne n 0 with rfl | h0
    · simp [fC_zero]
    · have : m < n := by simpa using hn
      have h3 : (m : ℝ) + 1 ≤ n := by exact_mod_cast this
      rw [ite_eq_right, mul_zero]
      rw [not_lt, div_le_one (by linarith)]
      linarith
  have hsum2 : Summable fun n => fC n * PerronKernel.perronKernel (x / n) 1 T := by
    refine (hint.summable.mul_left (1 / (2 * Real.pi) : ℂ)).congr fun n => ?_
    rw [hGint]
    have : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    generalize fC n * PerronKernel.perronKernel (x / n) 1 T = J
    field_simp
  have hterm : ∀ n : ℕ, ‖fC n * (if 1 < x / n then (1 : ℂ) else 0) -
      fC n * PerronKernel.perronKernel (x / n) 1 T‖ ≤
      4 * x ^ 2 / (Real.pi * T) * (f n / n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | h0
    · simp [fC_zero, f_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hy : 0 < x / n := div_pos hx0 hn0
      have hy1 : x / n ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq hn0.ne'] at h
        rcases le_or_gt n m with h' | h'
        · have : (n : ℝ) ≤ m := by exact_mod_cast h'
          linarith
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h'
          linarith
      have hpb := PerronKernel.perron_bound hy hy1 one_pos hT
      rw [mul_one, Real.exp_log hy] at hpb
      have hlog : 1 / (4 * x) ≤ |Real.log (x / n)| := log_ratio_ge m hm n hn1
      rw [← mul_sub, norm_mul, fC_eq, Complex.norm_real, Real.norm_of_nonneg (f_nonneg n),
        norm_sub_rev]
      have hlogpos : 0 < |Real.log (x / n)| := lt_of_lt_of_le (by positivity) hlog
      calc f n * ‖PerronKernel.perronKernel (x / n) 1 T - if 1 < x / n then 1 else 0‖
          ≤ f n * (x / n / |Real.log (x / n)| / T / Real.pi) :=
            mul_le_mul_of_nonneg_left hpb (f_nonneg n)
        _ ≤ f n * (x / n * (4 * x) / T / Real.pi) := by
            apply mul_le_mul_of_nonneg_left _ (f_nonneg n)
            apply div_le_div_of_nonneg_right _ Real.pi_pos.le
            apply div_le_div_of_nonneg_right _ hT.le
            rw [div_le_iff₀ hlogpos]
            calc x / n = x / n * (4 * x) * (1 / (4 * x)) := by field_simp
              _ ≤ x / n * (4 * x) * |Real.log (x / n)| := by gcongr
        _ = 4 * x ^ 2 / (Real.pi * T) * (f n / n) := by
            field_simp
  have hsum3 : Summable fun n : ℕ => 4 * x ^ 2 / (Real.pi * T) * (f n / n) :=
    summable_f_div.mul_left _
  rw [hS, hP, ← hsum1.tsum_sub hsum2]
  calc ‖∑' n, (fC n * (if 1 < x / n then (1 : ℂ) else 0) -
        fC n * PerronKernel.perronKernel (x / n) 1 T)‖
      ≤ ∑' n, 4 * x ^ 2 / (Real.pi * T) * (f n / n) :=
        tsum_of_norm_bounded hsum3.hasSum hterm
    _ = 4 * x ^ 2 * (∑' n, f n / n) / (Real.pi * T) := by
        rw [tsum_mul_left]
        ring

/-! ## Bounds on the half-plane `re s > 1 / 4` -/

/-- A bound for the remainder series on `re s ≥ 1 / 4`. -/
private def Sh : ℝ := ∑' n, ‖LSeries.term hc (1 / 4 : ℂ) n‖

private lemma Sh_nonneg : 0 ≤ Sh := tsum_nonneg fun _ => norm_nonneg _

private lemma H_le {s : ℂ} (hs : 1 / 4 ≤ s.re) : ‖H s‖ ≤ Sh :=
  MathlibExt.NumberTheory.ShiftedZetaMoments.norm_LSeries_le_of_re_le
    (hc_summable (by norm_num)) (by norm_num; exact hs)

/-! ## The left side -/

private lemma norm_itg_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 / 4 < s.re) (hs0 : s ≠ 0) :
    ‖itg x s‖ ≤ ‖riemannZeta (2 * s)‖ ^ 2 * ‖riemannZeta (3 * s)‖ ^ 2 *
      (1 + ((4 * s).re - 1)⁻¹) * Sh * x ^ s.re / ‖s‖ := by
  unfold itg Φ
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have h4 := norm_inv_riemannZeta_le (four_mul_re hs)
  have hH := H_le hs.le
  rw [div_eq_mul_inv _ ‖riemannZeta (4 * s)‖, ← norm_inv]
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hpos : 0 ≤ 1 + ((4 * s).re - 1)⁻¹ :=
    add_nonneg zero_le_one (inv_nonneg.mpr (by linarith [four_mul_re hs]))
  apply div_le_div_of_nonneg_right _ hs'.le
  gcongr

private lemma left_bound : ∃ K x₁ : ℝ, ∀ x T : ℝ, x₁ ≤ x → 2 ≤ T → T ≤ 2 * x ^ 10 →
    ‖∫ t : ℝ in (-T)..T, itg x ((1 / 4 + 1 / Real.log x : ℝ) + t * I)‖ ≤
      K * x ^ (1 / 4 : ℝ) * Real.log x ^ 6 := by
  obtain ⟨K₁, hK₁, hm⟩ := exists_integral_norm_riemannZeta_pow_four_div_le
  refine ⟨8 * Real.exp 1 * Sh * K₁ * 12 ^ 5, Real.exp 60, fun x T hx hT hT' => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 60) hx
  set L := Real.log x with hLdef
  have hL : 60 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hx
  set σ₁ : ℝ := 1 / 4 + 1 / L with hσ₁
  have hL0 : 0 < 1 / L := by positivity
  have hσ₁a : 1 / 4 < σ₁ := by linarith
  have hσ₁b : σ₁ ≤ 1 / 4 + 1 / 60 := by
    have : 1 / L ≤ 1 / 60 := by gcongr
    linarith
  set Z : ℝ := 1 + L / 4 with hZ
  set m₂ : ℝ → ℝ := fun t => ‖riemannZeta (((2 * σ₁ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖ ^ 4 /
    (1 + |2 * t|) with hm₂
  set m₃ : ℝ → ℝ := fun t => ‖riemannZeta (((3 * σ₁ : ℝ) : ℂ) + ((3 * t : ℝ) : ℂ) * I)‖ ^ 4 /
    (1 + |3 * t|) with hm₃
  set A : ℝ := 4 * (Real.exp 1 * x ^ (1 / 4 : ℝ)) * Sh * Z with hA
  have hxσ : x ^ σ₁ = Real.exp 1 * x ^ (1 / 4 : ℝ) := by
    rw [hσ₁, Real.rpow_add hx0, mul_comm]
    congr 1
    rw [Real.rpow_def_of_pos hx0, ← hLdef]
    congr 1
    field_simp
  have hpt : ∀ t : ℝ, ‖itg x ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ A * (2 * m₂ t + 3 * m₃ t) := by
    intro t
    set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I with hs
    have hsre : s.re = σ₁ := by simp [hs]
    have hsim : s.im = t := by simp [hs]
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Complex.re h
      rw [hsre] at this
      simp at this
      linarith
    have h := norm_itg_le hx0 (by rw [hsre]; exact hσ₁a) hs0
    have h4 : (4 * s).re = 1 + 4 / L := by
      simp [hsre, hσ₁]
      ring
    rw [h4, hsre, hxσ] at h
    have hZ' : 1 + (1 + 4 / L - 1)⁻¹ = Z := by
      rw [hZ]
      field_simp
      ring
    rw [hZ'] at h
    have h2s : 2 * s = ((2 * σ₁ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      rw [hs]
      push_cast
      ring
    have h3s : 3 * s = ((3 * σ₁ : ℝ) : ℂ) + ((3 * t : ℝ) : ℂ) * I := by
      rw [hs]
      push_cast
      ring
    rw [h2s, h3s] at h
    set a := ‖riemannZeta (((2 * σ₁ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖
    set b := ‖riemannZeta (((3 * σ₁ : ℝ) : ℂ) + ((3 * t : ℝ) : ℂ) * I)‖
    have hns : (1 + |t|) / 8 ≤ ‖s‖ := by
      have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
      have h2 : σ₁ ≤ ‖s‖ := by rw [← hsre]; exact Complex.re_le_norm s
      linarith
    have hab : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have hw2 : 1 / (1 + |t|) ≤ 2 / (1 + |2 * t|) := by
      rw [abs_mul, abs_two, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [abs_nonneg t]
    have hw3 : 1 / (1 + |t|) ≤ 3 / (1 + |3 * t|) := by
      rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num, div_le_div_iff₀ (by positivity)
        (by positivity)]
      linarith [abs_nonneg t]
    have hpos : 0 < 1 + |t| := by positivity
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    have hSh := Sh_nonneg
    have hE : 0 ≤ Real.exp 1 * x ^ (1 / 4 : ℝ) := by positivity
    calc ‖itg x s‖ ≤ a ^ 2 * b ^ 2 * Z * Sh * (Real.exp 1 * x ^ (1 / 4 : ℝ)) / ‖s‖ := h
      _ ≤ a ^ 2 * b ^ 2 * Z * Sh * (Real.exp 1 * x ^ (1 / 4 : ℝ)) / ((1 + |t|) / 8) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hns
      _ = 8 * (a ^ 2 * b ^ 2) * (Z * Sh * (Real.exp 1 * x ^ (1 / 4 : ℝ))) * (1 / (1 + |t|)) := by
          field_simp
      _ ≤ 8 * ((a ^ 4 + b ^ 4) / 2) * (Z * Sh * (Real.exp 1 * x ^ (1 / 4 : ℝ))) *
            (1 / (1 + |t|)) := by gcongr
      _ = A * (a ^ 4 * (1 / (1 + |t|)) + b ^ 4 * (1 / (1 + |t|))) := by rw [hA]; ring
      _ ≤ A * (a ^ 4 * (2 / (1 + |2 * t|)) + b ^ 4 * (3 / (1 + |3 * t|))) := by
          have hA0 : 0 ≤ A := by rw [hA]; positivity
          gcongr
      _ = A * (2 * m₂ t + 3 * m₃ t) := by
          simp only [hm₂, hm₃]
          ring
  have hc2 : Continuous m₂ := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := continuousAt_norm_riemannZeta_pow_four (σ := 2 * σ₁) (u := 2 * t)
      (Or.inl (by linarith))
    exact (h.comp (f := fun t : ℝ => 2 * t) (by fun_prop)).div (by fun_prop) (by positivity)
  have hc3 : Continuous m₃ := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := continuousAt_norm_riemannZeta_pow_four (σ := 3 * σ₁) (u := 3 * t)
      (Or.inl (by linarith))
    exact (h.comp (f := fun t : ℝ => 3 * t) (by fun_prop)).div (by fun_prop) (by positivity)
  have hsub : ∀ (k : ℝ), 0 < k → ∀ (σ : ℝ),
      ∫ t in (-T)..T, ‖riemannZeta ((σ : ℂ) + ((k * t : ℝ) : ℂ) * I)‖ ^ 4 / (1 + |k * t|) =
        k⁻¹ * ∫ u in (-(k * T))..(k * T), ‖riemannZeta ((σ : ℂ) + (u : ℂ) * I)‖ ^ 4 /
          (1 + |u|) := by
    intro k hk σ
    have := intervalIntegral.integral_comp_mul_left (a := -T) (b := T)
      (fun u : ℝ => ‖riemannZeta ((σ : ℂ) + (u : ℂ) * I)‖ ^ 4 / (1 + |u|)) hk.ne'
    rw [this, smul_eq_mul, mul_neg]
  have hT2 : (2 : ℝ) ≤ 2 * T := by linarith
  have hT3 : (2 : ℝ) ≤ 3 * T := by linarith
  have hi2 : ∫ t in (-T)..T, m₂ t ≤ 2⁻¹ * (K₁ * Real.log (2 * T) ^ 5) := by
    rw [hm₂, hsub 2 two_pos]
    exact mul_le_mul_of_nonneg_left (hm _ (by linarith) (by linarith) _ hT2) (by norm_num)
  have hi3 : ∫ t in (-T)..T, m₃ t ≤ 3⁻¹ * (K₁ * Real.log (3 * T) ^ 5) := by
    rw [hm₃, hsub 3 (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hm _ (by linarith) (by linarith) _ hT3) (by norm_num)
  have hA0 : 0 ≤ A := by rw [hA]; have := Sh_nonneg; positivity
  have hlog23 : Real.log (2 * T) ≤ Real.log (3 * T) := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hlog3 : Real.log (3 * T) ≤ 12 * L := by
    have h1 : Real.log (3 * T) ≤ Real.log (6 * x ^ 10) := Real.log_le_log (by linarith)
      (by linarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by positivity), Real.log_pow] at h1
    have h6 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast at h1
    linarith
  calc ‖∫ t : ℝ in (-T)..T, itg x ((σ₁ : ℂ) + (t : ℂ) * I)‖
      ≤ ∫ t in (-T)..T, A * (2 * m₂ t + 3 * m₃ t) :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (MeasureTheory.ae_of_all _ fun t _ => hpt t)
          ((((hc2.intervalIntegrable _ _).const_mul 2).add
            ((hc3.intervalIntegrable _ _).const_mul 3)).const_mul A)
    _ = A * (2 * ∫ t in (-T)..T, m₂ t) + A * (3 * ∫ t in (-T)..T, m₃ t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((hc2.intervalIntegrable _ _).const_mul 2) ((hc3.intervalIntegrable _ _).const_mul 3),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
    _ ≤ A * (2 * (2⁻¹ * (K₁ * Real.log (2 * T) ^ 5))) +
          A * (3 * (3⁻¹ * (K₁ * Real.log (3 * T) ^ 5))) := by gcongr
    _ ≤ A * (K₁ * (12 * L) ^ 5) + A * (K₁ * (12 * L) ^ 5) := by
        have e5 : Real.log (2 * T) ^ 5 ≤ (12 * L) ^ 5 :=
          pow_le_pow_left₀ hlog2 (hlog23.trans hlog3) 5
        have e5' : Real.log (3 * T) ^ 5 ≤ (12 * L) ^ 5 :=
          pow_le_pow_left₀ (hlog2.trans hlog23) hlog3 5
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e5 hK₁) hA0
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e5' hK₁) hA0
        have e : A * (2 * (2⁻¹ * (K₁ * Real.log (2 * T) ^ 5))) +
            A * (3 * (3⁻¹ * (K₁ * Real.log (3 * T) ^ 5))) =
            A * (K₁ * Real.log (2 * T) ^ 5) + A * (K₁ * Real.log (3 * T) ^ 5) := by ring
        rw [e]
        linarith
    _ ≤ 8 * Real.exp 1 * Sh * K₁ * 12 ^ 5 * x ^ (1 / 4 : ℝ) * L ^ 6 := by
        rw [hA, hZ]
        have hZL : 1 + L / 4 ≤ L := by linarith
        have hb : 0 ≤ 4 * (Real.exp 1 * x ^ (1 / 4 : ℝ)) * Sh * K₁ * (12 * L) ^ 5 := by
          have := Sh_nonneg
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hZL hb]

/-! ## The horizontal sides -/

private lemma eventually_horiz (Cg K₀ : ℝ) : ∀ᶠ x : ℝ in Filter.atTop,
    K₀ + 4 * |Cg| * Real.log (Real.log x) ^ 2 + Real.log (1 + Real.log x / 4) ≤
      4 * Real.log x := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    Real.tendsto_log_atTop
  have hε : (0 : ℝ) < 1 / (4 * |Cg| + 1) := by positivity
  have hev := h1.eventually (gt_mem_nhds hε)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max K₀ 1)
  filter_upwards [hev, hlog] with x hx hL
  simp only [Function.comp, one_mul, add_zero] at hx
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_right _ _) hL
  have hLK : K₀ ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hL0 : 0 < Real.log x := by linarith
  rw [div_lt_iff₀ hL0] at hx
  have hc : 4 * |Cg| * (1 / (4 * |Cg| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have h2 : 4 * |Cg| * Real.log (Real.log x) ^ 2 ≤ Real.log x := by
    have := mul_le_mul_of_nonneg_left hx.le (by positivity : (0 : ℝ) ≤ 4 * |Cg|)
    nlinarith
  have h3 : Real.log (1 + Real.log x / 4) ≤ Real.log x / 4 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.log x / 4)
    linarith
  linarith

private lemma horizontal_bound : ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∃ T : ℝ, x ^ 10 < T ∧
    T < 2 * x ^ 10 ∧
    ‖∫ σ : ℝ in (1 / 4 + 1 / Real.log x)..1, itg x (σ + (-T : ℝ) * I)‖ ≤ 1 ∧
    ‖∫ σ : ℝ in (1 / 4 + 1 / Real.log x)..1, itg x (σ + (T : ℝ) * I)‖ ≤ 1 := by
  obtain ⟨Cg, U₀, hgood⟩ := exists_riemannZeta_norm_le_exp_loglog_sq
  obtain ⟨Cq, hCq0, hq⟩ := exists_norm_riemannZeta_le_rpow_quarter
  set K₀ : ℝ := Real.log (3 * Cq ^ 2 * Sh + 1) + 4 * |Cg| * Real.log 11 ^ 2 with hK₀
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp (eventually_horiz Cg K₀)
  refine ⟨max (max x₂ (Real.exp 60)) (max U₀ 1), fun x hx => ?_⟩
  have hxx₂ : x₂ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxe : Real.exp 60 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxU : U₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL : 60 ≤ L := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hx10 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
  have hU : U₀ ≤ 2 * x ^ 10 := by nlinarith
  obtain ⟨T', hT'mem, hT'⟩ := hgood (2 * x ^ 10) hU
  set T := T' / 2 with hTdef
  set E := Real.exp (Cg * Real.log (Real.log (2 * x ^ 10)) ^ 2) with hE
  have hTlo : x ^ 10 < T := by have := hT'mem.1; rw [hTdef]; linarith
  have hThi : T < 2 * x ^ 10 := by have := hT'mem.2; rw [hTdef]; linarith
  have hT0 : 0 < T := lt_of_le_of_lt (by positivity) hTlo
  have hT2 : 2 ≤ 3 * T := by nlinarith
  set σ₁ : ℝ := 1 / 4 + 1 / L with hσ₁
  have hL0 : 0 < 1 / L := by positivity
  have hσ₁a : 1 / 4 < σ₁ := by linarith
  have hσ₁b : σ₁ < 1 := by
    have : 1 / L ≤ 1 / 60 := by gcongr
    linarith
  -- the size of the bound
  have hfinal : 3 * Cq ^ 2 * Sh * E ^ 2 * (1 + L / 4) ≤ x ^ 4 := by
    have h1 := hx₂ x hxx₂
    have hl2 : Real.log (2 * x ^ 10) ≤ 11 * L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hl2' : 1 ≤ Real.log (2 * x ^ 10) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast
      linarith
    have hll : Real.log (Real.log (2 * x ^ 10)) ≤ Real.log 11 + Real.log L := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) hl2
    have hll0 : 0 ≤ Real.log (Real.log (2 * x ^ 10)) := Real.log_nonneg hl2'
    have hlog11 : 0 ≤ Real.log 11 := Real.log_nonneg (by norm_num)
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hsq : Real.log (Real.log (2 * x ^ 10)) ^ 2 ≤ 2 * Real.log 11 ^ 2 + 2 * Real.log L ^ 2 := by
      have := pow_le_pow_left₀ hll0 hll 2
      nlinarith [sq_nonneg (Real.log 11 - Real.log L)]
    have hE2 : E ^ 2 ≤ Real.exp (4 * |Cg| * Real.log 11 ^ 2 + 4 * |Cg| * Real.log L ^ 2) := by
      rw [hE, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : Cg * Real.log (Real.log (2 * x ^ 10)) ^ 2 ≤
          |Cg| * Real.log (Real.log (2 * x ^ 10)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have := mul_le_mul_of_nonneg_left hsq (abs_nonneg Cg)
      push_cast
      nlinarith
    have hA : 3 * Cq ^ 2 * Sh ≤ 3 * Cq ^ 2 * Sh + 1 := by linarith
    have hA0 : 0 ≤ 3 * Cq ^ 2 * Sh := by have := Sh_nonneg; positivity
    have hB0 : 0 < 1 + L / 4 := by positivity
    calc 3 * Cq ^ 2 * Sh * E ^ 2 * (1 + L / 4)
        ≤ (3 * Cq ^ 2 * Sh + 1) *
            Real.exp (4 * |Cg| * Real.log 11 ^ 2 + 4 * |Cg| * Real.log L ^ 2) * (1 + L / 4) := by
          gcongr
      _ = Real.exp (Real.log (3 * Cq ^ 2 * Sh + 1) +
            (4 * |Cg| * Real.log 11 ^ 2 + 4 * |Cg| * Real.log L ^ 2) +
            Real.log (1 + L / 4)) := by
          rw [Real.exp_add (Real.log (3 * Cq ^ 2 * Sh + 1) + _) (Real.log (1 + L / 4)),
            Real.exp_add (Real.log (3 * Cq ^ 2 * Sh + 1)), Real.exp_log (by linarith),
            Real.exp_log hB0]
      _ ≤ Real.exp (4 * L) := by
          apply Real.exp_le_exp.mpr
          rw [hK₀] at h1
          linarith
      _ = x ^ 4 := by
          rw [hLdef, show 4 * Real.log x = (4 : ℕ) * Real.log x by norm_num,
            Real.exp_nat_mul, Real.exp_log hx0]
  have key : ∀ e : ℝ, (e = T ∨ e = -T) → ∀ σ ∈ Set.uIoc σ₁ 1,
      ‖itg x ((σ : ℂ) + (e : ℂ) * I)‖ ≤ 1 := by
    intro e he σ hσ
    rw [Set.uIoc_of_le hσ₁b.le] at hσ
    obtain ⟨hσa, hσb⟩ := hσ
    set s : ℂ := (σ : ℂ) + (e : ℂ) * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hsim : s.im = e := by simp [hs]
    have habs : |e| = T := by rcases he with rfl | rfl <;> simp [abs_of_pos hT0]
    have hs0 : s ≠ 0 := fun h => by
      have h0 : e = 0 := by simpa [hsim] using congrArg Complex.im h
      rw [h0, abs_zero] at habs
      linarith
    have h := norm_itg_le hx0 (by rw [hsre]; linarith) hs0
    rw [hsre] at h
    -- the three factors
    have h2 : ‖riemannZeta (2 * s)‖ ≤ E := by
      have hg := hT' (2 * σ) (by linarith)
      rcases he with rfl | rfl
      · have e2 : 2 * s = ((2 * σ : ℝ) : ℂ) + (T' : ℂ) * I := by
          rw [hs, hTdef]; push_cast; ring
        rw [e2]; exact hg.1
      · have e2 : 2 * s = ((2 * σ : ℝ) : ℂ) - (T' : ℂ) * I := by
          rw [hs, hTdef]; push_cast; ring
        rw [e2]; exact hg.2
    have h3 : ‖riemannZeta (3 * s)‖ ≤ Cq * (3 * T + 1) ^ (1 / 4 : ℝ) := by
      have h3re : (3 * s).re = 3 * σ := by simp [hsre]
      have h3im : |(3 * s).im| = 3 * T := by
        simp [hsim, abs_mul, habs]
      have := hq (3 * s) (by rw [h3re]; linarith) (by rw [h3re]; linarith)
        (by rw [h3im]; exact hT2)
      rwa [h3im] at this
    have h4 : 1 + ((4 * s).re - 1)⁻¹ ≤ 1 + L / 4 := by
      have h4re : (4 * s).re = 4 * σ := by simp [hsre]
      rw [h4re]
      have hpos : 0 < 4 * σ - 1 := by linarith
      have : (4 * σ - 1)⁻¹ ≤ L / 4 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        have : 4 * σ - 1 ≥ 4 / L := by
          have : σ₁ ≤ σ := hσa.le
          rw [hσ₁] at this
          have e : 4 * (1 / 4 + 1 / L) - 1 = 4 / L := by ring
          linarith
        calc (1 : ℝ) = L / 4 * (4 / L) := by field_simp
          _ ≤ L / 4 * (4 * σ - 1) := by gcongr
      linarith
    have hxσ : x ^ σ ≤ x := by
      calc x ^ σ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hσb
        _ = x := Real.rpow_one x
    have hns : T ≤ ‖s‖ := by rw [← habs, ← hsim]; exact Complex.abs_im_le_norm s
    have hsq : ((3 * T + 1) ^ (1 / 4 : ℝ)) ^ 2 ≤ 3 * x ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hSh := Sh_nonneg
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hZ0 : 0 ≤ 1 + L / 4 := by positivity
    calc ‖itg x s‖ ≤ ‖riemannZeta (2 * s)‖ ^ 2 * ‖riemannZeta (3 * s)‖ ^ 2 *
          (1 + ((4 * s).re - 1)⁻¹) * Sh * x ^ σ / ‖s‖ := h
      _ ≤ E ^ 2 * (Cq * (3 * T + 1) ^ (1 / 4 : ℝ)) ^ 2 * (1 + L / 4) * Sh * x / T := by
          gcongr
          exact add_nonneg zero_le_one (inv_nonneg.mpr (by simp [hsre]; linarith))
      _ = Cq ^ 2 * Sh * E ^ 2 * (1 + L / 4) * ((3 * T + 1) ^ (1 / 4 : ℝ)) ^ 2 * x / T := by
          ring
      _ ≤ Cq ^ 2 * Sh * E ^ 2 * (1 + L / 4) * (3 * x ^ 5) * x / x ^ 10 := by
          gcongr
      _ = 3 * Cq ^ 2 * Sh * E ^ 2 * (1 + L / 4) / x ^ 4 := by
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hfinal
  have hlen : |1 - σ₁| ≤ 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  refine ⟨T, hTlo, hThi, ?_, ?_⟩
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (key (-T) (Or.inr rfl))).trans ?_
    simpa using hlen
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (key T (Or.inl rfl))).trans ?_
    simpa using hlen

/-! ## Assembly -/

private def D₁ : ℂ := 36 * V (1 / 2)

private def D₂ : ℂ := 36 * deriv V (1 / 2) - 432 * V (1 / 2)

private def D₃ : ℂ := 36 * V (1 / 3)

private def D₄ : ℂ := 36 * deriv V (1 / 3) + 432 * V (1 / 3)

/-- The main term, with complex coefficients. -/
private def mainC (x : ℝ) : ℂ :=
  ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (D₁ * Real.log x + D₂) +
    ((x ^ (1 / 3 : ℝ) : ℝ) : ℂ) * (D₃ * Real.log x + D₄)

private lemma residue_main {x σ₁ T : ℝ} (hx0 : 0 < x) (hσ₁a : 1 / 4 < σ₁) (hσ₁b : σ₁ < 1 / 3)
    (hT0 : 0 < T) : bd σ₁ T (itg x) = 2 * Real.pi * I * mainC x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hcpow : ∀ p : ℂ, HasDerivAt (fun s : ℂ => (x : ℂ) ^ s) ((x : ℂ) ^ p * Real.log x) p := by
    intro p
    have := (hasDerivAt_id p).const_cpow (c := (x : ℂ)) (Or.inl hxC)
    simpa [Complex.ofReal_log hx0.le] using this
  have hU : ∀ p : ℂ, 1 / 4 < p.re → {s : ℂ | 1 / 4 < s.re} ∈ nhds p := fun p hp =>
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp
  have hQ : DifferentiableOn ℂ (fun s => V s * (x : ℂ) ^ s) {s | 1 / 4 < s.re} := fun s hs =>
    ((V_differentiableOn.differentiableAt (hU s hs)).mul
      (hcpow s).differentiableAt).differentiableWithinAt
  have hderQ : ∀ p : ℂ, 1 / 4 < p.re →
      deriv (fun s => V s * (x : ℂ) ^ s) p =
        deriv V p * (x : ℂ) ^ p + V p * ((x : ℂ) ^ p * Real.log x) := by
    intro p hp
    exact (((V_differentiableOn.differentiableAt (hU p hp)).hasDerivAt).mul (hcpow p)).deriv
  rw [bd_congr hσ₁a hσ₁b hT0 (g₂ := fun s => V s * (x : ℂ) ^ s / ((s - 1 / 2) ^ 2 *
    (s - 1 / 3) ^ 2)) fun s hs => itg_eq hs.1 hs.2.1 hs.2.2, bd_residues hσ₁a hσ₁b hT0 hQ,
    hderQ _ (by norm_num), hderQ _ (by norm_num)]
  have hxp : ∀ r : ℝ, (x : ℂ) ^ (r : ℂ) = ((x ^ r : ℝ) : ℂ) := fun r =>
    (Complex.ofReal_cpow hx0.le r).symm
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
  simp only [mainC, D₁, D₂, D₃, D₄]
  rw [h12, h13, hxp, hxp]
  ring

private lemma contour {x σ₁ T : ℝ} (hx0 : 0 < x) (hσ₁a : 1 / 4 < σ₁) (hσ₁b : σ₁ < 1 / 3)
    (hT0 : 0 < T) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T)..T, itg x ((1 : ℝ) + t * I) = mainC x +
      (1 / (2 * Real.pi) : ℂ) * (((∫ σ : ℝ in σ₁..1, itg x (σ + (T : ℝ) * I)) -
        (∫ σ : ℝ in σ₁..1, itg x (σ + (-T : ℝ) * I))) / I +
        ∫ t : ℝ in (-T)..T, itg x (σ₁ + t * I)) := by
  have h := residue_main hx0 hσ₁a hσ₁b hT0
  unfold bd at h
  have hpi : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  generalize (∫ t : ℝ in (-T)..T, itg x ((1 : ℝ) + t * I)) = R at h ⊢
  generalize (∫ σ : ℝ in σ₁..1, itg x (σ + (T : ℝ) * I)) = Hp at h ⊢
  generalize (∫ σ : ℝ in σ₁..1, itg x (σ + (-T : ℝ) * I)) = Hm at h ⊢
  generalize (∫ t : ℝ in (-T)..T, itg x (σ₁ + t * I)) = Lf at h ⊢
  generalize mainC x = M at h ⊢
  have hR : R = 2 * Real.pi * M + (Hp - Hm) / I + Lf := by
    field_simp
    linear_combination h
  rw [hR]
  field_simp
  ring

private lemma half_integer : ∃ K y₀ : ℝ, ∀ m : ℕ, y₀ ≤ m →
    ‖((∑ n ∈ Finset.Icc 1 ⌊(m + 1 / 2 : ℝ)⌋₊, f n : ℝ) : ℂ) - mainC (m + 1 / 2)‖ ≤
      K * (m + 1 / 2 : ℝ) ^ (1 / 4 : ℝ) * Real.log (m + 1 / 2) ^ 6 := by
  obtain ⟨KL, xL, hLb⟩ := left_bound
  obtain ⟨xH, hHb⟩ := horizontal_bound
  have hF₁0 : 0 ≤ ∑' n, f n / n :=
    tsum_nonneg fun n => div_nonneg (f_nonneg n) (Nat.cast_nonneg n)
  refine ⟨2 * (∑' n, f n / n) + 1 + max KL 0, max (max xL xH) (Real.exp 60), fun m hm => ?_⟩
  have hmx : (m : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith
  have hxL : xL ≤ (m : ℝ) + 1 / 2 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (hm.trans hmx))
  have hxH : xH ≤ (m : ℝ) + 1 / 2 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (hm.trans hmx))
  have hxe : Real.exp 60 ≤ (m : ℝ) := (le_max_right _ _).trans hm
  have he60 : (2 : ℝ) ≤ Real.exp 60 := by
    have := Real.add_one_le_exp 60
    linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hP := fun (T : ℝ) (hT : 0 < T) => perron m hm1 hT
  generalize hx : (m : ℝ) + 1 / 2 = x at hxL hxH hmx hP ⊢
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : 60 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by linarith)
  obtain ⟨T, hTlo, hThi, hHm, hHp⟩ := hHb x hxH
  have hx10 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
  have hT0 : 0 < T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hS := hP T hT0
  have hL := hLb x T hxL hT2 hThi.le
  have hl0 : 0 < 1 / Real.log x := by positivity
  have hσ₁a : 1 / 4 < 1 / 4 + 1 / Real.log x := by linarith
  have hσ₁b : 1 / 4 + 1 / Real.log x < 1 / 3 := by
    have : 1 / Real.log x ≤ 1 / 60 := by gcongr
    linarith
  have hR := contour hx0 hσ₁a hσ₁b hT0
  generalize (∫ t : ℝ in (-T)..T, itg x ((1 : ℝ) + t * I)) = R at hR hS
  generalize (∫ σ : ℝ in (1 / 4 + 1 / Real.log x)..1, itg x (σ + (T : ℝ) * I)) = Hp at hR hHp
  generalize (∫ σ : ℝ in (1 / 4 + 1 / Real.log x)..1, itg x (σ + (-T : ℝ) * I)) = Hm at hR hHm
  generalize (∫ t : ℝ in (-T)..T, itg x ((1 / 4 + 1 / Real.log x : ℝ) + t * I)) = Lf at hR hL
  generalize (∑' n, f n / n) = F₁ at hS hF₁0 ⊢
  generalize ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n : ℝ) : ℂ) = S at hS ⊢
  have hxq : 1 ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ 6 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by norm_num))
      (one_le_pow₀ (by linarith))
  have hpi := Real.two_le_pi
  have hPerr : 4 * x ^ 2 * F₁ / (Real.pi * T) ≤ 2 * F₁ := by
    rw [div_le_iff₀ (by positivity)]
    have : x ^ 2 ≤ T := by nlinarith [pow_le_pow_right₀ hx1 (show 2 ≤ 10 by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hpi) hT0.le) hF₁0,
      mul_nonneg (sub_nonneg.mpr this) hF₁0]
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have h1 : ‖(Hp - Hm) / I + Lf‖ ≤ 2 + KL * x ^ (1 / 4 : ℝ) * Real.log x ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_I, div_one]
    have := norm_sub_le Hp Hm
    linarith
  have h2 : KL * x ^ (1 / 4 : ℝ) * Real.log x ^ 6 ≤
      max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h3 : 0 ≤ max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6) :=
    mul_nonneg (le_max_right _ _) (by linarith)
  have h4 : 1 / (2 * Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrest : ‖(1 / (2 * Real.pi) : ℂ) * ((Hp - Hm) / I + Lf)‖ ≤
      1 + max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6) := by
    rw [norm_mul, hn]
    calc 1 / (2 * Real.pi) * ‖(Hp - Hm) / I + Lf‖
        ≤ 1 / 2 * (2 + max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6)) := by
          gcongr
          linarith
      _ ≤ 1 + max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6) := by linarith
  have hsplit : S - mainC x = (S - (1 / (2 * Real.pi) : ℂ) * R) +
      (1 / (2 * Real.pi) : ℂ) * ((Hp - Hm) / I + Lf) := by
    rw [hR]
    ring
  rw [hsplit]
  calc ‖(S - (1 / (2 * Real.pi) : ℂ) * R) + (1 / (2 * Real.pi) : ℂ) * ((Hp - Hm) / I + Lf)‖
      ≤ ‖S - (1 / (2 * Real.pi) : ℂ) * R‖ + ‖(1 / (2 * Real.pi) : ℂ) * ((Hp - Hm) / I + Lf)‖ :=
        norm_add_le _ _
    _ ≤ 2 * F₁ + (1 + max KL 0 * (x ^ (1 / 4 : ℝ) * Real.log x ^ 6)) := by
        gcongr
        exact hS.trans hPerr
    _ ≤ (2 * F₁ + 1 + max KL 0) * x ^ (1 / 4 : ℝ) * Real.log x ^ 6 := by
        nlinarith

private lemma rpow_diff {p y y' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hy' : 0 ≤ y')
    (hyy : |y - y'| ≤ 1) : |y ^ p - y' ^ p| ≤ 1 := by
  rcases le_total y' y with h | h
  · have h1 := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hy' hp.le hp1
    rw [sub_add_cancel] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hyy
    have h2 : (y - y') ^ p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr h) hyy hp.le
    have h3 : y' ^ p ≤ y ^ p := Real.rpow_le_rpow hy' h hp.le
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h1 := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hy hp.le hp1
    rw [sub_add_cancel] at h1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hyy
    have h2 : (y' - y) ^ p ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr h) hyy hp.le
    have h3 : y ^ p ≤ y' ^ p := Real.rpow_le_rpow hy h hp.le
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma log_diff {y y' : ℝ} (hy : 2 ≤ y) (hy' : 2 ≤ y') (hyy : |y - y'| ≤ 1) :
    |Real.log y - Real.log y'| ≤ 2 / y' := by
  have hb := abs_le.mp hyy
  rcases le_total y' y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) h))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y) (by linarith : 0 < y'))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : y / y' - 1 ≤ 2 / y' := by
      rw [div_sub_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]
      linarith
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) h))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < y') (by linarith : 0 < y))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : y' / y - 1 ≤ 2 / y' := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith

private lemma rpow_log_diff {p y y' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hy : 2 ≤ y) (hy' : 2 ≤ y')
    (hyy : |y - y'| ≤ 1) :
    |y ^ p * Real.log y - y' ^ p * Real.log y'| ≤ Real.log y + 2 := by
  have e : y ^ p * Real.log y - y' ^ p * Real.log y' =
      (y ^ p - y' ^ p) * Real.log y + y' ^ p * (Real.log y - Real.log y') := by ring
  rw [e]
  have h1 := rpow_diff hp hp1 (by linarith) (by linarith) hyy
  have h2 := log_diff hy hy' hyy
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hyp : y' ^ p ≤ y' := by
    calc y' ^ p ≤ y' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
      _ = y' := Real.rpow_one y'
  have hyp0 : 0 ≤ y' ^ p := Real.rpow_nonneg (by linarith) p
  calc |(y ^ p - y' ^ p) * Real.log y + y' ^ p * (Real.log y - Real.log y')|
      ≤ |y ^ p - y' ^ p| * Real.log y + y' ^ p * |Real.log y - Real.log y'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hyp0]
    _ ≤ 1 * Real.log y + y' * (2 / y') := by gcongr
    _ = Real.log y + 2 := by field_simp

private lemma real_bound : ∃ C₁ C₂ C₃ C₄ K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n -
        (C₁ * x ^ ((1 : ℝ) / 2) * Real.log x + C₂ * x ^ ((1 : ℝ) / 2) +
          C₃ * x ^ ((1 : ℝ) / 3) * Real.log x + C₄ * x ^ ((1 : ℝ) / 3))| ≤
      K * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by
  obtain ⟨K, y₀, hK⟩ := half_integer
  set Cs := |D₁.re| + |D₂.re| + |D₃.re| + |D₄.re| with hCs
  refine ⟨D₁.re, D₂.re, D₃.re, D₄.re, 128 * max K 0 + 4 * Cs, max (y₀ + 1) 3,
    fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxy : y₀ + 1 ≤ x := (le_max_left _ _).trans hx
  have hm_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_gt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hmy : y₀ ≤ ⌊x⌋₊ := by linarith
  have h := hK ⌊x⌋₊ hmy
  have hfl : ⌊((⌊x⌋₊ : ℕ) : ℝ) + 1 / 2⌋₊ = ⌊x⌋₊ := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [hfl] at h
  generalize hm : (⌊x⌋₊ : ℝ) = mR at hm_le hm_gt hmy h
  generalize (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) = S at h ⊢
  set x' : ℝ := mR + 1 / 2 with hx'
  have hx'2 : 2 ≤ x' := by linarith
  have hxx' : |x' - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  -- the real part of the main term
  set g : ℝ → ℝ := fun y => D₁.re * y ^ ((1 : ℝ) / 2) * Real.log y + D₂.re * y ^ ((1 : ℝ) / 2) +
    D₃.re * y ^ ((1 : ℝ) / 3) * Real.log y + D₄.re * y ^ ((1 : ℝ) / 3) with hg
  have hre : (mainC x').re = g x' := by
    simp only [mainC, hg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_zero]
    ring
  have h1 : |S - g x'| ≤ K * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6 := by
    have := Complex.abs_re_le_norm ((S : ℂ) - mainC x')
    rw [Complex.sub_re, Complex.ofReal_re, hre] at this
    exact this.trans h
  have h2 : |g x' - g x| ≤ Cs * (Real.log x' + 2) := by
    have a1 := rpow_log_diff (p := 1 / 2) (by norm_num) (by norm_num) hx'2 (by linarith) hxx'
    have a2 := rpow_diff (p := 1 / 2) (by norm_num) (by norm_num) (by linarith)
      (by linarith) hxx'
    have a3 := rpow_log_diff (p := 1 / 3) (by norm_num) (by norm_num) hx'2 (by linarith) hxx'
    have a4 := rpow_diff (p := 1 / 3) (by norm_num) (by norm_num) (by linarith)
      (by linarith) hxx'
    have hl : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
    have e : g x' - g x = D₁.re * (x' ^ ((1 : ℝ) / 2) * Real.log x' -
        x ^ ((1 : ℝ) / 2) * Real.log x) + D₂.re * (x' ^ ((1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2)) +
        D₃.re * (x' ^ ((1 : ℝ) / 3) * Real.log x' - x ^ ((1 : ℝ) / 3) * Real.log x) +
        D₄.re * (x' ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3)) := by
      simp only [hg]
      ring
    rw [e]
    calc _ ≤ |D₁.re * (x' ^ ((1 : ℝ) / 2) * Real.log x' - x ^ ((1 : ℝ) / 2) * Real.log x)| +
          |D₂.re * (x' ^ ((1 : ℝ) / 2) - x ^ ((1 : ℝ) / 2))| +
          |D₃.re * (x' ^ ((1 : ℝ) / 3) * Real.log x' - x ^ ((1 : ℝ) / 3) * Real.log x)| +
          |D₄.re * (x' ^ ((1 : ℝ) / 3) - x ^ ((1 : ℝ) / 3))| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ |D₁.re| * (Real.log x' + 2) + |D₂.re| * 1 + |D₃.re| * (Real.log x' + 2) +
          |D₄.re| * 1 := by
          simp only [abs_mul]
          gcongr
      _ ≤ Cs * (Real.log x' + 2) := by
          rw [hCs]
          nlinarith [abs_nonneg D₁.re, abs_nonneg D₂.re, abs_nonneg D₃.re, abs_nonneg D₄.re]
  -- compare `x'` with `x`
  have hx0 : 0 < x := by linarith
  have hLx : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hx'x : x' ≤ 2 * x := by linarith
  have hlog' : Real.log x' ≤ 2 * Real.log x := by
    have h1 : Real.log x' ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx'x
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hlog'0 : 0 ≤ Real.log x' := Real.log_nonneg (by linarith)
  have hq' : x' ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
    calc x' ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hx'x (by norm_num)
      _ = 2 ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ (1 / 4 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hq0 : 0 ≤ x ^ ((1 : ℝ) / 4) := by positivity
  have hq1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hL6 : Real.log x' ^ 6 ≤ 64 * Real.log x ^ 6 := by
    calc Real.log x' ^ 6 ≤ (2 * Real.log x) ^ 6 := pow_le_pow_left₀ hlog'0 hlog' 6
      _ = 64 * Real.log x ^ 6 := by ring
  have hK0 : K * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6 ≤
      128 * max K 0 * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by
    have e1 : K * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6 ≤
        max K 0 * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6 := by
      gcongr
      exact le_max_left _ _
    have hM0 : 0 ≤ max K 0 := le_max_right _ _
    calc K * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6
        ≤ max K 0 * x' ^ (1 / 4 : ℝ) * Real.log x' ^ 6 := e1
      _ ≤ max K 0 * (2 * x ^ (1 / 4 : ℝ)) * (64 * Real.log x ^ 6) := by gcongr
      _ = 128 * max K 0 * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by ring
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  have hL5 : 1 ≤ Real.log x ^ 5 := one_le_pow₀ hLx
  have hC : Cs * (Real.log x' + 2) ≤ 4 * Cs * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by
    have : Real.log x' + 2 ≤ 4 * (x ^ ((1 : ℝ) / 4) * Real.log x ^ 6) := by
      have h6 : Real.log x ≤ Real.log x ^ 6 := by nlinarith
      nlinarith
    nlinarith
  calc |S - g x| ≤ |S - g x'| + |g x' - g x| := abs_sub_le _ _ _
    _ ≤ 128 * max K 0 * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 +
          4 * Cs * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by
        gcongr
        · exact h1.trans hK0
        · exact h2.trans hC
    _ = (128 * max K 0 + 4 * Cs) * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by ring

private lemma log_pow_le_exp : ∀ᶠ x : ℝ in Filter.atTop,
    Real.log x ^ 6 ≤ Real.exp ((Real.log x / Real.log (Real.log x)) ^ ((1 : ℝ) / 3)) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
    Real.tendsto_log_atTop
  have hev := h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 216))
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  filter_upwards [hev, hlog] with x hx hL
  simp only [Function.comp, one_mul, add_zero] at hx
  have hu0 : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlu : 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hu0).mpr hL
  rw [div_lt_iff₀ hu0] at hx
  rw [← Real.exp_log (pow_pos hu0 6), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have h3 : (6 * Real.log (Real.log x)) ^ (3 : ℕ) ≤ Real.log x / Real.log (Real.log x) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h4 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h4
  norm_num at h4
  push_cast
  linarith

end

end SquarefulTwoPowOmegaAsymptotic

open SquarefulTwoPowOmegaAsymptotic in
open Classical in
/-- **Asymptotic for the sum of $2^{\omega(n)}$ over squareful $n$.** Let $\omega(n)$ be the
number of distinct prime factors of $n$, and let $f(n) = 2^{\omega(n)}$ if $n$ is squareful
($n \ne 0$ and $p^2 \mid n$ for every prime $p \mid n$; so $f(1) = 1$) and $f(n) = 0$ otherwise.
There are real constants $C_1$, $C_2$, $C_3$, $C_4$, $c > 0$, $K$ and $x_0$ such that for every
real $x \ge x_0$,
$$\Bigl|\sum_{1 \le n \le x} f(n) - \bigl(C_1 x^{1/2} \log x + C_2 x^{1/2} +
C_3 x^{1/3} \log x + C_4 x^{1/3}\bigr)\Bigr| \le
K x^{1/4} \exp\Bigl(c \Bigl(\frac{\log x}{\log \log x}\Bigr)^{1/3}\Bigr).$$

The paper writes the coefficient as $c_\varepsilon$, "for some $c > 0$", after "let
$\varepsilon > 0$": a constant chosen after $\varepsilon$, not a product with an arbitrarily small
factor. Its proof (equations (28)–(30)) produces, with $T$ the height parameter of its contour,
the exponent $(4 + \varepsilon) c (\log T / \log \log T)^{1/3}$ with $\varepsilon$ small and
$c > 0$ the fixed constant of its contour shift to $\operatorname{Re} s = 1/4 - c/g(T)$, where
$g(T) = (\log T)^{2/3} (\log \log T)^{1/3}$, chosen in terms of the Vinogradov–Korobov
zero-free region and the bound for $1/\zeta$ there (its Lemmas 5 and 6), so the coefficient
stays bounded away from $0$ and the statement is one existential $c > 0$.

Source: Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24
(2024), Article A110, Theorem 1 (`integers-2024-A110-thm-1`). -/
public theorem squareful_two_pow_omega_sum_asymptotic :
    ∃ C₁ C₂ C₃ C₄ c K x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if Nat.IsKFull 2 n then
            (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n else 0) -
          (C₁ * x ^ ((1 : ℝ) / 2) * Real.log x + C₂ * x ^ ((1 : ℝ) / 2) +
            C₃ * x ^ ((1 : ℝ) / 3) * Real.log x + C₄ * x ^ ((1 : ℝ) / 3))| ≤
        K * x ^ ((1 : ℝ) / 4) *
          Real.exp (c * (Real.log x / Real.log (Real.log x)) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C₁, C₂, C₃, C₄, K, x₀, hb⟩ := real_bound
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp log_pow_le_exp
  refine ⟨C₁, C₂, C₃, C₄, 1, max K 0, max (max x₀ x₁) 1, one_pos, fun x hx => ?_⟩
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx₁' : x₁ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have h := hb x hx₀
  have hl := hx₁ x hx₁'
  rw [one_mul]
  calc _ = |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n -
        (C₁ * x ^ ((1 : ℝ) / 2) * Real.log x + C₂ * x ^ ((1 : ℝ) / 2) +
          C₃ * x ^ ((1 : ℝ) / 3) * Real.log x + C₄ * x ^ ((1 : ℝ) / 3))| := rfl
    _ ≤ K * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := h
    _ ≤ max K 0 * x ^ ((1 : ℝ) / 4) * Real.log x ^ 6 := by
        have := Real.log_nonneg hx1
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end MetaMathlibExt
