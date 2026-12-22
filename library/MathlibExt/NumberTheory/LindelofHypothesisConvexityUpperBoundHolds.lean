/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Convexity bound for the Lindelöf growth exponent

This module proves
`MathlibExt.NumberTheory.LindelofHypothesisWanted.convexityUpperBound_holds`.
-/

@[expose] public section

open Filter Asymptotics

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

noncomputable section

/-- The point `1/2 + it` on the critical line. -/
def criticalLinePoint (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- The Lindelöf hypothesis: on the critical line, `ζ(1/2 + it)` grows more
slowly than any positive power of `t` as `t → +∞`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖) =o[atTop]
      (fun t : ℝ ↦ Real.rpow t ε)

/-- A nonnegative exponent `θ` is admitted when every positive `ε` has one
positive constant, chosen before `t`, giving the global pointwise bound. -/
def IsAdmissibleExponent (θ : ℝ) : Prop :=
  0 ≤ θ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ,
          ‖riemannZeta (criticalLinePoint t)‖ ≤
            C * Real.rpow (1 + |t|) (θ + ε)

/-- The infimal nonnegative pointwise-growth exponent `μ_ζ`. -/
noncomputable def lindelofPointwiseGrowthExponent : ENNReal :=
  sInf {x : ENNReal |
    ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ}

/-- The constant `C₆₂ₐ = μ_ζ` of the catalogue Optimization Constants in Mathematics. -/
noncomputable abbrev C62a : ENNReal :=
  lindelofPointwiseGrowthExponent

/-- The source's equivalence between the Lindelöf hypothesis and `C₆₂ₐ = 0`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def conjecture_iff_C62a_eq_zero : Prop :=
  conjecture ↔ C62a = 0

/-- The unconditional convexity upper bound `C₆₂ₐ ≤ 1/4`. -/
def convexityUpperBound : Prop :=
  C62a ≤ ENNReal.ofReal (1 / 4 : ℝ)

end


section Helpers

open Complex

private theorem diffContOnCl_verticalStrip {F : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (h : DifferentiableOn ℂ F (HadamardThreeLines.verticalClosedStrip a b)) :
    DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip a b) := by
  apply DifferentiableOn.diffContOnCl
  have : closure (HadamardThreeLines.verticalStrip a b) =
      HadamardThreeLines.verticalClosedStrip a b := by
    simp only [HadamardThreeLines.verticalStrip, HadamardThreeLines.verticalClosedStrip,
      closure_preimage_re, closure_Ioo hab.ne]
  rw [this]; exact h

/-- `‖cos w‖ ≤ cosh (im w)`. -/
private theorem norm_cos_le_cosh (w : ℂ) : ‖Complex.cos w‖ ≤ Real.cosh w.im := by
  have h2 : Complex.cos w = (Complex.exp (w * I) + Complex.exp (-w * I)) / 2 := by
    rw [← Complex.two_cos]; ring
  have e1 : ‖Complex.exp (w * I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp
  have e2 : ‖Complex.exp (-w * I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp
  rw [h2, Real.cosh_eq, norm_div, Complex.norm_two]
  gcongr
  calc ‖Complex.exp (w * I) + Complex.exp (-w * I)‖
      ≤ ‖Complex.exp (w * I)‖ + ‖Complex.exp (-w * I)‖ := norm_add_le _ _
    _ = Real.exp w.im + Real.exp (-w.im) := by rw [e1, e2]; ring

/-- `cosh x ≤ exp |x|`. -/
private theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- `cosh (x / 2) ^ 2 ≤ cosh x`. -/
private theorem cosh_half_sq_le (x : ℝ) : Real.cosh (x / 2) ^ 2 ≤ Real.cosh x := by
  have h := Real.cosh_two_mul (x / 2)
  have h2 := Real.cosh_sq (x / 2)
  have h3 := Real.one_le_cosh x
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith

/-- On the line `re w = 1/2`: `‖Γ(w)‖ cosh(π im w / 2) ≤ 2`. -/
private theorem norm_Gamma_mul_cosh_half_le {w : ℂ} (hw : w.re = 1 / 2) :
    ‖Complex.Gamma w‖ * Real.cosh (Real.pi * w.im / 2) ≤ 2 := by
  have h1 : 1 - w = (starRingEnd ℂ) w := by
    apply Complex.ext
    · simp [hw]; norm_num
    · simp
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  rw [h1, Complex.Gamma_conj] at hrefl
  have hsin : Complex.sin (↑Real.pi * w) = ↑(Real.cosh (Real.pi * w.im)) := by
    have : ↑Real.pi * w = (↑(Real.pi * w.im) : ℂ) * I + ↑Real.pi / 2 := by
      apply Complex.ext
      · simp [hw]; ring
      · simp
    rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hn := congrArg norm hrefl
  rw [norm_mul, Complex.norm_conj, hsin, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_pos (Real.cosh_pos _)] at hn
  have hc := Real.cosh_pos (Real.pi * w.im)
  have hsq : ‖Complex.Gamma w‖ ^ 2 * Real.cosh (Real.pi * w.im) = Real.pi := by
    rw [sq, hn]; field_simp
  have hhalf := cosh_half_sq_le (Real.pi * w.im)
  have hpi := Real.pi_le_four
  have hG := norm_nonneg (Complex.Gamma w)
  have hch := Real.cosh_pos (Real.pi * w.im / 2)
  have key : (‖Complex.Gamma w‖ * Real.cosh (Real.pi * w.im / 2)) ^ 2 ≤ 4 := by
    calc (‖Complex.Gamma w‖ * Real.cosh (Real.pi * w.im / 2)) ^ 2
        = ‖Complex.Gamma w‖ ^ 2 * Real.cosh (Real.pi * w.im / 2) ^ 2 := by ring
      _ ≤ ‖Complex.Gamma w‖ ^ 2 * Real.cosh (Real.pi * w.im) := by gcongr
      _ = Real.pi := hsq
      _ ≤ 4 := hpi
  nlinarith [mul_nonneg hG hch.le]

/-- On the line `re z = 1/2`: `‖Γ(z) cos(π z / 2)‖ ≤ 2`. -/
private theorem norm_Gamma_mul_cos_le_of_re_eq_half {z : ℂ} (hz : z.re = 1 / 2) :
    ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ ≤ 2 := by
  rw [norm_mul]
  have hc := norm_cos_le_cosh (↑Real.pi * z / 2)
  have him : (↑Real.pi * z / 2 : ℂ).im = Real.pi * z.im / 2 := by simp
  rw [him] at hc
  calc ‖Complex.Gamma z‖ * ‖Complex.cos (↑Real.pi * z / 2)‖
      ≤ ‖Complex.Gamma z‖ * Real.cosh (Real.pi * z.im / 2) := by gcongr
    _ ≤ 2 := norm_Gamma_mul_cosh_half_le hz

/-- On the line `re z = 3/2`: `‖Γ(z) cos(π z / 2)‖ ≤ 1 + 2 |im z|`. -/
private theorem norm_Gamma_mul_cos_le_of_re_eq_three_half {z : ℂ} (hz : z.re = 3 / 2) :
    ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ ≤ 1 + 2 * |z.im| := by
  set w := z - 1 with hw
  have hwre : w.re = 1 / 2 := by simp [hw, hz]; norm_num
  have hwim : w.im = z.im := by simp [hw]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hwre; simp at hwre
  have hz' : z = w + 1 := by simp [hw]
  have hG : Complex.Gamma z = w * Complex.Gamma w := by
    rw [hz', Complex.Gamma_add_one w hw0]
  have hc := norm_cos_le_cosh (↑Real.pi * z / 2)
  have him : (↑Real.pi * z / 2 : ℂ).im = Real.pi * w.im / 2 := by simp [hwim]
  rw [him] at hc
  have hwn : ‖w‖ ≤ 1 / 2 + |z.im| := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = 1 / 2 + |z.im| := by rw [hwre, hwim]; norm_num
  have hK := norm_Gamma_mul_cosh_half_le hwre
  have hK0 : 0 ≤ ‖Complex.Gamma w‖ * Real.cosh (Real.pi * w.im / 2) :=
    mul_nonneg (norm_nonneg _) (Real.cosh_pos _).le
  rw [norm_mul, hG, norm_mul]
  calc ‖w‖ * ‖Complex.Gamma w‖ * ‖Complex.cos (↑Real.pi * z / 2)‖
      ≤ ‖w‖ * (‖Complex.Gamma w‖ * Real.cosh (Real.pi * w.im / 2)) := by
        rw [mul_assoc]; gcongr
    _ ≤ (1 / 2 + |z.im|) * 2 := by
        apply mul_le_mul hwn hK hK0 (by positivity)
    _ = 1 + 2 * |z.im| := by ring

/-- `‖Γ(1/2 + η + it) cos (π (1/2 + η + it) / 2)‖ ≤ C |t| ^ η` for `0 ≤ η ≤ 1` and `|t| ≥ 1`,
by the three-lines theorem on `1/2 ≤ re z ≤ 3/2` with a Gaussian factor localising at
height `t`. -/
private theorem norm_Gamma_mul_cos_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma (((1 / 2 + η : ℝ) : ℂ) + t * Complex.I) *
        Complex.cos (Real.pi * (((1 / 2 + η : ℝ) : ℂ) + t * Complex.I) / 2)‖ ≤ C * |t| ^ η := by
  -- a bound for the real Gamma function on `[1/2, 3/2]`
  obtain ⟨B, hB⟩ : ∃ B, ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ‖Real.Gamma σ‖ ≤ B := by
    apply isCompact_Icc.exists_bound_of_continuousOn
    intro σ hσ
    apply ContinuousAt.continuousWithinAt
    apply (Real.differentiableAt_Gamma _).continuousAt
    intro m hm
    have h0 : (0 : ℝ) < σ := by linarith [hσ.1]
    have h1 : (-(m : ℝ)) ≤ 0 := by simp
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨by norm_num, by norm_num⟩)
  set a : ℝ := 2 * Real.exp (1 / 4) with ha_def
  set b : ℝ := 4 * Real.exp (9 / 4) with hb_def
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine ⟨a + b, fun t₀ ht₀ => ?_⟩
  have ht₀pos : 0 < |t₀| := lt_of_lt_of_le one_pos ht₀
  set L := Real.log |t₀| with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ht₀
  set F : ℂ → ℂ := fun z => Complex.Gamma z * Complex.cos (↑Real.pi * z / 2) *
    Complex.exp (-(z - 1 / 2) * ↑L) * Complex.exp ((z - ↑t₀ * I) ^ 2) with hF
  have hw1 : ∀ z : ℂ, ‖Complex.exp (-(z - 1 / 2) * ↑L)‖ = Real.exp (-(z.re - 1 / 2) * L) := by
    intro z; rw [Complex.norm_exp]; congr 1; simp
  have hw2 : ∀ z : ℂ,
      ‖Complex.exp ((z - ↑t₀ * I) ^ 2)‖ = Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) := by
    intro z; rw [Complex.norm_exp]; congr 1; simp [sq]
  have hFn : ∀ z : ℂ, ‖F z‖ = ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ *
      Real.exp (-(z.re - 1 / 2) * L) * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) := by
    intro z; simp only [hF, norm_mul, hw1, hw2]
  -- differentiability on the right half-plane
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hG : DifferentiableAt ℂ Complex.Gamma z := by
      apply Complex.differentiableAt_Gamma
      intro m hm
      have h0 : (0 : ℝ) < z.re := hz
      rw [hm] at h0
      simp at h0
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (↑Real.pi * z / 2)) z := by fun_prop
    have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-(z - 1 / 2) * ↑L)) z := by fun_prop
    have h4 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((z - ↑t₀ * I) ^ 2)) z := by fun_prop
    exact ((hG.mul h2).mul h3).mul h4
  have hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) := by
    refine diffContOnCl_verticalStrip (by norm_num) (hdiff.mono fun z hz => ?_)
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    change 0 < z.re
    linarith [hz.1]
  -- boundedness on the closed strip
  have hBdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip
      (1 / 2) (3 / 2)) := by
    refine ⟨B * Real.exp (9 / 4) * Real.exp (2 * |t₀| + 1), ?_⟩
    rintro y ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    simp only [Function.comp, hFn]
    have hre0 : 0 < z.re := by linarith [hz.1]
    have h1 : ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ ≤
        B * Real.exp (2 * |z.im|) := by
      rw [norm_mul]
      have hg := MetaMathlibExt.norm_Gamma_le_Gamma_re hre0
      have hgB : Real.Gamma z.re ≤ B := by
        have := hB z.re ⟨hz.1, hz.2⟩
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
      have hc := norm_cos_le_cosh (↑Real.pi * z / 2)
      have him : (↑Real.pi * z / 2 : ℂ).im = Real.pi * z.im / 2 := by simp
      rw [him] at hc
      have hc2 : Real.cosh (Real.pi * z.im / 2) ≤ Real.exp (2 * |z.im|) := by
        refine (cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
        have := Real.pi_le_four
        have := abs_nonneg z.im
        nlinarith
      exact mul_le_mul (hg.trans hgB) (hc.trans hc2) (norm_nonneg _) hB0
    have h2 : Real.exp (-(z.re - 1 / 2) * L) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ z.re - 1 / 2 := by linarith [hz.1]
      nlinarith
    have h3 : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) ≤
        Real.exp (9 / 4) * Real.exp (-(z.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hz.1, hz.2]
    have h4 : Real.exp (2 * |z.im|) * Real.exp (-(z.im - t₀) ^ 2) ≤
        Real.exp (2 * |t₀| + 1) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := abs_sub_abs_le_abs_sub z.im t₀
      have hu := sq_abs (z.im - t₀)
      nlinarith [abs_nonneg (z.im - t₀), sq_nonneg (|z.im - t₀| - 1)]
    calc ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ *
          Real.exp (-(z.re - 1 / 2) * L) * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2)
        ≤ (B * Real.exp (2 * |z.im|)) * 1 *
            (Real.exp (9 / 4) * Real.exp (-(z.im - t₀) ^ 2)) := by
          gcongr
      _ = B * Real.exp (9 / 4) * (Real.exp (2 * |z.im|) * Real.exp (-(z.im - t₀) ^ 2)) := by
          ring
      _ ≤ B * Real.exp (9 / 4) * Real.exp (2 * |t₀| + 1) := by gcongr
  -- the bounds on the two boundary lines
  have ha : ∀ z ∈ re ⁻¹' {(1 / 2 : ℝ)}, ‖F z‖ ≤ a := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [hFn, hz]
    have h1 := norm_Gamma_mul_cos_le_of_re_eq_half hz
    have h3 : Real.exp ((1 / 2 : ℝ) ^ 2 - (z.im - t₀) ^ 2) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (z.im - t₀)]
    calc ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ * Real.exp (-(1 / 2 - 1 / 2) * L) *
          Real.exp ((1 / 2 : ℝ) ^ 2 - (z.im - t₀) ^ 2)
        = ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ *
            Real.exp ((1 / 2 : ℝ) ^ 2 - (z.im - t₀) ^ 2) := by simp
      _ ≤ 2 * Real.exp (1 / 4) := by gcongr
  have hb : ∀ z ∈ re ⁻¹' {(3 / 2 : ℝ)}, ‖F z‖ ≤ b := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    rw [hFn, hz]
    have h1 := norm_Gamma_mul_cos_le_of_re_eq_three_half hz
    have hexpL : Real.exp (-(3 / 2 - 1 / 2) * L) = |t₀|⁻¹ := by
      rw [show -(3 / 2 - 1 / 2 : ℝ) * L = -L by ring, Real.exp_neg, hL, Real.exp_log ht₀pos]
    rw [hexpL]
    set u := |z.im - t₀| with hu
    have hu0 : 0 ≤ u := abs_nonneg _
    have hu2 : (z.im - t₀) ^ 2 = u ^ 2 := (sq_abs _).symm
    have htri : |z.im| ≤ |t₀| + u := by
      have := abs_sub_abs_le_abs_sub z.im t₀
      linarith
    have hnum : 1 + 2 * |z.im| ≤ |t₀| * (3 + 2 * u) := by nlinarith
    have hexp : (3 + 2 * u) * Real.exp (-u ^ 2) ≤ 4 := by
      have h := Real.add_one_le_exp (u ^ 2)
      have hpos := Real.exp_pos (u ^ 2)
      have hmul : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos' := Real.exp_pos (-u ^ 2)
      nlinarith [sq_nonneg (2 * u - 1 / 2)]
    rw [hu2]
    have hsplit : Real.exp ((3 / 2 : ℝ) ^ 2 - u ^ 2) = Real.exp (9 / 4) * Real.exp (-u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hinv : 0 < |t₀|⁻¹ := inv_pos.mpr ht₀pos
    calc ‖Complex.Gamma z * Complex.cos (↑Real.pi * z / 2)‖ * |t₀|⁻¹ *
          (Real.exp (9 / 4) * Real.exp (-u ^ 2))
        ≤ (|t₀| * (3 + 2 * u)) * |t₀|⁻¹ * (Real.exp (9 / 4) * Real.exp (-u ^ 2)) := by
          gcongr; exact h1.trans hnum
      _ = Real.exp (9 / 4) * ((3 + 2 * u) * Real.exp (-u ^ 2)) := by
          field_simp
      _ ≤ Real.exp (9 / 4) * 4 := by gcongr
      _ = b := by rw [hb_def]; ring
  -- apply the three lines theorem at `z₀ = 1/2 + η + i t₀`
  set z₀ : ℂ := ((1 / 2 + η : ℝ) : ℂ) + t₀ * I with hz₀_def
  have hz₀re : z₀.re = 1 / 2 + η := by simp [hz₀_def]
  have hz₀im : z₀.im = t₀ := by simp [hz₀_def]
  have hz₀ : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc,
      hz₀re]
    constructor <;> linarith
  have h3l := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num) hz₀ hd hBdd ha hb
  have hθ : (z₀.re - 1 / 2) / (3 / 2 - 1 / 2) = η := by rw [hz₀re]; ring
  rw [hθ] at h3l
  have hamgm : a ^ (1 - η) * b ^ η ≤ (1 - η) * a + η * b :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) hη0 ha0 hb0 (by ring)
  have hab : (1 - η) * a + η * b ≤ a + b := by nlinarith
  rw [hFn, hz₀re, hz₀im] at h3l
  have hlast : Real.exp (0 : ℝ) ≤ Real.exp ((1 / 2 + η) ^ 2 - (t₀ - t₀) ^ 2) := by
    apply Real.exp_le_exp.mpr; nlinarith
  rw [Real.exp_zero] at hlast
  have hrpow : |t₀| ^ η = Real.exp (L * η) := by
    rw [Real.rpow_def_of_pos ht₀pos]
  have hexpη : Real.exp (-(1 / 2 + η - 1 / 2) * L) * Real.exp (L * η) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  set H := ‖Complex.Gamma z₀ * Complex.cos (↑Real.pi * z₀ / 2)‖ with hH
  have hH0 : 0 ≤ H := norm_nonneg _
  have hE := Real.exp_pos (-(1 / 2 + η - 1 / 2) * L)
  have hE' := Real.exp_pos (L * η)
  have step : H * Real.exp (-(1 / 2 + η - 1 / 2) * L) ≤ a + b := by
    calc H * Real.exp (-(1 / 2 + η - 1 / 2) * L)
        = H * Real.exp (-(1 / 2 + η - 1 / 2) * L) * 1 := by ring
      _ ≤ H * Real.exp (-(1 / 2 + η - 1 / 2) * L) *
            Real.exp ((1 / 2 + η) ^ 2 - (t₀ - t₀) ^ 2) := by gcongr
      _ ≤ a ^ (1 - η) * b ^ η := h3l
      _ ≤ a + b := hamgm.trans hab
  rw [hrpow]
  calc H = H * Real.exp (-(1 / 2 + η - 1 / 2) * L) * Real.exp (L * η) := by
        rw [mul_assoc, hexpη, mul_one]
    _ ≤ (a + b) * Real.exp (L * η) := by gcongr


private theorem gaussian_rpow_le {q : ℝ} (hq2 : q ≤ 2) (v : ℝ) :
    (1 + |v|) ^ q * Real.exp (-v ^ 2) ≤ 2 := by
  have hp : (1 + |v|) ^ q ≤ (1 + |v|) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) hq2
  rw [Real.rpow_two] at hp
  have he := Real.add_one_le_exp (v ^ 2)
  have hc : Real.exp (v ^ 2) * Real.exp (-v ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 + |v|) ^ q * Real.exp (-v ^ 2)
      ≤ (1 + |v|) ^ 2 * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ (2 * Real.exp (v ^ 2)) * Real.exp (-v ^ 2) := by
      gcongr
      nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    _ = 2 := by rw [mul_assoc, hc, mul_one]

private theorem centered_rpow_le {q : ℝ} (hq : 0 ≤ q) (t t₀ : ℝ) :
    (1 + |t|) ^ q ≤ (1 + |t₀|) ^ q * (1 + |t - t₀|) ^ q := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hq
  have := abs_sub_abs_le_abs_sub t t₀
  nlinarith [mul_nonneg (abs_nonneg t₀) (abs_nonneg (t - t₀))]

private theorem midpoint_polynomial_bound {f : ℂ → ℂ} {a b q₀ q₁ : ℝ}
    (hab : a < b) (hf : Differentiable ℂ f)
    (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 2) (hq₁ : 0 ≤ q₁) (hq₁' : q₁ ≤ 2)
    (hg : ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ A * Real.exp (K * |z.im|))
    (hbnd : ∃ C : ℝ, 0 < C ∧
      (∀ z : ℂ, z.re = a → ‖f z‖ ≤ C * (1 + |z.im|) ^ q₀) ∧
      (∀ z : ℂ, z.re = b → ‖f z‖ ≤ C * (1 + |z.im|) ^ q₁)) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ,
      ‖f (((a + b) / 2 : ℝ) + t * I)‖ ≤ D * (1 + |t|) ^ ((q₀ + q₁) / 2) := by
  obtain ⟨A, K, hA, hK, hg⟩ := hg
  obtain ⟨C, hC, hleft, hright⟩ := hbnd
  set R := max (a ^ 2) (b ^ 2) with hR
  have hre : ∀ x : ℝ, a ≤ x → x ≤ b → x ^ 2 ≤ R := by
    intro x hx₀ hx₁
    have ha := le_max_left (a ^ 2) (b ^ 2)
    have hb := le_max_right (a ^ 2) (b ^ 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₀) (sub_nonneg.mpr hx₁)]
  set D := 2 * C * Real.exp R with hD
  have hDpos : 0 < D := by positivity
  refine ⟨D, hDpos, fun t => ?_⟩
  set F : ℂ → ℂ := fun z => f z * Complex.exp ((z - t * I) ^ 2) with hF
  have hFn : ∀ z : ℂ, ‖F z‖ = ‖f z‖ * Real.exp (z.re ^ 2 - (z.im - t) ^ 2) := by
    intro z
    simp only [hF, norm_mul, Complex.norm_exp]
    congr 2
    simp [sq]
  have hbounded : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip a b) := by
    refine ⟨A * Real.exp (R + K * |t| + K ^ 2 / 4), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Function.comp_apply, hFn]
    calc ‖f z‖ * Real.exp (z.re ^ 2 - (z.im - t) ^ 2)
        ≤ (A * Real.exp (K * |z.im|)) * Real.exp (z.re ^ 2 - (z.im - t) ^ 2) := by
          gcongr
          exact hg z hz.1 hz.2
      _ = A * Real.exp (K * |z.im| + z.re ^ 2 - (z.im - t) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ A * Real.exp (R + K * |t| + K ^ 2 / 4) := by
          gcongr
          have := hre z.re hz.1 hz.2
          have := abs_sub_abs_le_abs_sub z.im t
          nlinarith [sq_abs (z.im - t), sq_nonneg (|z.im - t| - K / 2)]
  have hd : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip a b) := by
    apply diffContOnCl_verticalStrip hab
    exact (hf.mul (by fun_prop)).differentiableOn
  have hedge : ∀ q : ℝ, 0 ≤ q → q ≤ 2 → ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ C * (1 + |z.im|) ^ q → ‖F z‖ ≤ D * (1 + |t|) ^ q := by
    intro q hq hq' z hza hzb hz
    rw [hFn]
    have hpoly := hz.trans (mul_le_mul_of_nonneg_left (centered_rpow_le hq z.im t) hC.le)
    calc ‖f z‖ * Real.exp (z.re ^ 2 - (z.im - t) ^ 2)
        ≤ (C * ((1 + |t|) ^ q * (1 + |z.im - t|) ^ q)) *
            (Real.exp R * Real.exp (-(z.im - t) ^ 2)) := by
          apply mul_le_mul hpoly _ (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by have := hre z.re hza hzb; linarith)
      _ = C * Real.exp R * (1 + |t|) ^ q *
          ((1 + |z.im - t|) ^ q * Real.exp (-(z.im - t) ^ 2)) := by ring
      _ ≤ C * Real.exp R * (1 + |t|) ^ q * 2 := by
          gcongr
          exact gaussian_rpow_le hq' (z.im - t)
      _ = D * (1 + |t|) ^ q := by rw [hD]; ring
  set z₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ) + t * I with hz₀
  have hzre : z₀.re = (a + b) / 2 := by simp [hz₀]
  have hzim : z₀.im = t := by simp [hz₀]
  have hzmem : z₀ ∈ HadamardThreeLines.verticalClosedStrip a b := by
    change a ≤ z₀.re ∧ z₀.re ≤ b
    rw [hzre]
    constructor <;> linarith
  have hint := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab hzmem hd
    hbounded
    (fun z hz => hedge q₀ hq₀ hq₀' z (show z.re = a from hz).ge
      (by rw [show z.re = a from hz]; exact hab.le) (hleft z hz))
    (fun z hz => hedge q₁ hq₁ hq₁' z
      (by rw [show z.re = b from hz]; exact hab.le) (show z.re = b from hz).le (hright z hz))
  have hθ : (z₀.re - a) / (b - a) = 1 / 2 := by
    rw [hzre]
    field_simp
    ring
  rw [hθ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hint
  have hrhs : (D * (1 + |t|) ^ q₀) ^ (1 / 2 : ℝ) *
      (D * (1 + |t|) ^ q₁) ^ (1 / 2 : ℝ) = D * (1 + |t|) ^ ((q₀ + q₁) / 2) := by
    rw [Real.mul_rpow hDpos.le (by positivity), Real.mul_rpow hDpos.le (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    rw [mul_mul_mul_comm, ← Real.rpow_add hDpos, ← Real.rpow_add (by positivity)]
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
      show q₀ * (1 / 2) + q₁ * (1 / 2) = (q₀ + q₁) / 2 by ring]
  have hnorm : ‖f z₀‖ ≤ ‖F z₀‖ := by
    rw [hFn, hzim, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
    have hE := Real.one_le_exp (sq_nonneg z₀.re)
    nlinarith [norm_nonneg (f z₀)]
  exact hnorm.trans (hint.trans_eq hrhs)

private noncomputable def entireZeta (s : ℂ) : ℂ :=
  1 + (s - 1) * riemannZeta₀ s

private theorem differentiable_entireZeta : Differentiable ℂ entireZeta := by
  unfold entireZeta
  exact (differentiable_const (1 : ℂ)).add ((differentiable_id.sub_const 1).mul
    differentiable_riemannZeta₀)

private theorem entireZeta_eq {s : ℂ} (hs : s ≠ 1) :
    entireZeta s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_add hs, entireZeta]
  field_simp

private theorem norm_zeta_le_linear {s : ℂ} (hs₀ : 1 / 4 ≤ s.re) (hs₁ : s.re ≤ 3 / 2)
    (him : 1 ≤ |s.im|) : ‖riemannZeta s‖ ≤ 10 * (1 + |s.im|) := by
  have hs : s ≠ 1 := by rintro rfl; norm_num at him
  have hn : ‖s‖ ≤ 3 / 2 + |s.im| :=
    (norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_pos (by linarith)]; linarith)
  have hinv : 1 / ‖s - 1‖ ≤ 1 := by
    rw [div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs))]
    exact him.trans (by simpa using abs_im_le_norm (s - 1))
  have hdiv : ‖s‖ / s.re ≤ 4 * (3 / 2 + |s.im|) := by
    calc ‖s‖ / s.re ≤ (3 / 2 + |s.im|) / (1 / 4) :=
          div_le_div₀ (by positivity) hn (by norm_num) hs₀
      _ = 4 * (3 / 2 + |s.im|) := by ring
  have hz := MetaMathlibExt.norm_riemannZeta_le_of_re_pos (by linarith) hs
  linarith [abs_nonneg s.im]

private theorem norm_entireZeta_exponential :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, -(1 / 2) ≤ s.re → s.re ≤ 3 / 2 →
      ‖entireZeta s‖ ≤ A * Real.exp (4 * |s.im|) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ Set.Icc (3 / 4 : ℝ) (3 / 2), ‖Real.Gamma x‖ ≤ B := by
    refine isCompact_Icc.exists_bound_of_continuousOn fun x hx => ?_
    refine (Real.differentiableAt_Gamma fun n hn => ?_).continuousAt.continuousWithinAt
    linarith [hx.1, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1 ⟨by norm_num, by norm_num⟩)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
    differentiable_entireZeta.continuous.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨max M (max 30 (60 * B)), by positivity, fun s hs₀ hs₁ => ?_⟩
  by_cases him : 1 ≤ |s.im|
  · have hs : s ≠ 1 := by rintro rfl; norm_num at him
    have hnorm : ‖s - 1‖ ≤ 3 * (1 + |s.im|) := by
      have := norm_le_abs_re_add_abs_im (s - 1)
      simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
      have : |s.re - 1| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [abs_nonneg s.im]
    have hpoly : (1 + |s.im|) ^ 2 ≤ Real.exp (2 * |s.im|) := by
      have h := Real.add_one_le_exp |s.im|
      calc (1 + |s.im|) ^ 2 ≤ (Real.exp |s.im|) ^ 2 := by gcongr; linarith
        _ = Real.exp (2 * |s.im|) := by rw [← Real.exp_nat_mul]; norm_num
    rw [entireZeta_eq hs, norm_mul]
    by_cases hre : 1 / 4 ≤ s.re
    · have hζ := norm_zeta_le_linear hre hs₁ him
      calc
        ‖s - 1‖ * ‖riemannZeta s‖ ≤ 30 * (1 + |s.im|) ^ 2 := by
          have hmul := mul_le_mul hnorm hζ (norm_nonneg _) (by positivity)
          nlinarith only [hmul]
        _ ≤ 30 * Real.exp (2 * |s.im|) := by gcongr
        _ ≤ 30 * Real.exp (4 * |s.im|) := by gcongr; nlinarith [abs_nonneg s.im]
        _ ≤ max M (max 30 (60 * B)) * Real.exp (4 * |s.im|) := by
            gcongr
            exact (le_max_left _ _).trans (le_max_right _ _)
    · have hre' : s.re < 1 / 4 := lt_of_not_ge hre
      set w := 1 - s with hw
      have hw₀ : 3 / 4 ≤ w.re := by simp [hw]; linarith
      have hw₁ : w.re ≤ 3 / 2 := by simp [hw]; linarith
      have hwim : |w.im| = |s.im| := by simp [hw]
      have hwn : ∀ n : ℕ, w ≠ -n := by
        intro n hn
        have := congrArg Complex.re hn
        simp only [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hwne : w ≠ 1 := by
        intro hn
        have := congrArg Complex.im hn
        simp [hw] at this
        norm_num [this] at him
      have hfe := riemannZeta_one_sub hwn hwne
      rw [show 1 - w = s by rw [hw]; ring] at hfe
      have hbase : ‖(2 : ℂ) * (2 * ↑Real.pi) ^ (-w)‖ ≤ 2 := by
        rw [norm_mul, show (2 : ℂ) * ↑Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, Complex.norm_two]
        have := Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi) (by linarith : -w.re ≤ 0)
        linarith
      have hΓ : ‖Complex.Gamma w‖ ≤ B :=
        (MetaMathlibExt.norm_Gamma_le_Gamma_re (by linarith)).trans
          ((le_abs_self _).trans (by simpa using hB w.re ⟨hw₀, hw₁⟩))
      have hcos : ‖Complex.cos (↑Real.pi * w / 2)‖ ≤ Real.exp (2 * |s.im|) := by
        refine (norm_cos_le_cosh _).trans ((cosh_le_exp_abs _).trans ?_)
        apply Real.exp_le_exp.mpr
        have hi : (↑Real.pi * w / 2 : ℂ).im = Real.pi * w.im / 2 := by simp
        rw [hi, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two, hwim]
        nlinarith [Real.pi_le_four, abs_nonneg s.im]
      have hζ := norm_zeta_le_linear (by linarith : 1 / 4 ≤ w.re) hw₁ (by rwa [hwim])
      rw [hwim] at hζ
      have hbound : ‖riemannZeta s‖ ≤ 20 * B * (1 + |s.im|) * Real.exp (2 * |s.im|) := by
        rw [hfe, norm_mul, norm_mul, norm_mul]
        calc ‖(2 : ℂ) * (2 * ↑Real.pi) ^ (-w)‖ * ‖Complex.Gamma w‖ *
              ‖Complex.cos (↑Real.pi * w / 2)‖ * ‖riemannZeta w‖
            ≤ 2 * B * Real.exp (2 * |s.im|) * (10 * (1 + |s.im|)) := by gcongr
          _ = _ := by ring
      calc ‖s - 1‖ * ‖riemannZeta s‖
          ≤ (3 * (1 + |s.im|)) *
            (20 * B * (1 + |s.im|) * Real.exp (2 * |s.im|)) := by gcongr
        _ = 60 * B * ((1 + |s.im|) ^ 2 * Real.exp (2 * |s.im|)) := by ring
        _ ≤ 60 * B * (Real.exp (2 * |s.im|) * Real.exp (2 * |s.im|)) := by gcongr
        _ = 60 * B * Real.exp (4 * |s.im|) := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ max M (max 30 (60 * B)) * Real.exp (4 * |s.im|) := by
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
  · have him' : |s.im| ≤ 1 := (lt_of_not_ge him).le
    have hsn : s ∈ Metric.closedBall (0 : ℂ) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have := norm_le_abs_re_add_abs_im s
      have : |s.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hs₁⟩
      linarith
    have hE : 1 ≤ Real.exp (4 * |s.im|) := Real.one_le_exp (by positivity)
    calc ‖entireZeta s‖ ≤ M := hM s hsn
      _ ≤ max M (max 30 (60 * B)) := le_max_left _ _
      _ ≤ max M (max 30 (60 * B)) * Real.exp (4 * |s.im|) := by
          nlinarith [show 0 ≤ max M (max 30 (60 * B)) by positivity]

private theorem norm_zeta_on_right_line {p : ℝ} (hp : 1 < p) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ s : ℂ, s.re = p → ‖riemannZeta s‖ ≤ Z := by
  have hsum : ∀ s : ℂ, s.re = p → Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    intro s hs
    have := Complex.summable_one_div_nat_cpow.mpr (show 1 < s.re by rwa [hs])
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; ring_nf
  set Z := ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ (p : ℂ)‖ with hZ
  have hZ₀ : 0 ≤ Z := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨Z + 1, by positivity, fun s hs => ?_⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rwa [hs])]
  have heq : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = ‖1 / ((n : ℂ) + 1) ^ (p : ℂ)‖ := by
    intro n
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]
    rw [norm_div, norm_div, norm_one,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1) s,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < n + 1) (p : ℂ), hs, Complex.ofReal_re]
  calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ :=
        norm_tsum_le_tsum_norm (hsum s hs).norm
    _ = Z := by simp_rw [heq]; rfl
    _ ≤ Z + 1 := by linarith

private theorem norm_Gamma_cos_one_add {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
    ∃ G : ℝ, 0 < G ∧ ∀ w : ℂ, w.re = 1 + δ →
      ‖Complex.Gamma w * Complex.cos (↑Real.pi * w / 2)‖ ≤
        G * (1 + |w.im|) ^ (1 / 2 + δ) := by
  obtain ⟨C, hC⟩ := norm_Gamma_mul_cos_le (η := 1 / 2 + δ) (by linarith) (by linarith)
  set G := max C (|Real.Gamma (1 + δ)| * Real.exp 2) + 1 with hG
  have hG₀ : 0 < G := by positivity
  refine ⟨G, hG₀, fun w hw => ?_⟩
  have hq : 0 ≤ (1 / 2 : ℝ) + δ := by linarith
  have hp : 1 ≤ (1 + |w.im|) ^ (1 / 2 + δ) := Real.one_le_rpow (by linarith [abs_nonneg w.im]) hq
  by_cases him : 1 ≤ |w.im|
  · have hw' : w = (((1 / 2 + (1 / 2 + δ) : ℝ) : ℂ)) + w.im * I := by
      apply Complex.ext <;> simp [hw]; ring
    have h := hC w.im him
    rw [← hw'] at h
    calc ‖Complex.Gamma w * Complex.cos (↑Real.pi * w / 2)‖ ≤ C * |w.im| ^ (1 / 2 + δ) := h
      _ ≤ G * (1 + |w.im|) ^ (1 / 2 + δ) := by
          apply mul_le_mul
            (by dsimp [G]; linarith [le_max_left C (|Real.Gamma (1 + δ)| * Real.exp 2)])
            (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hq) (by positivity) hG₀.le
  · have him' : |w.im| ≤ 1 := (lt_of_not_ge him).le
    have hg : ‖Complex.Gamma w‖ ≤ |Real.Gamma (1 + δ)| := by
      have := MetaMathlibExt.norm_Gamma_le_Gamma_re (s := w) (by rw [hw]; linarith)
      rw [hw] at this
      exact this.trans (le_abs_self _)
    have hc : ‖Complex.cos (↑Real.pi * w / 2)‖ ≤ Real.exp 2 := by
      refine (norm_cos_le_cosh _).trans ((cosh_le_exp_abs _).trans ?_)
      apply Real.exp_le_exp.mpr
      have hi : (↑Real.pi * w / 2 : ℂ).im = Real.pi * w.im / 2 := by simp
      rw [hi, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      nlinarith [Real.pi_le_four, abs_nonneg w.im]
    rw [norm_mul]
    calc ‖Complex.Gamma w‖ * ‖Complex.cos (↑Real.pi * w / 2)‖
        ≤ |Real.Gamma (1 + δ)| * Real.exp 2 := by gcongr
      _ ≤ G := by dsimp [G]; linarith [le_max_right C (|Real.Gamma (1 + δ)| * Real.exp 2)]
      _ ≤ G * (1 + |w.im|) ^ (1 / 2 + δ) := by nlinarith

private theorem entireZeta_boundary_bounds {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      (∀ s : ℂ, s.re = -δ → ‖entireZeta s‖ ≤ C * (1 + |s.im|) ^ (3 / 2 + δ)) ∧
      (∀ s : ℂ, s.re = 1 + δ → ‖entireZeta s‖ ≤ C * (1 + |s.im|) ^ (1 : ℝ)) := by
  obtain ⟨Z, hZ, hζ⟩ := norm_zeta_on_right_line (p := 1 + δ) (by linarith)
  obtain ⟨G, hG, hΓ⟩ := norm_Gamma_cos_one_add hδ₀ hδ₁
  set C := max (6 * G * Z) (3 * Z) + 1 with hC
  have hC₀ : 0 < C := by positivity
  have hnorm : ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ → ‖s - 1‖ ≤ 3 * (1 + |s.im|) := by
    intro s hs₀ hs₁
    have := norm_le_abs_re_add_abs_im (s - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at this
    have : |s.re - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [abs_nonneg s.im]
  refine ⟨C, hC₀, ?_, ?_⟩
  · intro s hs
    have hsne : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
    set w := 1 - s with hw
    have hwre : w.re = 1 + δ := by simp [hw, hs]
    have hwim : |w.im| = |s.im| := by simp [hw]
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp only [hwre, neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hwne : w ≠ 1 := by
      intro hn
      have := congrArg Complex.re hn
      simp only [hwre, one_re] at this
      linarith
    have hfe := riemannZeta_one_sub hwn hwne
    rw [show 1 - w = s by rw [hw]; ring] at hfe
    have hbase : ‖(2 : ℂ) * (2 * ↑Real.pi) ^ (-w)‖ ≤ 2 := by
      rw [norm_mul, show (2 : ℂ) * ↑Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, Complex.norm_two]
      have := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi) (by rw [hwre]; linarith : -w.re ≤ 0)
      linarith
    have hΓw := hΓ w hwre
    rw [hwim] at hΓw
    have hζs : ‖riemannZeta s‖ ≤ 2 * G * Z * (1 + |s.im|) ^ (1 / 2 + δ) := by
      rw [hfe, show (2 : ℂ) * (2 * ↑Real.pi) ^ (-w) * Complex.Gamma w *
          Complex.cos (↑Real.pi * w / 2) * riemannZeta w =
          ((2 : ℂ) * (2 * ↑Real.pi) ^ (-w)) *
            (Complex.Gamma w * Complex.cos (↑Real.pi * w / 2)) * riemannZeta w by ring,
        norm_mul, norm_mul]
      calc ‖(2 : ℂ) * (2 * ↑Real.pi) ^ (-w)‖ *
            ‖Complex.Gamma w * Complex.cos (↑Real.pi * w / 2)‖ * ‖riemannZeta w‖
          ≤ 2 * (G * (1 + |s.im|) ^ (1 / 2 + δ)) * Z := by gcongr; exact hζ w hwre
        _ = _ := by ring
    rw [entireZeta_eq hsne, norm_mul]
    calc ‖s - 1‖ * ‖riemannZeta s‖
        ≤ (3 * (1 + |s.im|)) * (2 * G * Z * (1 + |s.im|) ^ (1 / 2 + δ)) := by
          gcongr
          exact hnorm s (by rw [hs]) (by rw [hs]; linarith)
      _ = 6 * G * Z * (1 + |s.im|) ^ (3 / 2 + δ) := by
          rw [show (3 / 2 : ℝ) + δ = 1 + (1 / 2 + δ) by ring,
            Real.rpow_add (by positivity) (1 : ℝ) (1 / 2 + δ), Real.rpow_one]
          ring
      _ ≤ C * (1 + |s.im|) ^ (3 / 2 + δ) := by
          gcongr
          dsimp [C]
          linarith [le_max_left (6 * G * Z) (3 * Z)]
  · intro s hs
    have hsne : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
    rw [entireZeta_eq hsne, norm_mul, Real.rpow_one]
    calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (3 * (1 + |s.im|)) * Z := by
          gcongr
          · exact hnorm s (by rw [hs]; linarith) (by rw [hs])
          · exact hζ s hs
      _ = 3 * Z * (1 + |s.im|) := by ring
      _ ≤ C * (1 + |s.im|) := by
          gcongr
          dsimp [C]
          linarith [le_max_right (6 * G * Z) (3 * Z)]

private theorem quarter_isAdmissible : IsAdmissibleExponent (1 / 4 : ℝ) := by
  refine ⟨by norm_num, fun ε hε => ?_⟩
  set δ := min ε (1 / 4) with hδ
  have hδ₀ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ / 2 ≤ ε := by have := min_le_left ε (1 / 4); linarith
  obtain ⟨A, hA, hg⟩ := norm_entireZeta_exponential
  obtain ⟨D, hD, hbound⟩ := midpoint_polynomial_bound (f := entireZeta)
    (a := -δ) (b := 1 + δ) (q₀ := 3 / 2 + δ) (q₁ := 1) (by linarith)
    differentiable_entireZeta (by linarith) (by linarith) (by norm_num) (by norm_num)
    ⟨A, 4, hA, by norm_num, fun s hs₀ hs₁ => hg s (by linarith) (by linarith)⟩
    (entireZeta_boundary_bounds hδ₀ hδ₁)
  refine ⟨3 * D, by positivity, fun t => ?_⟩
  set s := criticalLinePoint t with hs
  have hsre : s.re = 1 / 2 := by simp [hs, criticalLinePoint]
  have hsim : s.im = t := by simp [hs, criticalLinePoint]
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    norm_num at this
  have hseq : (((-δ + (1 + δ)) / 2 : ℝ) : ℂ) + t * I = s := by
    apply Complex.ext <;> simp [hsre, hsim]
  have hbound' : ‖entireZeta s‖ ≤ D * (1 + |t|) ^ (1 + (1 / 4 + δ / 2)) := by
    have h := hbound t
    rw [hseq] at h
    convert h using 1
    congr 2
    ring
  have hfac : 1 + |t| ≤ 3 * ‖s - 1‖ := by
    have hre := abs_re_le_norm (s - 1)
    have him := abs_im_le_norm (s - 1)
    simp only [sub_re, one_re, hsre, sub_im, one_im, hsim, sub_zero] at hre him
    norm_num at hre
    linarith
  have hbase : 0 < 1 + |t| := by positivity
  have hζ : ‖riemannZeta s‖ ≤ 3 * D * (1 + |t|) ^ (1 / 4 + δ / 2) := by
    have hweighted : (1 + |t|) * ‖riemannZeta s‖ ≤
        (1 + |t|) * (3 * D * (1 + |t|) ^ (1 / 4 + δ / 2)) := by
      calc (1 + |t|) * ‖riemannZeta s‖ ≤ 3 * ‖s - 1‖ * ‖riemannZeta s‖ := by
            exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ = 3 * ‖entireZeta s‖ := by rw [entireZeta_eq hsne, norm_mul]; ring
        _ ≤ 3 * (D * (1 + |t|) ^ (1 + (1 / 4 + δ / 2))) := by gcongr
        _ = (1 + |t|) * (3 * D * (1 + |t|) ^ (1 / 4 + δ / 2)) := by
            rw [Real.rpow_add hbase, Real.rpow_one]; ring
    nlinarith only [hweighted, hbase]
  exact hζ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)) (by positivity))

end Helpers

/--
The statement that `C62a ≤ ENNReal.ofReal (1 / 4)` (`convexityUpperBound`).

Harper (2020, §2; quoted from the seminar text, p. 8) writes that general complex analysis
arguments ("convexity") "can prove a bound" with exponent `1/4 + ε`; the catalogue Optimization
Constants in Mathematics lists `1/4` as the convexity bound for its constant C₆₂ₐ.

Source: A. J. Harper, The Riemann zeta function in short intervals [after Najnudel, and Arguin,
Belius, Bourgade, Radziwiłł and Soundararajan], Séminaire Bourbaki, exposé 1161, Astérisque 422
(2020), 391–414, https://doi.org/10.24033/ast.1140 (quoted from the seminar text, no 1159, March
2019, https://www.bourbaki.fr/TEXTES/Exp1159-Harper.pdf); Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems), constant C₆₂ₐ, `constants/62a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known
upper bounds.
-/
public theorem convexityUpperBound_holds : convexityUpperBound
    := by
  change sInf {x : ENNReal | ∃ θ : ℝ, IsAdmissibleExponent θ ∧ x = ENNReal.ofReal θ} ≤
    ENNReal.ofReal (1 / 4 : ℝ)
  exact sInf_le ⟨1 / 4, quarter_isAdmissible, rfl⟩

end MathlibExt.NumberTheory.LindelofHypothesisWanted
