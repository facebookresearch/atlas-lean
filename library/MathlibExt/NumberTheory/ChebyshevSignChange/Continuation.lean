/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ChebyshevSignChange.Abel
import MathlibExt.NumberTheory.LSeries.LandauNonnegative
import MathlibExt.NumberTheory.PrimeCounting.Uniform.PeriodicBounds
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Continuation under an eventual sign assumption

Assume `a` is real with `a² = 1` and `|excess n| = a * excess n` for all sufficiently large `n`.
Landau’s theorem gives absolute convergence for `Re s > 1/2`. There is an analytic nonvanishing
factor on `Re s ≥ 1/2` in the exponential identity on the open half-plane.
-/

noncomputable section

namespace MathlibExt.NumberTheory.ChebyshevRace

open Complex DirichletCharacter LSeries Filter Metric Set
open scoped Topology

/-- The Dirichlet series of the absolute discrepancy on the logarithmic mesh. -/
@[expose] public def raceSeries := LSeries (fun n => (coeff n : ℂ))

private abbrev absc := abscissaOfAbsConv (fun n => (coeff n : ℂ))

private def principal (s : ℂ) := LFunctionTrivChar₁ 4 (2 * s)

private lemma principal_analytic (s : ℂ) : AnalyticAt ℂ principal s :=
  ((differentiable_LFunctionTrivChar₁ 4).comp (differentiable_id.const_mul 2)).analyticAt s

private lemma principal_ne {s : ℂ} (hs : 1 / 2 ≤ s.re) : principal s ≠ 0 := by
  simpa only [principal, regularL_one] using
    regularL_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 4) (s := 2 * s) (by simp; linarith)

private def Q (s : ℂ) := (2 * s - 1) * chi.LFunction s ^ 2 / principal s

private lemma Q_analytic {s : ℂ} (hs : 1 / 2 ≤ s.re) : AnalyticAt ℂ Q s := by
  have h : Differentiable ℂ (fun z => (2 * z - 1) * chi.LFunction z ^ 2) :=
    ((differentiable_id.const_mul 2).sub_const 1).mul ((differentiable_LFunction chi_ne_one).pow 2)
  exact (h.analyticAt s).div (principal_analytic s) (principal_ne hs)

private lemma race_analytic {b : ℝ} (hb : absc ≤ b) :
    AnalyticOnNhd ℂ raceSeries {s | b < s.re} := by
  have h := LSeries_differentiableOn (fun n => (coeff n : ℂ))
  exact (h.mono (fun _ hs => hb.trans_lt (EReal.coe_lt_coe_iff.mpr hs))).analyticOnNhd
    (isOpen_lt continuous_const continuous_re)

private lemma identity_halfplane {A : ℂ} {H : ℂ → ℂ}
    (hH : ∀ z : ℂ, 1 / 2 ≤ z.re → AnalyticAt ℂ H z)
    (he : ∀ z : ℂ, 1 < z.re → exp (A * z * raceSeries z + H z) = Q z)
    {b : ℝ} (hb : absc ≤ b) (hb' : 1 / 2 ≤ b) (hb1 : b ≤ 1) :
    ∀ z : ℂ, b < z.re → exp (A * z * raceSeries z + H z) = Q z := by
  have h : AnalyticOnNhd ℂ (fun z => exp (A * z * raceSeries z + H z)) {s | b < s.re} := by
    intro z hz
    exact (((analyticAt_const.mul analyticAt_id).mul (race_analytic hb z hz)).add
      (hH z (hb'.trans (le_of_lt hz)))).cexp
  exact h.eqOn_of_preconnected_of_eventuallyEq
    (fun _ hz => Q_analytic (hb'.trans (le_of_lt hz))) (convex_halfSpace_re_gt b).isPreconnected
    (z₀ := 2) (by change b < (2 : ℂ).re; norm_num; linarith)
    (by filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz using he z hz)

/-- Suppose `g` is analytic at `w`, `g w ≠ 0`, and `V` is holomorphic on `Re z > Re w`. If
`exp (V z) = (z - w)^k * g z` there near `w` for a natural number `k`, then there is a function
`G` analytic at `w` such that `V z = k * log (z - w) + G z` for all sufficiently close `z` with
`Re z > Re w`. -/
public lemma lift_log {w : ℂ} {V g : ℂ → ℂ} {k : ℕ} (hg : AnalyticAt ℂ g w) (hne : g w ≠ 0)
    (hV : DifferentiableOn ℂ V {z | w.re < z.re})
    (he : ∀ᶠ z in 𝓝 w, w.re < z.re → exp (V z) = (z - w) ^ k * g z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧ ∀ᶠ z in 𝓝 w, w.re < z.re →
      V z = (k : ℂ) * log (z - w) + G z := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (he.and (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne hne)))
  obtain ⟨L, hL, -, hlog⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball w r g
    (fun _ hz => (hs hz).2.1.differentiableAt.differentiableWithinAt)
    (fun _ hz => (hs hz).2.2) (log (g w)) (exp_log hne) (mem_ball_self hr)
  let U := ball w r ∩ {z : ℂ | w.re < z.re}
  let D (z : ℂ) := V z - ((k : ℂ) * log (z - w) + L z)
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hdiff : DifferentiableOn ℂ D U := by
    intro z hz
    have hsl : z - w ∈ slitPlane := mem_slitPlane_iff.mpr (.inl (by
      rw [sub_re]; exact sub_pos.mpr hz.2))
    exact ((hV _ hz.2).mono inter_subset_right).sub
      ((((differentiableAt_id.sub_const w).clog hsl).const_mul (k : ℂ)).differentiableWithinAt.add
        ((hL _ hz.1).mono inter_subset_left))
  have hder : EqOn (deriv D) 0 U := by
    intro z hz
    have hconst : (fun y => exp (D y)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [ho.mem_nhds hz] with y hy
      have hne' : y - w ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_lt hy.2) (congrArg re h.symm))
      unfold D
      rw [exp_sub, exp_add, exp_nat_mul, exp_log hne', hlog y hy.1, (hs hy.1).1 hy.2,
        div_self (mul_ne_zero (pow_ne_zero k hne') (hs hy.1).2.2)]
    have hd := hconst.deriv_eq
    rw [((hdiff.differentiableAt (ho.mem_nhds hz)).hasDerivAt.cexp).deriv, deriv_const'] at hd
    exact (mul_eq_zero.mp hd).resolve_left (exp_ne_zero _)
  have hw : w + (r / 2 : ℝ) ∈ U := by
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (by positivity)]
      linarith
    · change w.re < _
      rw [add_re, ofReal_re]; linarith
  refine ⟨fun z => L z + D (w + (r / 2 : ℝ)),
    (hL.analyticOnNhd isOpen_ball w (mem_ball_self hr)).add analyticAt_const, ?_⟩
  filter_upwards [ball_mem_nhds w hr] with z hz hzr
  have h := ho.is_const_of_deriv_eq_zero
    ((convex_ball w r).inter (convex_halfSpace_re_gt w.re)).isPreconnected hdiff hder
      (show z ∈ U from ⟨hz, hzr⟩) hw
  rw [← h]
  unfold D
  ring

private lemma landau {A : ℂ} {H : ℂ → ℂ} (hA : A ≠ 0)
    (hH : ∀ z : ℂ, 1 / 2 ≤ z.re → AnalyticAt ℂ H z)
    (he : ∀ z : ℂ, 1 < z.re → exp (A * z * raceSeries z + H z) = Q z) :
    absc ≤ ((1 / 2 : ℝ) : EReal) := by
  by_contra! h
  let b := absc.toReal
  have hb : absc = b := (EReal.coe_toReal
    (ne_of_lt (abscissa_le.trans_lt (by rw [← EReal.coe_one]; exact EReal.coe_lt_top 1)))
    (ne_of_gt (lt_of_le_of_lt bot_le h))).symm
  have hb' : 1 / 2 < b := EReal.coe_lt_coe_iff.mp (h.trans_eq hb)
  have hb1 : b ≤ 1 := EReal.coe_le_coe_iff.mp (by rw [← hb, EReal.coe_one]; exact abscissa_le)
  have hq : Q b ≠ 0 := div_ne_zero (mul_ne_zero
    (show 2 * (b : ℂ) - 1 ≠ 0 by
      intro heq; have := congrArg re heq; simp at this; linarith)
    (pow_ne_zero 2 (beta_ne_zero (by linarith : 0 < b)))) (principal_ne hb'.le)
  have hid := identity_halfplane hH he hb.le hb'.le hb1
  let V (z : ℂ) := A * z * raceSeries z + H z
  have hv : DifferentiableOn ℂ V {z | b < z.re} := fun z hz =>
    ((((differentiableAt_id.const_mul A).mul (race_analytic hb.le z hz).differentiableAt).add
      (hH z (hb'.le.trans (le_of_lt hz))).differentiableAt)).differentiableWithinAt
  obtain ⟨G, hg, hge⟩ := lift_log (k := 0) (Q_analytic hb'.le) hq hv
    (Eventually.of_forall (fun z hz => by rw [pow_zero, one_mul]; exact hid z hz))
  have hden : A * (b : ℂ) ≠ 0 := mul_ne_zero hA (ofReal_ne_zero.mpr (by linarith))
  have hg' : AnalyticAt ℂ (fun z => (G z - H z) / (A * z)) b :=
    (hg.sub (hH b hb'.le)).div (analyticAt_const.mul analyticAt_id) hden
  let U := {z : ℂ | DifferentiableAt ℂ (fun y => (G y - H y) / (A * y)) z ∧
    (b < z.re → V z = (↑(0 : ℕ) : ℂ) * log (z - b) + G z) ∧ A * z ≠ 0}
  have hU : U ∈ 𝓝 (b : ℂ) := (analyticAt_iff_eventually_differentiableAt.mp hg').and
    (hge.and ((continuous_const.mul continuous_id).continuousAt.eventually_ne hden))
  refine MetaMathlibExt.landau_dirichlet_series coeff coeff_nonneg hb
    ⟨U, hU, _, fun z hz => hz.1.differentiableWithinAt, ?_⟩
  intro z hz hzr
  have hgz := hz.2.1 hzr
  simp only [Nat.cast_zero, zero_mul, zero_add, V] at hgz
  rw [← hgz, add_sub_cancel_right, mul_div_cancel_left₀ _ hz.2.2]
  rfl

/-- The completed beta function in the coordinate centered on the critical line. -/
@[expose] public def completed (z : ℂ) := chi.completedLFunction (z + 1 / 2)

/-- The completed Dirichlet beta function shifted by one half is holomorphic on the whole
complex plane. -/
public lemma completed_entire : Differentiable ℂ completed :=
  (differentiable_completedLFunction chi_ne_one).comp (differentiable_id.add_const _)

/-- The centered completed Dirichlet beta function is nonzero at the origin. -/
public lemma completed_zero_ne : completed 0 ≠ 0 := by
  intro h
  apply beta_ne_zero (show 0 < (1 / 2 : ℝ) by norm_num)
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inr (by decide))]
  simp only [completed, zero_add] at h
  rw [ofReal_div, ofReal_one, ofReal_ofNat, h, zero_div]

private lemma formula {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) :
    ∃ H : ℂ → ℂ, (∀ z : ℂ, 1 / 2 ≤ z.re → AnalyticAt ℂ H z) ∧
      ∀ z : ℂ, 1 < z.re → exp (-2 * (a : ℂ) * z * raceSeries z + H z) = Q z := by
  obtain ⟨E, hE, he⟩ := abel_formula hd
  refine ⟨fun z => 2 * (a : ℂ) * E z + eulerRemainder z, fun z hz =>
    (analyticAt_const.mul (hE z (by linarith))).add (eulerRemainder_analytic (by linarith)), ?_⟩
  intro z hz
  have ha' : (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  have ht : 2 * z - 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hab : z * raceSeries z = -(a : ℂ) * primeSum z + E z := he z hz
  have heq : -2 * (a : ℂ) * z * raceSeries z + (2 * (a : ℂ) * E z + eulerRemainder z) =
      2 * primeSum z + eulerRemainder z := by
    linear_combination -2 * (a : ℂ) * hab + 2 * primeSum z * ha'
  rw [heq, Q, eq_div_iff (principal_ne (by linarith)), principal, LFunctionTrivChar₁,
    Function.update_of_ne (sub_ne_zero.mp ht), mul_left_comm, beta_square hz]

/-- Suppose `a` is real with `a² = 1` and `|excess n| = a * excess n` for all sufficiently large
`n`. The abscissa of absolute convergence of the race series is at most `1/2`. There is a
function `B` analytic and nonzero at each point with `Re z ≥ 1/2` such that for `Re z > 1/2`,
`exp (-2 * a * z * raceSeries z)` equals `(2 * z - 1) * completed (z - 1/2)^2 * B z`. -/
public theorem continuation {a : ℝ} (ha : a ^ 2 = 1)
    (hd : ∀ᶠ n in atTop, |excess n| = a * excess n) :
    abscissaOfAbsConv (fun n => (coeff n : ℂ)) ≤ ((1 / 2 : ℝ) : EReal) ∧
    ∃ B : ℂ → ℂ, (∀ z : ℂ, 1 / 2 ≤ z.re → AnalyticAt ℂ B z ∧ B z ≠ 0) ∧
      ∀ z : ℂ, 1 / 2 < z.re → exp (-2 * (a : ℂ) * z * raceSeries z) =
        (2 * z - 1) * completed (z - 1 / 2) ^ 2 * B z := by
  obtain ⟨H, hH, he⟩ := formula ha hd
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hb := landau (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha0)) hH he
  let G (z : ℂ) := (Gammaℝ (z + 1))⁻¹
  refine ⟨hb, fun z => G z ^ 2 / principal z * exp (-H z), ?_, ?_⟩
  · intro z hz
    have hg : AnalyticAt ℂ G z :=
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)).analyticAt _
    have hgn : G z ≠ 0 := inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    exact ⟨(((hg.pow 2).div (principal_analytic z) (principal_ne hz)).mul (hH z hz).neg.cexp),
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 hgn) (principal_ne hz)) (exp_ne_zero _)⟩
  intro z hz
  have hh := identity_halfplane hH he hb le_rfl (by norm_num) z hz
  rw [← add_sub_cancel_right (-2 * (a : ℂ) * z * raceSeries z) (H z), sub_eq_add_neg, exp_add,
    hh, Q, LFunction_eq_completed_div_gammaFactor _ _ (.inr (by decide)), chi_odd.gammaFactor_def,
    completed, sub_add_cancel]
  unfold G
  ring

end MathlibExt.NumberTheory.ChebyshevRace
