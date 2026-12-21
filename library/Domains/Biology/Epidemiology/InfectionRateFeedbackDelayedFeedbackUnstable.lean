/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InfectionRateFeedback
public import Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
public import MathlibExt.Analysis.LaplaceTransform.Basic
import MathlibExt.Analysis.FunctionalAnalysis.VolterraBall
import MathlibExt.Analysis.ODE.DiscreteDelay
import MathlibExt.Analysis.PDE.SemilinearFlow.GeneralInstability
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Instability under a long constant feedback delay

When `π / 2 < γ * d`, arbitrarily small perturbations of the equilibrium can escape a fixed
neighbourhood. In logarithmic coordinates the time step of length one delay is an integral
operator. Its linearization has an eigenvalue of modulus greater than one.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

open Real Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
open Domains.Biology.Epidemiology.InfectionRateFeedback

noncomputable section

private abbrev History := Set.Icc (0 : ℝ) 1 →ᵇ ℂ
private abbrev clip := projIcc (0 : ℝ) 1 zero_le_one
private abbrev V := ContinuousMap.complexVolterra

private def endpoint : History →L[ℂ] History :=
  (BoundedContinuousFunction.evalCLM ℂ (1 : unitInterval)).smulRight (1 : History)

private def linearStep (a : ℝ) : History →L[ℂ] History := endpoint - (a : ℂ) • V

-- The two coordinates are independent real logarithmic histories.
private def response (b x : ℝ) := exp (min x b) - 1

private def pairedResponse (b : ℝ) (z : ℂ) : ℂ := ⟨response b z.re, response b z.im⟩

private lemma continuous_pairedResponse (b : ℝ) : Continuous (pairedResponse b) := by
  rw [show pairedResponse b = fun z =>
    (response b z.re : ℂ) + (response b z.im : ℂ) * Complex.I by
    funext z; exact (Complex.re_add_im (pairedResponse b z)).symm]
  unfold response
  fun_prop

private def applyResponse (b : ℝ) (f : History) : History :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun s => pairedResponse b (f s), (continuous_pairedResponse b).comp f.continuous⟩

private def step (a b : ℝ) (f : History) : History :=
  endpoint f - (a : ℂ) • V (applyResponse b f)

private lemma response_error {b x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ min 1 b) :
    |response b x - x| ≤ r ^ 2 := by
  have hx' := hx.trans (hr.trans (min_le_right _ _))
  rw [response, min_eq_left ((le_abs_self _).trans hx')]
  exact (abs_exp_sub_one_sub_id_le (hx.trans (hr.trans (min_le_left _ _)))).trans
    (by nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr hx) (by linarith [abs_nonneg x] :
      0 ≤ r + |x|)])

private lemma step_error (a b : ℝ) (f : History) (hf : ‖f‖ ≤ min 1 b) :
    ‖step a b f - linearStep a f‖ ≤ (‖(a : ℂ)‖ * ‖V‖ * 2) * ‖f‖ ^ 2 := by
  have herr : ‖applyResponse b f - f‖ ≤ 2 * ‖f‖ ^ 2 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    change ‖pairedResponse b (f s) - f s‖ ≤ _
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hre := response_error ((Complex.abs_re_le_norm (f s)).trans (f.norm_coe_le_norm s)) hf
    have him := response_error ((Complex.abs_im_le_norm (f s)).trans (f.norm_coe_le_norm s)) hf
    change |response b (f s).re - (f s).re| + |response b (f s).im - (f s).im| ≤ _
    linarith
  have heq : step a b f - linearStep a f = -((a : ℂ) • V (applyResponse b f - f)) := by
    simp only [step, linearStep, sub_apply, smul_apply, map_sub, smul_sub]
    abel
  rw [heq, norm_neg, norm_smul]
  calc _ ≤ ‖(a : ℂ)‖ * (‖V‖ * (2 * ‖f‖ ^ 2)) := by
          gcongr
          exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
    _ = _ := by ring

private lemma unstable_multiplier {a : ℝ} (ha : π / 2 < a) :
    ∃ μ ∈ spectrum ℂ (linearStep a), 1 < ‖μ‖ := by
  have ha0 : 0 < a := by linarith [pi_pos]
  obtain ⟨z, hz, hpos, _⟩ :=
    MathlibExt.Biology.Dynamics.DelayedLogistic.exists_charFun_eq_zero_re_pos
      (τ := 1) ha0 (by
        rw [MathlibExt.Biology.Dynamics.DelayedLogistic.criticalDelay, div_lt_iff₀ (by positivity)]
        linarith)
  simp only [MathlibExt.Biology.Dynamics.DelayedLogistic.charFun, Complex.ofReal_one, mul_one,
    Complex.exp_neg] at hz
  have hchar : z * Complex.exp z = -(a : ℂ) := by
    field_simp at hz
    linear_combination hz
  let e (s : ℝ) := Complex.exp ((s : ℂ) * z)
  let v : History := BoundedContinuousFunction.mkOfCompact ⟨fun s => e s, by dsimp [e]; fun_prop⟩
  have deriv (s : ℝ) :
      HasDerivAt (fun u => e u * Complex.exp z) (-(a : ℂ) * e s) s := by
    have hd := ((((hasDerivAt_id (s : ℂ)).mul_const z).cexp).comp_ofReal).mul_const (Complex.exp z)
    convert hd using 1 <;> try rfl
    change -(a : ℂ) * e s = (e s * (1 * z)) * Complex.exp z
    rw [← hchar]
    ring
  have heig : linearStep a v = Complex.exp z • v := by
    apply BoundedContinuousFunction.ext
    intro u
    change v 1 * 1 - (a : ℂ) * V v u = Complex.exp z * e u
    rw [ContinuousMap.complexVolterra_apply]
    have hint : (∫ s in 0..(u : ℝ), v (clip s)) = ∫ s in 0..(u : ℝ), e s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le u.2.1] at hs
      rw [clip, projIcc_of_mem zero_le_one (show s ∈ unitInterval from ⟨hs.1, hs.2.trans u.2.2⟩)]
      rfl
    have hc : Continuous (fun s => -(a : ℂ) * e s) := by dsimp [e]; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (u : ℝ))
      (fun s _ => deriv s) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc
    have h0 : e 0 = 1 := by simp [e]
    have h1 : v 1 = Complex.exp z := by change e 1 = _; simp [e]
    rw [h0, one_mul] at hftc
    rw [clip] at hint
    rw [h1, mul_one, hint]
    linear_combination hftc
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun f : History => f 0) h
    exact Complex.exp_ne_zero _ this
  refine ⟨Complex.exp z, ?_, by simpa [Complex.norm_exp] using Real.one_lt_exp_iff.mpr hpos⟩
  rw [ContinuousLinearMap.spectrum_eq]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, hv⟩).mem_spectrum

private lemma response_lipschitz (b : ℝ) (x y : ℝ) :
    |response b x - response b y| ≤ exp b * |x - y| := by
  let K : NNReal := ⟨exp b, (exp_pos b).le⟩
  have he : LipschitzOnWith K exp (Iic b) := by
    apply (convex_Iic b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    · intro t _
      exact (hasDerivAt_exp t).hasDerivWithinAt
    · intro t ht
      change ‖exp t‖ ≤ exp b
      simpa [Real.norm_of_nonneg (exp_pos t).le] using exp_le_exp.mpr ht
  have h := he.dist_le_mul _ (min_le_right x b) _ (min_le_right y b)
  have hm := (LipschitzWith.id.min_const b).dist_le_mul x y
  simp only [Real.dist_eq, id_eq, NNReal.coe_one, one_mul] at hm h
  rw [response, response, sub_sub_sub_cancel_right]
  exact h.trans (mul_le_mul_of_nonneg_left hm K.2)

private lemma exists_paired_solution (a b : ℝ) (f : History) :
    ∃ y : ℝ → ℂ, Continuous y ∧
      (∀ s : unitInterval, y ((s : ℝ) - 1) = f s) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt y (-(a : ℂ) * pairedResponse b (y (t - 1))) (Ici t) t := by
  let F (_ : ℝ) (_ : ℂ) (w : Unit → ℂ) := -(a : ℂ) * pairedResponse b (w ())
  let K : NNReal := ⟨‖(a : ℂ)‖ * (2 * exp b), by positivity⟩
  have hF : ∀ t, LipschitzWith K fun q : ℂ × (Unit → ℂ) => F t q.1 q.2 := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    let z := p.2 ()
    let w := q.2 ()
    have hzw : ‖z - w‖ ≤ dist p q := by
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist p.2 q.2 ()).trans (le_max_right (dist p.1 q.1) _)
    have hr : |z.re - w.re| ≤ dist p q := (Complex.abs_re_le_norm (z - w)).trans hzw
    have hi : |z.im - w.im| ≤ dist p q := (Complex.abs_im_le_norm (z - w)).trans hzw
    have hpair : ‖pairedResponse b z - pairedResponse b w‖ ≤ 2 * exp b * dist p q := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      change |response b z.re - response b w.re| + |response b z.im - response b w.im| ≤ _
      linarith [(response_lipschitz b z.re w.re).trans
          (mul_le_mul_of_nonneg_left hr (exp_pos _).le),
        (response_lipschitz b z.im w.im).trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le)]
    rw [dist_eq_norm]
    change ‖-(a : ℂ) * pairedResponse b z - -(a : ℂ) * pairedResponse b w‖ ≤ _
    rw [← mul_sub, norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_left hpair (norm_nonneg _)).trans_eq (mul_assoc ..).symm
  let φ (s : ℝ) := f (clip (s + 1))
  obtain ⟨y, hy, hsol⟩ := MathlibExt.Analysis.ODE.DiscreteDelay.exists_isDelaySolution
    (f := F) (τ := fun _ => 1) (r := 1) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩)
    (by unfold F; have := continuous_pairedResponse b; fun_prop) hF
    (φ := φ) (f.continuous.comp
      (continuous_projIcc.comp (continuous_id.add continuous_const))).continuousOn
  refine ⟨y, hy, fun s => ?_, hsol.hasDerivWithinAt⟩
  rw [hsol.eqOn_history (show (s : ℝ) - 1 ∈ Icc (-1) 0 from
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)]
  simp [φ, clip, projIcc_of_mem zero_le_one s.2]

-- Consecutive delay intervals are exactly the iterates of the integral operator.
private lemma iterate_eq_segment {a b : ℝ} {f : History} {y : ℝ → ℂ} (hy : Continuous y)
    (hinit : ∀ s : unitInterval, y ((s : ℝ) - 1) = f s)
    (hder : ∀ t, 0 ≤ t →
      HasDerivWithinAt y (-(a : ℂ) * pairedResponse b (y (t - 1))) (Ici t) t)
    (n : ℕ) (s : unitInterval) :
    (step a b)^[n] f s = y (n + (s : ℝ) - 1) := by
  induction n generalizing s with
  | zero => simpa using (hinit s).symm
  | succ n ih =>
    let g := (step a b)^[n] f
    rw [Function.iterate_succ_apply']
    change g 1 * 1 - (a : ℂ) * V (applyResponse b g) s = _
    rw [ContinuousMap.complexVolterra_apply]
    have heq : (∫ t in 0..(s : ℝ), applyResponse b g (clip t)) =
        ∫ t in 0..(s : ℝ), pairedResponse b (y (n + t - 1)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le s.2.1] at ht
      let u : unitInterval := ⟨t, ht.1, ht.2.trans s.2.2⟩
      have hu : clip t = u := projIcc_of_mem _ u.2
      change pairedResponse b (g (clip t)) = _
      rw [hu, ih u]
    have hc : Continuous (fun t : ℝ => -(a : ℂ) * pairedResponse b (y (n + t - 1))) :=
      continuous_const.mul ((continuous_pairedResponse b).comp
        (hy.comp ((continuous_const.add continuous_id).sub continuous_const)))
    have hd (t : ℝ) (ht : 0 ≤ t) :
        HasDerivWithinAt (fun u : ℝ => y (n + u))
          (-(a : ℂ) * pairedResponse b (y (n + t - 1))) (Ici t) t := by
      have h := (hder (n + t) (by positivity)).scomp t
        ((hasDerivWithinAt_id t (Ici t)).const_add (n : ℝ))
        (fun u hu => show (n : ℝ) + t ≤ n + u by linarith [show t ≤ u from hu])
      simpa [Function.comp_def] using h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => y (n + t))
      s.2.1
      (hy.comp (continuous_const.add continuous_id)).continuousOn
      (fun t ht => (hd t ht.1.le).mono Ioi_subset_Ici_self) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hftc
    have h1 : g 1 = y n := by simpa using ih 1
    rw [clip] at heq
    rw [h1, mul_one, heq]
    push_cast
    rw [show (n : ℝ) + 1 + s - 1 = n + s by ring]
    simp only [add_zero] at hftc
    linear_combination hftc

private lemma log_escape {a b : ℝ} (ha : π / 2 < a) (hb : 0 < b) :
    ∃ c > 0, ∀ δ > 0, ∃ y : ℝ → ℝ, Continuous y ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt y (-a * response b (y (t - 1))) (Ici t) t) ∧
      (∀ t ∈ Icc (-1) 0, |y t| < δ) ∧ ∃ t, 0 ≤ t ∧ c < |y t| := by
  obtain ⟨μ, hμ, hμ1⟩ := unstable_multiplier ha
  obtain ⟨ε, hε, hesc⟩ :=
    MathlibExt.Analysis.PDE.SemilinearFlow.GeneralInstability.exists_escape_of_mem_spectrum
      (G := step a b) (x₀ := 0) (C := ‖(a : ℂ)‖ * ‖V‖ * 2)
      (lt_min one_pos hb) (by positivity) (by norm_num : (1 : ℝ) < 2)
      (fun y hy => by simpa using step_error a b y hy) hμ hμ1
  refine ⟨ε / 4, by positivity, fun δ hδ => ?_⟩
  obtain ⟨f, hf, n, _, hn⟩ := hesc (min δ ε) (lt_min hδ hε)
  simp only [sub_zero] at hf hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (hf.trans_le (min_le_right _ _)).not_ge hn
  obtain ⟨z, hz, hinit, hder⟩ := exists_paired_solution a b f
  have hpt : ∃ u : unitInterval, ε / 2 < ‖(step a b)^[n] f u‖ := by
    by_contra! hall
    exact (not_le.mpr (half_lt_self hε)) (hn.trans ((BoundedContinuousFunction.norm_le
      (half_pos hε).le).2 hall))
  obtain ⟨u, hu⟩ := hpt
  let t : ℝ := n + (u : ℝ) - 1
  have ht : 0 ≤ t := by
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    dsimp [t]
    linarith [u.2.1]
  rw [iterate_eq_segment hz hinit hder] at hu
  have hlarge : ε / 4 < |(z t).re| ∨ ε / 4 < |(z t).im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z t)
    change ε / 2 < ‖z t‖ at hu
    by_contra! hsmall
    linarith [hsmall.1, hsmall.2]
  obtain ⟨P, hP, hbig⟩ : ∃ P : ℂ →L[ℝ] ℝ, (P = Complex.reCLM ∨ P = Complex.imCLM) ∧
      ε / 4 < |P (z t)| := hlarge.elim (fun h => ⟨_, Or.inl rfl, h⟩) (fun h => ⟨_, Or.inr rfl, h⟩)
  refine ⟨fun s => P (z s), P.continuous.comp hz, fun s hs => ?_, fun s hs => ?_, t, ht, hbig⟩
  · have hp := P.hasFDerivAt.comp_hasDerivWithinAt s (hder s hs)
    rcases hP with rfl | rfl <;>
      simpa [Function.comp_def, pairedResponse, Complex.mul_re, Complex.mul_im] using hp
  · let v : unitInterval := ⟨s + 1, by linarith [hs.1], by linarith [hs.2]⟩
    have hval : z s = f v := by simpa [v] using hinit v
    change |P (z s)| < δ
    rw [hval]
    have hsmall := (f.norm_coe_le_norm v).trans_lt (hf.trans_le (min_le_left _ _))
    rcases hP with rfl | rfl
    · exact (Complex.abs_re_le_norm _).trans_lt hsmall
    · exact (Complex.abs_im_le_norm _).trans_lt hsmall

-- If I = E exp(-x), the ratio of reproduction to restriction is exp(min(x, log R₀)).
private lemma restriction_ratio {R0 σ lamC : ℝ} (hR : 0 < R0) (hσ : 0 < σ)
    (hlam : 0 < lamC) (x : ℝ) :
    R0 / delayedRestriction σ lamC (feedbackEquilibrium R0 σ lamC * exp (-x)) =
      exp (min x (log R0)) := by
  rw [delayedRestriction, feedbackEquilibrium, exp_neg]
  have hscale : σ * (R0 * lamC / σ * (exp x)⁻¹) / lamC = R0 / exp x := by field_simp
  rw [hscale]
  rcases le_total x (log R0) with hx | hx
  · have hle : exp x ≤ R0 := by simpa [exp_log hR] using exp_le_exp.mpr hx
    rw [min_eq_left hx, max_eq_right ((one_le_div (exp_pos x)).mpr hle)]
    field_simp
  · have hle : R0 ≤ exp x := by simpa [exp_log hR] using exp_le_exp.mpr hx
    rw [min_eq_right hx, exp_log hR, max_eq_left ((div_le_one (exp_pos x)).mpr hle), div_one]

private lemma solution_of_log {γ R0 σ lamC d : ℝ} {y : ℝ → ℝ} (hd : 0 < d)
    (hR : 0 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hy : Continuous y)
    (hder : ∀ t, 0 ≤ t → HasDerivWithinAt y (-(γ * d) * response (log R0) (y (t - 1)))
      (Ici t) t) :
    let I := fun t => feedbackEquilibrium R0 σ lamC * exp (-y (t / d))
    IsDelayedFeedbackSolution γ R0 σ lamC d I I := by
  dsimp only
  refine ⟨fun _ _ => rfl, (show Continuous (fun t => feedbackEquilibrium R0 σ lamC *
    exp (-y (t / d))) by fun_prop).continuousOn, fun t ht => ?_⟩
  have h := (hder (t / d) (div_nonneg ht hd.le)).comp t
    ((hasDerivWithinAt_id t (Ici t)).div_const d)
    (fun s hs => show t / d ≤ s / d from div_le_div_of_nonneg_right hs hd.le)
  have h' := (h.neg.exp).const_mul (feedbackEquilibrium R0 σ lamC)
  rw [restriction_ratio hR hσ hlam, sub_div, div_self hd.ne']
  convert h' using 1 <;> first | rfl | dsimp [response, Function.comp_def]; field_simp

/-- **Instability under a long constant feedback delay (Theorem 1).** Let `γ > 0`, `R₀ > 1`,
`σ > 0`, `λ_C > 0` and `γ d > π / 2`. There is `ε > 0` such that for every `η > 0` some
solution of the delayed feedback equation has history within `η` of `Ĩ⋆ = R₀ λ_C / σ` on
`[-d, 0]` and leaves the `ε`-neighbourhood of `Ĩ⋆` at some time `t ≥ 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (8)–(10). -/
public theorem delayedFeedback_unstable {γ R0 σ lamC d : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hγd : π / 2 < γ * d) :
    ∃ ε > 0, ∀ η > 0, ∃ φ I : ℝ → ℝ, IsDelayedFeedbackSolution γ R0 σ lamC d φ I ∧
      (∀ s ∈ Icc (-d) 0, |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) ∧
      ∃ t, 0 ≤ t ∧ ε < |I t - feedbackEquilibrium R0 σ lamC|
    := by
  let E := feedbackEquilibrium R0 σ lamC
  have hR : 0 < R0 := one_pos.trans hR0
  have hE : 0 < E := by dsimp [E, feedbackEquilibrium]; positivity
  have hd : 0 < d := pos_of_mul_pos_right ((half_pos pi_pos).trans hγd) hγ.le
  obtain ⟨c, hc, hesc⟩ := log_escape hγd (log_pos hR0)
  have hinv : ContinuousAt (fun u : ℝ => log (u / E)) E := by
    apply ContinuousAt.log (by fun_prop)
    simp [hE.ne']
  obtain ⟨r, hr, hsmall⟩ := Metric.continuousAt_iff.mp hinv c hc
  refine ⟨r / 2, half_pos hr, fun η hη => ?_⟩
  have hforward : ContinuousAt (fun x : ℝ => E * exp (-x)) 0 := by fun_prop
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hforward η hη
  obtain ⟨y, hy, hder, hhist, u, hu, hlarge⟩ := hesc δ hδ
  let I (t : ℝ) := E * exp (-y (t / d))
  refine ⟨I, I, solution_of_log hd hR hσ hlam hy hder, fun s hs => ?_, u * d,
    mul_nonneg hu hd.le, ?_⟩
  · have hs' : s / d ∈ Icc (-1) 0 :=
      ⟨(le_div_iff₀ hd).2 (by linarith [hs.1]), div_nonpos_of_nonpos_of_nonneg hs.2 hd.le⟩
    have hdist : dist (y (s / d)) 0 < δ := by simpa [Real.dist_eq] using hhist _ hs'
    simpa [I, E, Real.dist_eq] using (hnear hdist).le
  · by_contra! hclose
    have hdist : dist (I (u * d)) E < r :=
      (show |I (u * d) - E| ≤ r / 2 from hclose).trans_lt (half_lt_self hr)
    have hlog := hsmall hdist
    simp [I, hE.ne', hd.ne'] at hlog
    linarith

end

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
