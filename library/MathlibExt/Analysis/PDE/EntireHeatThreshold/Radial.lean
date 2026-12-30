/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A regular positive radial profile at and above the critical exponent

Use the variable `s = ‖x‖² / 2`. The integral equation for the profile `u` reads
`u'(s) = -∫₀¹ t^(N-1) g(s t²) dt` where `g` is the source evaluated on the profile.
Initially cut off the source outside the range of interest. An exponential weight makes the
Volterra operator a contraction on the entire real line. The Pohozaev identity excludes a
first zero, so on the nonnegative half-line the cutoff never changes the source.
-/

noncomputable section

open Filter Topology Metric Set MeasureTheory BoundedContinuousFunction
open scoped NNReal Interval ContDiff

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {p A C : ℝ} {g f u : ℝ → ℝ}

private def averageAt (N : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (N - 1) * g (s * t ^ 2)

private lemma average_cont (N : ℕ) (hg : Continuous g) : Continuous (averageAt N g) := by
  unfold averageAt
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => t ^ (N - 1) * g (s * t ^ 2)) (by unfold Function.uncurry; fun_prop) _ _

private lemma weighted_integral_pos (hA : 0 < A) (hC : 0 ≤ C) (hf : Continuous f)
    (h : ∀ s, ‖f s‖ ≤ C * Real.exp (A * |s|)) {s : ℝ} (hs : 0 ≤ s) :
    ‖∫ t in (0 : ℝ)..s, f t‖ ≤ C / A * Real.exp (A * s) := by
  have hle : (∫ t in (0 : ℝ)..s, ‖f t‖) ≤ ∫ t in (0 : ℝ)..s, C * Real.exp (A * t) := by
    apply intervalIntegral.integral_mono_on hs (hf.norm.intervalIntegrable _ _)
      ((show Continuous (fun t => C * Real.exp (A * t)) by fun_prop).intervalIntegrable _ _)
    intro t ht
    simpa only [abs_of_nonneg ht.1] using h t
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp hA.ne',
    smul_eq_mul, mul_zero, integral_exp, Real.exp_zero] at hle
  refine ((intervalIntegral.norm_integral_le_integral_norm hs).trans hle).trans ?_
  rw [div_eq_mul_inv, mul_sub, mul_one]
  nlinarith [mul_nonneg hC (inv_nonneg.mpr hA.le)]

private lemma weighted_integral (hA : 0 < A) (hC : 0 ≤ C) (hf : Continuous f)
    (h : ∀ s, ‖f s‖ ≤ C * Real.exp (A * |s|)) (s : ℝ) :
    ‖Real.exp (-(A * |s|)) * (∫ t in (0 : ℝ)..s, f t)‖ ≤ C / A := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact weighted_integral_pos hA hC hf h hs
  · have h' := weighted_integral_pos hA hC (hf.comp continuous_neg)
      (fun t => by simpa using h (-t)) (neg_nonneg.mpr hs)
    simp only [Function.comp_apply, intervalIntegral.integral_comp_neg, neg_neg, neg_zero] at h'
    rw [abs_of_nonpos hs, intervalIntegral.integral_symm, norm_neg]
    exact h'

private def liftProfile (A : ℝ) (v : ℝ →ᵇ ℝ) (s : ℝ) := 1 - Real.exp (A * |s|) * v s

private def rhs (N : ℕ) (g : ℝ → ℝ) (A : ℝ) (v : ℝ →ᵇ ℝ) :=
  averageAt N (g ∘ liftProfile A v)

private def transform (N : ℕ) (g : ℝ → ℝ) (A : ℝ) (v : ℝ →ᵇ ℝ) (s : ℝ) :=
  Real.exp (-(A * |s|)) * ∫ t in (0 : ℝ)..s, rhs N g A v t

private lemma rhs_cont (N : ℕ) (hg : Continuous g) (A : ℝ) (v : ℝ →ᵇ ℝ) :
    Continuous (rhs N g A v) := by
  exact average_cont N (hg.comp (by unfold liftProfile; fun_prop))

private lemma transform_cont (N : ℕ) (hg : Continuous g) (A : ℝ) (v : ℝ →ᵇ ℝ) :
    Continuous (transform N g A v) := by
  have hr := rhs_cont N hg A v
  have hint : Continuous (fun s => ∫ t in (0 : ℝ)..s, rhs N g A v t) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
      hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).continuousAt
  exact (show Continuous (fun s => Real.exp (-(A * |s|))) by fun_prop).mul hint

private lemma transform_bound (N : ℕ) (hg : Continuous g) (hA : 0 < A) (hC : 0 ≤ C)
    (hb : ∀ x, ‖g x‖ ≤ C) (v : ℝ →ᵇ ℝ) (s : ℝ) : ‖transform N g A v s‖ ≤ C / A := by
  apply weighted_integral hA hC (rhs_cont N hg A v) _ s
  intro r
  apply le_trans _ (le_mul_of_one_le_right hC (Real.one_le_exp (by positivity)))
  unfold rhs averageAt
  have h (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) :
      ‖t ^ (N - 1) * (g ∘ liftProfile A v) (r * t ^ 2)‖ ≤ C := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hb _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

private lemma transform_difference (N : ℕ) {L : ℝ≥0} (hg : LipschitzWith L g)
    (hA : 0 < A) (hL : 2 * (L : ℝ) ≤ A) (v w : ℝ →ᵇ ℝ) (s : ℝ) :
    dist (transform N g A v s) (transform N g A w s) ≤ (1 / 2 : ℝ) * dist v w := by
  have hv := rhs_cont N hg.continuous A v
  have hw := rhs_cont N hg.continuous A w
  let D := (L : ℝ) * dist v w
  have hd : 0 ≤ D := by unfold D; positivity
  have hdiff (r : ℝ) : ‖rhs N g A v r - rhs N g A w r‖ ≤ D * Real.exp (A * |r|) := by
    let F := fun (V : ℝ →ᵇ ℝ) (t : ℝ) => t ^ (N - 1) * g (liftProfile A V (r * t ^ 2))
    have hF (V : ℝ →ᵇ ℝ) : Continuous (F V) := by
      have hc := hg.continuous
      unfold F liftProfile
      fun_prop
    change ‖(∫ t in (0 : ℝ)..1, F v t) - (∫ t in (0 : ℝ)..1, F w t)‖ ≤ _
    rw [← intervalIntegral.integral_sub ((hF v).intervalIntegrable _ _)
      ((hF w).intervalIntegrable _ _)]
    have h (t : ℝ) (ht : t ∈ Ι (0 : ℝ) 1) : ‖F v t - F w t‖ ≤ D * Real.exp (A * |r|) := by
      rw [uIoc_of_le zero_le_one] at ht
      let y := r * t ^ 2
      have hy : |y| ≤ |r| := by
        unfold y
        rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)
      unfold F
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1.le _), ← dist_eq_norm_sub]
      apply (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ ht.1.le ht.2)).trans
      apply (hg.dist_le_mul _ _).trans
      have hdist : dist (liftProfile A v y) (liftProfile A w y) =
          Real.exp (A * |y|) * dist (v y) (w y) := by
        unfold liftProfile
        rw [dist_sub_left, dist_eq_norm_sub, ← mul_sub, norm_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le, dist_eq_norm_sub]
      rw [hdist, show D * Real.exp (A * |r|) = L * (Real.exp (A * |r|) * dist v w) by
        unfold D; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy hA.le)) (dist_coe_le_dist y) dist_nonneg
          (Real.exp_pos _).le) L.coe_nonneg
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
  unfold transform
  rw [dist_eq_norm_sub, ← mul_sub, ← intervalIntegral.integral_sub
    (hv.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  apply (weighted_integral hA hd (hv.sub hw) hdiff s).trans
  unfold D
  rw [div_le_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_right hL (dist_nonneg (x := v) (y := w))]

private lemma solve_cutoff (N : ℕ) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 = 1 ∧ deriv u = -averageAt N (g ∘ u) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hg one_ne_zero
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hg.continuous
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let A : ℝ := 2 * L + 1
  have hA : 0 < A := by unfold A; positivity
  have hbound (v : ℝ →ᵇ ℝ) := transform_bound N hg.continuous hA hc hC v
  let T : (ℝ →ᵇ ℝ) → ℝ →ᵇ ℝ := fun v => BoundedContinuousFunction.mkOfBound
    ⟨transform N g A v, transform_cont N hg.continuous A v⟩ (2 * (C / A))
      (BoundedContinuousFunction.dist_le_two_norm' (hbound v))
  have ht : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w =>
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun s => ?_⟩
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact transform_difference N hL hA (by unfold A; linarith) v w s
  let v := ht.fixedPoint T
  have hv : T v = v := ht.fixedPoint_isFixedPt
  let u := liftProfile A v
  let F := averageAt N (g ∘ u)
  have hf : Continuous F := rhs_cont N hg.continuous A v
  have heq : u = fun s => 1 - ∫ t in (0 : ℝ)..s, F t := by
    funext s
    have hvs : v s = Real.exp (-(A * |s|)) * ∫ t in (0 : ℝ)..s, F t :=
      congrArg (fun f : ℝ →ᵇ ℝ => f s) hv.symm
    change 1 - Real.exp (A * |s|) * v s = _
    rw [hvs, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hu (s) : HasDerivAt u (-(F s)) s := by
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_sub 1
  have hd : deriv u = -F := funext fun s => (hu s).deriv
  exact ⟨u, contDiff_one_iff_deriv.mpr ⟨fun s => (hu s).differentiableAt, by rw [hd]; exact hf.neg⟩,
    by rw [heq]; simp, hd⟩

private def averagePrime (N : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (N - 1) * (deriv g (s * t ^ 2) * t ^ 2)

private lemma prime_cont (N : ℕ) (hg : ContDiff ℝ 1 g) : Continuous (averagePrime N g) := by
  have hc := hg.continuous_deriv le_rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => t ^ (N - 1) * (deriv g (s * t ^ 2) * t ^ 2))
    (by unfold Function.uncurry; fun_prop) _ _

private lemma average_deriv (N : ℕ) (hg : ContDiff ℝ 1 g) (s : ℝ) :
    HasDerivAt (averageAt N g) (averagePrime N g s) s := by
  let F := fun x t : ℝ => t ^ (N - 1) * g (x * t ^ 2)
  let G := fun x t : ℝ => t ^ (N - 1) * (deriv g (x * t ^ 2) * t ^ 2)
  have hc := hg.continuous
  have hc' := hg.continuous_deriv le_rfl
  have hF (x) : Continuous (F x) := by unfold F; fun_prop
  have hG (x) : Continuous (G x) := by unfold G; fun_prop
  have h : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  let I := Icc (s - 1) (s + 1)
  have hI : I ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (I ×ˢ uIcc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn h.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume) (a := 0) (b := 1) (bound := fun _ => B) hI
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable) ((hF s).intervalIntegrable _ _)
    (hG s).aestronglyMeasurable ?_ (continuous_const.intervalIntegrable _ _) ?_).2
  · exact Eventually.of_forall fun t ht x hx => hB (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · apply Eventually.of_forall
    intro t _ x _
    have hd : HasDerivAt (fun z : ℝ => z * t ^ 2) (t ^ 2) x := by
      simpa using (hasDerivAt_id' x).mul_const (t ^ 2)
    exact (((hg.differentiable one_ne_zero _).hasDerivAt.comp x hd).const_mul (t ^ (N - 1)))

private lemma average_identity (hN : 0 < N) (hg : ContDiff ℝ 1 g) (s : ℝ) :
    N * averageAt N g s + 2 * s * averagePrime N g s = g s := by
  let f := fun t : ℝ => t ^ (N - 1) * g (s * t ^ 2)
  let d := fun t : ℝ => t ^ (N - 1) * (deriv g (s * t ^ 2) * t ^ 2)
  let F := fun t : ℝ => t ^ N * g (s * t ^ 2)
  have hc := hg.continuous
  have hc' := hg.continuous_deriv le_rfl
  have cf : Continuous f := by unfold f; fun_prop
  have cd : Continuous d := by unfold d; fun_prop
  have cF : Continuous (fun t => N * f t + 2 * s * d t) := by fun_prop
  have hder (t : ℝ) : HasDerivAt F (N * f t + 2 * s * d t) t := by
    have ht : HasDerivAt (fun r => s * r ^ 2) (s * (2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_mul s
    have hd := ((hg.differentiable one_ne_zero _).hasDerivAt.comp t ht)
    convert ((hasDerivAt_id' t).pow N).mul hd using 1
    · rfl
    simp only [f, d, Pi.pow_apply, Function.comp_apply]
    rw [show t ^ N = t ^ (N - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hN] ]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (cF.intervalIntegrable 0 1)
  have fi : IntervalIntegrable (fun t => (N : ℝ) * f t) volume 0 1 :=
    (continuous_const.mul cf).intervalIntegrable _ _
  have di : IntervalIntegrable (fun t => 2 * s * d t) volume 0 1 :=
    (continuous_const.mul cd).intervalIntegrable _ _
  rw [intervalIntegral.integral_add fi di, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  simpa [F, f, d, averageAt, averagePrime, zero_pow hN.ne'] using hi

private lemma cutoff_equation (hN : 0 < N) (hg : ContDiff ℝ 1 g) (hu : ContDiff ℝ 1 u)
    (he : deriv u = -averageAt N (g ∘ u)) : ContDiff ℝ 2 u ∧
    ∀ s, N * deriv u s + 2 * s * deriv (deriv u) s = -g (u s) := by
  have h := hg.comp hu
  have hd (s) : HasDerivAt (deriv u) (-averagePrime N (g ∘ u) s) s := by
    rw [he]
    exact (average_deriv N h s).neg
  constructor
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨hu.differentiable one_ne_zero, by simp, contDiff_one_iff_deriv.mpr
      ⟨fun s => (hd s).differentiableAt, ?_⟩⟩
    rw [show deriv (deriv u) = -averagePrime N (g ∘ u) from funext fun s => (hd s).deriv]
    exact (prime_cont N h).neg
  · intro s
    rw [(hd s).deriv, he, Pi.neg_apply]
    have h' := average_identity hN h s
    rw [Function.comp_apply] at h'
    linarith

private def pohozaev (N : ℕ) (p : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  s ^ ((N : ℝ) / 2) * (s * deriv u s ^ 2 + u s ^ (p + 1) / (p + 1) +
    ((N : ℝ) - 2) / 2 * u s * deriv u s)

private lemma pohozaev_deriv (hp : 1 < p) (hu : ContDiff ℝ 2 u) {s : ℝ} (hs : 0 < s)
    (hn : 0 < u s) (he : N * deriv u s + 2 * s * deriv (deriv u) s = -u s ^ p) :
    HasDerivAt (pohozaev N p u) (s ^ ((N : ℝ) / 2 - 1) *
      ((N : ℝ) / (2 * (p + 1)) - (N - 2 : ℝ) / 4) * u s ^ (p + 1)) s := by
  have h₁ := (hu.differentiable (by norm_num) s).hasDerivAt
  have h₂ := (hu.differentiable_deriv_two s).hasDerivAt
  have hpow := h₁.rpow_const (p := p + 1) (Or.inl hn.ne')
  have hr := Real.hasDerivAt_rpow_const (x := s) (p := (N : ℝ) / 2) (Or.inl hs.ne')
  have h := hr.mul ((((hasDerivAt_id' s).mul (h₂.pow 2)).add (hpow.div_const (p + 1))).add
    ((h₁.const_mul ((N - 2 : ℝ) / 2)).mul h₂))
  have hq : 0 < p + 1 := by linarith
  have hrel : s ^ ((N : ℝ) / 2) = s ^ ((N : ℝ) / 2 - 1) * s := by
    rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
  have hd : deriv (deriv u) s = (-u s ^ p - N * deriv u s) / (2 * s) := by
    rw [eq_div_iff (by positivity)]
    linarith
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    add_sub_cancel_right]
  rw [hrel, hd, Real.rpow_add hn, Real.rpow_one]
  field_simp
  ring

private lemma no_first_zero (hN : 0 < N) (hp : 1 < p) (hcrit : (N : ℝ) + 2 ≤ p * (N - 2 : ℝ))
    (hu : ContDiff ℝ 2 u) {S : ℝ} (hS : 0 < S) (hz : u S = 0) (hd : deriv u S < 0)
    (hn : ∀ s ∈ Ioo 0 S, 0 < u s)
    (he : ∀ s ∈ Ioo 0 S, N * deriv u s + 2 * s * deriv (deriv u) s = -u s ^ p) : False := by
  have hdim : 0 < (N : ℝ) / 2 := by positivity
  have hp' : 0 < p + 1 := by linarith
  have hsign : (N : ℝ) / (2 * (p + 1)) - (N - 2 : ℝ) / 4 ≤ 0 := by
    apply sub_nonpos.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc : Continuous (pohozaev N p u) := by
    have h₁ := hu.continuous
    have h₂ := hu.continuous_deriv (by norm_num)
    unfold pohozaev
    fun_prop (disch := positivity)
  have hm : AntitoneOn (pohozaev N p u) (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
    · rw [interior_Icc]
      intro s hs
      exact (pohozaev_deriv hp hu hs.1 (hn _ hs) (he _ hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(pohozaev_deriv hp hu hs.1 (hn _ hs) (he _ hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs.1.le _) hsign)
        (Real.rpow_nonneg (hn _ hs).le _)
  have hle := hm (left_mem_Icc.mpr hS.le) (right_mem_Icc.mpr hS.le) hS.le
  have hzero : pohozaev N p u 0 = 0 := by simp [pohozaev, Real.zero_rpow hdim.ne']
  have hpos : 0 < pohozaev N p u S := by
    simp only [pohozaev, hz, Real.zero_rpow hp'.ne', zero_div, mul_zero, zero_mul, add_zero]
    exact mul_pos (Real.rpow_pos_of_pos hS _) (mul_pos hS (sq_pos_of_ne_zero hd.ne))
  exact (hle.trans_eq hzero).not_gt hpos

private lemma cutoff_source (hp : 1 < p) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ x ≥ 0, 0 ≤ g x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, g x = x ^ p := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hc : ContDiff ℝ 1 (fun x : ℝ => x ^ p) := by
    simpa using Real.contDiff_rpow_const_of_le (n := 1) (p := p) (by simpa using hp.le)
  have hb : ContDiff ℝ 1 (⇑b) := b.contDiff (n := 1)
  refine ⟨fun x => b x * x ^ p, hb.mul hc, b.hasCompactSupport.mul_right,
    fun x hx => mul_nonneg b.nonneg (Real.rpow_nonneg hx _), ?_⟩
  intro x hx
  have hmem : x ∈ closedBall (0 : ℝ) b.rIn := by
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hx.1]
    exact hx.2
  change b x * x ^ p = x ^ p
  rw [b.one_of_mem_closedBall hmem, one_mul]

private lemma profile_decreases (hn : ∀ x ≥ 0, 0 ≤ g x)
    (hu : ContDiff ℝ 1 u) (he : deriv u = -averageAt N (g ∘ u))
    {S : ℝ} (hpos : ∀ s ∈ Icc 0 S, 0 ≤ u s) : AntitoneOn u (Icc 0 S) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hu.continuous.continuousOn
    (hu.differentiable one_ne_zero).differentiableOn ?_
  rw [interior_Icc]
  intro s hs
  rw [he, Pi.neg_apply]
  apply neg_nonpos.mpr
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have hst : s * t ^ 2 ∈ Icc 0 S := ⟨mul_nonneg hs.1.le (sq_nonneg _),
    (mul_le_of_le_one_right hs.1.le (pow_le_one₀ ht.1 ht.2)).trans hs.2.le⟩
  exact mul_nonneg (pow_nonneg ht.1 _) (hn _ (hpos _ hst))

private lemma endpoint_slope (hg : Continuous g) (hg' : ∀ x ≥ 0, 0 ≤ g x)
    (hpow : ∀ x ∈ Icc (0 : ℝ) 1, g x = x ^ p) (hu : Continuous u)
    (he : deriv u = -averageAt N (g ∘ u)) {S : ℝ} (hS : 0 < S) (hz : u S = 0)
    (hpos : ∀ s ∈ Ico 0 S, 0 < u s ∧ u s ≤ 1) : deriv u S < 0 := by
  rw [he, Pi.neg_apply, neg_lt_zero, averageAt]
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) ?_ ?_
  · intro t ht
    have hst : S * t ^ 2 ≤ S := mul_le_of_le_one_right hS.le (pow_le_one₀ ht.1.le ht.2)
    apply mul_nonneg (pow_nonneg ht.1.le _)
    apply hg'
    change 0 ≤ u (S * t ^ 2)
    rcases hst.eq_or_lt with h | h
    · rw [h, hz]
    exact (hpos _ ⟨by positivity, h⟩).1.le
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have h1 := hpos (S * (1 / 2) ^ 2) ⟨by positivity, by linarith⟩
    rw [Function.comp_apply, hpow _ ⟨h1.1.le, h1.2⟩]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos h1.1 _)

private lemma stays_positive (hN : 0 < N) (hp : 1 < p) (hcrit : (N : ℝ) + 2 ≤ p * (N - 2 : ℝ))
    (hg : ContDiff ℝ 1 g) (hg' : ∀ x ≥ 0, 0 ≤ g x) (hpow : ∀ x ∈ Icc (0 : ℝ) 1, g x = x ^ p)
    (hu : ContDiff ℝ 2 u) (h0 : u 0 = 1) (he : deriv u = -averageAt N (g ∘ u))
    (heq : ∀ s, N * deriv u s + 2 * s * deriv (deriv u) s = -g (u s)) :
    ∀ s ≥ 0, 0 < u s := by
  intro r hr
  by_contra! hn
  let D := Icc 0 r ∩ {s | u s ≤ 0}
  have hc : IsCompact D := isCompact_Icc.inter_right (isClosed_le hu.continuous continuous_const)
  obtain ⟨S, hS, hmin⟩ := hc.exists_isLeast ⟨r, right_mem_Icc.mpr hr, hn⟩
  have hzer : u S ≤ 0 := hS.2
  have hs : 0 < S := hS.1.1.lt_of_ne fun h => by
    rw [← h, h0] at hzer
    linarith
  have hpos (t) (ht : t ∈ Ico 0 S) : 0 < u t := lt_of_not_ge fun h =>
    ht.2.not_ge (hmin ⟨⟨ht.1, ht.2.le.trans hS.1.2⟩, h⟩)
  have hz : u S = 0 := by
    refine le_antisymm hS.2 ?_
    apply ge_of_tendsto (hu.continuous.continuousWithinAt (x := S) (s := Iio S)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs)] with t ht ht'
    exact (hpos t ⟨ht', ht⟩).le
  have hn' (t) (ht : t ∈ Icc 0 S) : 0 ≤ u t := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h, hz]
    exact (hpos _ ⟨ht.1, h⟩).le
  have ha := profile_decreases hg' (hu.of_le (by norm_num)) he hn'
  have hle (t) (ht : t ∈ Ico 0 S) : 0 < u t ∧ u t ≤ 1 :=
    ⟨hpos _ ht, (ha (left_mem_Icc.mpr hs.le) ⟨ht.1, ht.2.le⟩ ht.1).trans h0.le⟩
  have hd := endpoint_slope hg.continuous hg' hpow hu.continuous he hs hz hle
  refine no_first_zero hN hp hcrit hu hs hz hd (fun s h => hpos s ⟨h.1.le, h.2⟩) ?_
  intro s h
  have h' := hle s ⟨h.1.le, h.2⟩
  rw [heq, hpow _ ⟨h'.1.le, h'.2⟩]

/-- In dimension `N ≥ 1`, if `p > 1` and `N+2 ≤ p(N-2)`, there is a `C²` profile on the
real line with value one at zero which, for every `s ≥ 0`, takes values in `(0,1]` and
satisfies `N u'(s) + 2s u''(s) = -u(s)^p`. The variable `s` represents half the squared radius. -/
public theorem radial_profile (hN : 1 ≤ N) (hp : 1 < p) (hcrit : (N : ℝ) + 2 ≤ p * (N - 2 : ℝ)) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u 0 = 1 ∧ ∀ s ≥ 0, 0 < u s ∧ u s ≤ 1 ∧
      N * deriv u s + 2 * s * deriv (deriv u) s = -u s ^ p := by
  obtain ⟨g, hg, hk, hg', hpow⟩ := cutoff_source hp
  obtain ⟨u, h₁, h0, he⟩ := solve_cutoff N hg hk
  obtain ⟨hu, heq⟩ := cutoff_equation hN hg h₁ he
  have hpos := stays_positive hN hp hcrit hg hg' hpow hu h0 he heq
  refine ⟨u, hu, h0, ?_⟩
  intro s hs
  have hant := profile_decreases hg' h₁ he (S := s) (fun t ht => (hpos t ht.1).le)
  have hle : u s ≤ 1 := (hant (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs).trans h0.le
  exact ⟨hpos s hs, hle, (heq s).trans (congrArg Neg.neg (hpow _ ⟨(hpos s hs).le, hle⟩))⟩

end MathlibExt.Analysis.PDE.EntireHeatThreshold
