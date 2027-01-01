/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import MathlibExt.Analysis.Complex.Wiman

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import MathlibExt.Analysis.SpecialFunctions.QPochhammer

/-!
# A counterexample to the conjectured Hayman bound

For the entire function $P(z) = \prod_{j\ge 0}(1 + z q^j)$ with $q = (-3+4i)10^{-30}$,
the Hayman function is eventually at most $1/4 - 10^{-30}$. At each large radius with positive
curvature, logarithmic derivatives at a point of maximum modulus give this estimate. The zeros of
the product show that it is transcendental, proving
`MathlibExt.Analysis.AMR22Problem2017Wanted.conjecture_refuted`.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2017`, dataset id 2302017), CC BY 4.0, from ulamai/UnsolvedMath:
"If f is a non-constant entire function and b(r) = (r d/dr)² log M(r,f), then
limsup_{r→∞} b(r) ≥ A with 0.18 < A ≤ 1/4 (Hayman). What is the best value of A?
It seems fair to conjecture the correct constant is 1/4." The source update excludes
monomials and reports that Kjellberg disproved the `1/4` conjecture.
-/

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem2017Wanted

/-- Maximum modulus function `M(r, f)`: supremum of `‖f z‖` over `‖z‖ ≤ r`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ z : ℂ, ‖z‖ ≤ r ∧ y = ‖f z‖ }

/-- Log maximum modulus `log M(r, f)`. -/
noncomputable def logMaxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (maxModulus f r)

/-- First-order operator `r d/dr` applied to `g` at `r`, with Mathlib's total `deriv`: the
derivative is taken to be `0` at a radius where `g` is not differentiable. -/
noncomputable def theta (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv g r

/-- Hayman function `b(r) = (r d/dr)^2 log M(r, f)`. Both derivatives are total (see `theta`): at a
radius where the function being differentiated has no derivative, its derivative is taken to be
`0`, so `b(r)` is defined for every real `r`. Wherever `log M(·, f)` is twice differentiable on a
neighbourhood of `r`, `b(r)` is the classical value; at the other radii it is the value this
convention produces, and those radii are not excluded from `haymanLimsup`. -/
noncomputable def haymanB (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  theta (fun s => theta (logMaxModulus f) s) r

/-- The extended-real limsup of `b(r)`, which records `+∞` for an unbounded-above
Hayman function. -/
noncomputable def haymanLimsup (f : ℂ → ℂ) : EReal :=
  Filter.limsup (fun r : ℝ => (haymanB f r : EReal)) Filter.atTop

/-- The lower bound with the conjectured constant `1 / 4`: every transcendental entire `f` has
`limsup b(r) ≥ 1 / 4`, the limsup taken in the extended reals. It does not assert that `1 / 4`
cannot be replaced by a larger constant (the historical claim that `1 / 4` is the best constant).
The source's Update 2.17 records that Kjellberg disproved this lower bound. -/
def conjecture : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
    haymanLimsup f ≥ ((1 / 4 : ℝ) : EReal)

open MetaMathlibExt.QPochhammer

private theorem entire_product {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ (fun z => qPochhammerInfRaw z q) := by
  intro z
  let U := Metric.ball (0 : ℂ) (‖z‖ + 1)
  have hz : z ∈ U := by simp [U, Metric.mem_ball]
  have hsum := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖z‖ + 1)
  have hlim := Summable.hasProdLocallyUniformlyOn_nat_one_add (f := fun n (w : ℂ) => -w * q ^ n)
    (K := U) Metric.isOpen_ball hsum (.of_forall fun n w hw => by
      rw [norm_mul, norm_neg, norm_pow]
      exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (by positivity))
    (fun _ => by fun_prop)
  have hd := hlim.differentiableOn (Filter.Eventually.of_forall fun s => by
    change DifferentiableOn ℂ (fun w : ℂ => ∏ i ∈ s, (1 + -w * q ^ i)) U
    fun_prop) Metric.isOpen_ball
  simpa [qPochhammerInfRaw, sub_eq_add_neg, neg_mul] using
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

private theorem transcendental_product {q : ℂ} (hq₀ : q ≠ 0) (hq : ‖q‖ < 1) :
    Complex.IsTranscendental (fun z => qPochhammerInfRaw z q) := by
  rintro ⟨p, hp⟩
  have hi : Function.Injective (fun n : ℕ => (q ^ n)⁻¹) := by
    intro i j hij
    apply (pow_right_strictAnti₀ (norm_pos_iff.mpr hq₀) hq).injective
    simpa using congrArg norm (inv_injective hij)
  have hp0 : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective hi).mono ?_)
    rintro w ⟨n, rfl⟩
    change p.eval ((q ^ n)⁻¹) = 0
    rw [← hp]
    exact tprod_of_exists_eq_zero ⟨n, by simp [pow_ne_zero n hq₀]⟩
  simpa [hp0, qPochhammerInfRaw] using hp 0

open Filter Set
open scoped Topology

private theorem theta_exp (g : ℝ → ℝ) (x : ℝ) :
    theta g (Real.exp x) = deriv (g ∘ Real.exp) x := by
  by_cases hg : DifferentiableAt ℝ g (Real.exp x)
  · rw [deriv_comp x hg (Real.differentiableAt_exp), Real.deriv_exp, theta, mul_comm]
  have hcomp : ¬ DifferentiableAt ℝ (g ∘ Real.exp) x := by
    intro hc
    apply hg
    have hlog : DifferentiableAt ℝ (g ∘ Real.exp) (Real.log (Real.exp x)) := by
      rwa [Real.log_exp]
    have hd := hlog.comp (Real.exp x) (Real.differentiableAt_log (Real.exp_pos x).ne')
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (Real.exp_pos x)] with y hy
    simp [Function.comp_def, Real.exp_log hy]
  simp [theta, deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hcomp]

private theorem haymanB_exp (f : ℂ → ℂ) (x : ℝ) :
    haymanB f (Real.exp x) = deriv (deriv (logMaxModulus f ∘ Real.exp)) x := by
  rw [haymanB, theta_exp]
  congr 2
  funext t
  exact theta_exp _ t

private theorem maxModulus_attained {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖f z‖ = maxModulus f r ∧
      ∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ ≤ ‖f z‖ := by
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := r)) (Metric.nonempty_ball.mpr hr)
    hf.diffContOnCl
  rw [frontier_ball _ hr.ne'] at hz
  rw [closure_ball _ hr.ne'] at hmax
  have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
  have hle (w : ℂ) (hw : ‖w‖ ≤ r) : ‖f w‖ ≤ ‖f z‖ :=
    hmax <| mem_closedBall_zero_iff.mpr hw
  refine ⟨z, hzr, le_antisymm ?_ ?_, hle⟩
  · unfold maxModulus
    refine le_csSup ?_ ⟨z, hzr.le, rfl⟩
    exact ⟨‖f z‖, fun _ ⟨w, hw, he⟩ => he ▸ hle w hw⟩
  · exact csSup_le ⟨‖f z‖, z, hzr.le, rfl⟩ (fun _ ⟨w, hw, he⟩ => he ▸ hle w hw)

private theorem log_norm_deriv {F : ℝ → ℂ} {v : ℂ} {x : ℝ} (h : HasDerivAt F v x)
    (hn : F x ≠ 0) : HasDerivAt (fun t => Real.log ‖F t‖) (v / F x).re x := by
  have hd := ((h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2)
  have he (t : ℝ) : Real.log (‖F t‖ ^ 2) / 2 = Real.log ‖F t‖ := by
    rw [Real.log_pow]; ring
  simp only [he] at hd
  apply hd.congr_deriv
  rw [← Complex.normSq_eq_norm_sq, Complex.div_re]
  rw [Complex.inner]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem log_norm_line {F : ℂ → ℂ} {z v : ℂ} (hd : DifferentiableAt ℂ F z)
    (hn : F z ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖F (z + t * v)‖) (logDeriv F z * v).re 0 := by
  have hline := (((hasDerivAt_id (0 : ℂ)).mul_const v).const_add z).comp_ofReal
  have hz : HasDerivAt (fun t : ℝ => z + t * v) v 0 := by simpa using hline
  have h := hd.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt_of_eq 0 hz (by simp)
  have ht : HasDerivAt (fun t : ℝ => F (z + t * v)) (deriv F z * v) 0 := by
    simpa [Function.comp_def] using h
  convert log_norm_deriv ht (by simpa using hn) using 1
  simp only [Complex.ofReal_zero, zero_mul, add_zero, logDeriv_apply]
  congr 1
  ring

private theorem log_slope_at_max {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (hz : ‖f (Complex.exp z)‖ = maxModulus f (Real.exp z.re))
    (hn : f (Complex.exp z) ≠ 0)
    (hd : DifferentiableAt ℝ (logMaxModulus f ∘ Real.exp) z.re) :
    logDeriv (f ∘ Complex.exp) z = deriv (logMaxModulus f ∘ Real.exp) z.re := by
  let F := f ∘ Complex.exp
  let g := logMaxModulus f ∘ Real.exp
  have hF : Differentiable ℂ F := hf.comp Complex.differentiable_exp
  have hpos : ∀ᶠ w in 𝓝 z, 0 < ‖F w‖ :=
    hF.continuous.norm.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hn))
  have hminor : ∀ᶠ w in 𝓝 z, Real.log ‖F w‖ ≤ g w.re := by
    filter_upwards [hpos] with w hw
    apply Real.log_le_log hw
    obtain ⟨v, _, hmv, hm⟩ := maxModulus_attained hf (Real.exp_pos w.re)
    rw [← hmv]
    exact hm _ (Complex.norm_exp _).le
  have heq : Real.log ‖F z‖ = g z.re := congrArg Real.log hz
  have hdir (v : ℂ) : (logDeriv F z * v).re = deriv g z.re * v.re := by
    let l (t : ℝ) : ℂ := z + t * v
    have hl : Continuous l := by dsimp [l]; fun_prop
    have h0 : l 0 = z := by simp [l]
    have hg : HasDerivAt (fun t : ℝ => g (l t).re) (deriv g z.re * v.re) 0 := by
      have hd' := hd.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add
        z.re) (by simp)
      simpa [l, g, Function.comp_def] using hd'
    have hmin : IsLocalMin (fun t : ℝ => g (l t).re - Real.log ‖F (l t)‖) 0 := by
      filter_upwards [(hl.tendsto' 0 z h0) hminor] with t ht
      simpa [h0, heq] using sub_nonneg.mpr ht
    have hder := hg.sub (log_norm_line (hF z) hn (v := v))
    linarith [hmin.hasDerivAt_eq_zero hder]
  apply Complex.ext
  · simpa [F, g] using hdir 1
  · simpa [F] using congrArg Neg.neg (hdir Complex.I)

/-- Compare the complex and real secant slopes along a sequence on which the analytic
function is real. Only convergence of the imaginary coordinates is required. -/
private theorem real_slope_identity {A : ℂ → ℂ} {g : ℝ → ℝ} {z H : ℂ} {b : ℝ}
    (hA : HasDerivAt A H z) (hg : HasDerivAt g b z.re) {u : ℕ → ℂ}
    (hu : Tendsto u atTop (𝓝 z)) (hneq : ∀ n, (u n).re ≠ z.re)
    (hvalues : ∀ᶠ n in atTop, A (u n) = (g (u n).re : ℂ)) :
    b * H.re = H.normSq := by
  have hur := Complex.continuous_re.continuousAt.tendsto.comp hu
  have hz : A z = (g z.re : ℂ) := tendsto_nhds_unique_of_eventuallyEq
    (hA.continuousAt.tendsto.comp hu)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.continuousAt.tendsto.comp hur)) hvalues
  have hs := hA.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu, .of_forall fun n h => hneq n (congrArg Complex.re h)⟩)
  have ht := hg.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hur, .of_forall hneq⟩)
  apply tendsto_nhds_unique_of_eventuallyEq
    (ht.mul (Complex.continuous_re.continuousAt.tendsto.comp hs))
    (Complex.continuous_normSq.continuousAt.tendsto.comp hs)
  filter_upwards [hvalues] with n hn
  let s := slope A z (u n)
  have hstep : s * (u n - z) = ((g (u n).re - g z.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ← hn, ← hz]
    dsimp [s]
    rw [slope_def_field]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => hneq n (congrArg Complex.re h))
  have he := congrArg Complex.re (congrArg (fun w : ℂ => (starRingEnd ℂ s) * w) hstep)
  change ((starRingEnd ℂ s) * (s * (u n - z))).re =
    ((starRingEnd ℂ s) * ((g (u n).re - g z.re : ℝ) : ℂ)).re at he
  rw [← mul_assoc, mul_comm _ s, Complex.mul_conj] at he
  have he' : s.normSq * ((u n).re - z.re) = (g (u n).re - g z.re) * s.re := by
    simpa [Complex.mul_re, mul_comm] using he
  change slope g z.re (u n).re * s.re = s.normSq
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr (hneq n)]
  linarith

private theorem curvature_at_max {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf₀ : f 0 ≠ 0)
    (x : ℝ) (hb : 0 < haymanB f (Real.exp x)) :
    ∃ z : ℂ, z.re = x ∧ ‖f (Complex.exp z)‖ = maxModulus f (Real.exp x) ∧
      (logDeriv (f ∘ Complex.exp) z).im = 0 ∧
      haymanB f (Real.exp x) * (deriv (logDeriv (f ∘ Complex.exp)) z).re =
        (deriv (logDeriv (f ∘ Complex.exp)) z).normSq := by
  let g := logMaxModulus f ∘ Real.exp
  let F := f ∘ Complex.exp
  have hF : Differentiable ℂ F := hf.comp Complex.differentiable_exp
  rw [haymanB_exp] at hb ⊢
  change 0 < deriv (deriv g) x at hb
  have hd : DifferentiableAt ℝ (deriv g) x := by
    by_contra h
    exact hb.ne' (deriv_zero_of_not_differentiableAt h)
  let t (n : ℕ) := x + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : x < t n := by dsimp [t]; exact lt_add_of_pos_right _ (by positivity)
  have htx : Tendsto t atTop (𝓝 x) := by
    simpa [t] using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htx' : Tendsto t atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨htx, .of_forall fun n => (ht n).ne'⟩
  have hnz : ∀ᶠ n in atTop, deriv g (t n) ≠ 0 := by
    by_cases h0 : deriv g x = 0
    · simpa only [h0] using htx'.eventually (hd.hasDerivAt.eventually_ne hb.ne')
    · exact (hd.continuousAt.tendsto.comp htx).eventually_ne h0
  choose v hv hvm hm using fun n => maxModulus_attained hf (Real.exp_pos (t n))
  have hv₀ (n : ℕ) : v n ≠ 0 := norm_pos_iff.mp ((hv n).symm ▸ Real.exp_pos _)
  let w (n : ℕ) := Complex.log (v n)
  have hw (n : ℕ) : Complex.exp (w n) = v n := Complex.exp_log (hv₀ n)
  have hwr (n : ℕ) : (w n).re = t n := by simp [w, Complex.log_re, hv]
  have him (n : ℕ) : (w n).im ∈ Icc (-Real.pi) Real.pi :=
    by simpa [w, Complex.log_im] using
        And.intro (Complex.neg_pi_lt_arg (v n)).le (Complex.arg_le_pi (v n))
  obtain ⟨θ, _, k, hk, hkθ⟩ := isCompact_Icc.tendsto_subseq him
  let z := Complex.mk x θ
  have hwz : Tendsto (w ∘ k) atTop (𝓝 z) := by
    have hRe : Tendsto (fun n => ((w (k n)).re : ℂ)) atTop (𝓝 (x : ℂ)) := by
      simpa only [Function.comp_apply, hwr] using (htx.comp hk.tendsto_atTop).ofReal
    have hi := hRe.add (hkθ.ofReal.mul_const Complex.I)
    have he : (x : ℂ) + (θ : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [z]
    simpa [Function.comp_def, he] using hi
  have hval : Tendsto (fun n => ‖f (v (k n))‖) atTop (𝓝 ‖F z‖) := by
    simpa [F, Function.comp_def, hw] using hF.continuous.norm.continuousAt.tendsto.comp hwz
  have hmax (y : ℂ) (hy : ‖y‖ ≤ Real.exp x) : ‖f y‖ ≤ ‖F z‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hval fun n =>
      hm (k n) y (hy.trans (Real.exp_le_exp.mpr (ht _).le))
  have hn : F z ≠ 0 := norm_pos_iff.mp <|
    (norm_pos_iff.mpr hf₀).trans_le (hmax 0 (by simp [Real.exp_nonneg]))
  have hA : DifferentiableAt ℂ (logDeriv F) z :=
    (hF.deriv z).div (hF z) hn
  have heq : ∀ᶠ n in atTop, logDeriv F (w (k n)) = ((deriv g (w (k n)).re : ℝ) : ℂ) := by
    filter_upwards [hk.tendsto_atTop.eventually hnz] with n hn'
    apply log_slope_at_max hf
    · simpa [hw, hwr] using hvm (k n)
    · rw [hw]
      exact norm_pos_iff.mp ((norm_pos_iff.mpr hf₀).trans_le (hm _ 0 (by simp [Real.exp_nonneg])))
    · contrapose hn'
      exact deriv_zero_of_not_differentiableAt (by simpa [g, hwr] using hn')
  have hreal : logDeriv F z = ((deriv g x : ℝ) : ℂ) := tendsto_nhds_unique_of_eventuallyEq
    (hA.continuousAt.tendsto.comp hwz)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hd.continuousAt.tendsto.comp (htx.comp hk.tendsto_atTop))) (by
      filter_upwards [heq] with n hn using by simpa only [Function.comp_apply, hwr] using hn)
  refine ⟨z, rfl, ?_, by rw [show logDeriv (f ∘ Complex.exp) z = _ from hreal]; simp, ?_⟩
  · obtain ⟨a, ha, he, htop⟩ := maxModulus_attained hf (Real.exp_pos x)
    rw [← he]
    exact le_antisymm (htop _ (Complex.norm_exp _).le) (hmax a ha.le)
  · exact real_slope_identity hA.hasDerivAt hd.hasDerivAt hwz
      (fun n => by simpa [z, hwr] using (ht (k n)).ne') heq

private theorem product_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    qPochhammerInfRaw z q = (1 - z) * qPochhammerInfRaw (z * q) q := by
  have htail := hasProd_qPochhammerInf (z * q) q hq
  have h : HasProd (fun n : ℕ => 1 - z * q ^ (n + 1)) (qPochhammerInfRaw (z * q) q) := by
    simpa [pow_succ', mul_assoc, qPochhammerInf] using htail
  rw [qPochhammerInfRaw_eq_tprod, tprod_eq_zero_mul' h.multipliable, h.tprod_eq]
  simp

private noncomputable def P (q z : ℂ) := qPochhammerInfRaw (-z) q

private noncomputable def D (q z : ℂ) := z * logDeriv (P q) z

private noncomputable def J (q z : ℂ) : ℂ × ℂ := (D q z, z * deriv (D q) z)

private noncomputable def factorJet (z : ℂ) : ℂ × ℂ := (z / (1 + z), z / (1 + z) ^ 2)

private theorem P_diff {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (P q) :=
  (entire_product hq).comp differentiable_neg

private theorem P_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    P q z = (1 + z) * P q (z * q) := by
  simpa [P, neg_mul] using product_shift hq (-z)

private theorem D_diff {q z : ℂ} (hq : ‖q‖ < 1) (hz : P q z ≠ 0) :
    DifferentiableAt ℂ (D q) z :=
  differentiableAt_id.mul (((P_diff hq).deriv z).div (P_diff hq z) hz)

private theorem D_shift {q z : ℂ} (hq : ‖q‖ < 1) (hz : P q z ≠ 0) :
    D q z = z / (1 + z) + D q (z * q) := by
  have hprod := P_shift hq
  have hn := mul_ne_zero_iff.mp ((hprod z) ▸ hz : (1 + z) * P q (z * q) ≠ 0)
  have hg := (P_diff hq (z * q)).hasDerivAt.comp z ((hasDerivAt_id z).mul_const q)
  have hlin : HasDerivAt (fun y : ℂ => 1 + y) 1 z := (hasDerivAt_id z).const_add 1
  have hd : HasDerivAt (P q)
      (1 * P q (z * q) + (1 + z) * (deriv (P q) (z * q) * (1 * q))) z :=
    (hlin.mul hg).congr_of_eventuallyEq (.of_forall hprod)
  simp only [D, logDeriv_apply, hd.deriv, hprod z]
  field_simp [hn.1, hn.2]

private theorem J_shift {q z : ℂ} (hq : ‖q‖ < 1) (hz : P q z ≠ 0) :
    J q z = factorJet z + J q (z * q) := by
  have hn := mul_ne_zero_iff.mp ((P_shift hq z) ▸ hz : (1 + z) * P q (z * q) ≠ 0)
  have hlin : HasDerivAt (fun y : ℂ => 1 + y) 1 z := (hasDerivAt_id z).const_add 1
  have hstep := ((hasDerivAt_id z).div hlin hn.1).add
    ((D_diff hq hn.2).hasDerivAt.comp z ((hasDerivAt_id z).mul_const q))
  have he : D q =ᶠ[𝓝 z] (fun y : ℂ => y / (1 + y) + D q (y * q)) :=
    ((P_diff hq).continuous.continuousAt.eventually_ne hz).mono fun y hy => D_shift hq hy
  refine Prod.ext (D_shift hq hz) ?_
  change z * deriv (D q) z = z / (1 + z) ^ 2 + (z * q) * deriv (D q) (z * q)
  rw [he.deriv_eq]
  have h := hstep.deriv
  simp only [Function.comp_def, id_eq, one_mul, mul_one] at h
  rw [show deriv (fun y : ℂ => y / (1 + y) + D q (y * q)) z = _ from h]
  ring

private theorem J_sum {q z : ℂ} (hq : ‖q‖ < 1) (hz : P q z ≠ 0) (n : ℕ) :
    J q z = (∑ i ∈ Finset.range n, factorJet (z * q ^ i)) + J q (z * q ^ n) ∧
      P q (z * q ^ n) ≠ 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    obtain ⟨h, hn⟩ := ih
    have hnext := mul_ne_zero_iff.mp ((P_shift hq _) ▸ hn :
      (1 + z * q ^ n) * P q (z * q ^ n * q) ≠ 0)
    rw [J_shift hq hn] at h
    simpa only [Finset.sum_range_succ, pow_succ, ← mul_assoc, add_assoc] using And.intro h hnext.2

private theorem P_ne_zero_of_norm_lt {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) : P q z ≠ 0 := by
  have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖z‖
  simp only [P, qPochhammerInfRaw, neg_mul, sub_neg_eq_add]
  apply tprod_one_add_ne_zero_of_summable _ (by simpa only [norm_mul, norm_pow] using hs)
  intro n he
  have hlt : ‖z * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  have he' : z * q ^ n = -1 := by linear_combination he
  simp [he'] at hlt

private theorem J_continuousAt_zero {q : ℂ} (hq : ‖q‖ < 1) : ContinuousAt (J q) 0 := by
  have hP := (P_diff hq).analyticAt (z := 0)
  have hP₀ : P q 0 ≠ 0 := P_ne_zero_of_norm_lt hq (by simp)
  have hD : AnalyticAt ℂ (D q) 0 :=
    analyticAt_id.mul (hP.deriv.div hP hP₀)
  exact hD.continuousAt.prodMk (continuousAt_id.mul hD.deriv.continuousAt)

private theorem factorJet_bounds {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    ‖factorJet z‖ ≤ 2 * ‖z‖ ∧ ‖factorJet z - (z, z)‖ ≤ 5 * ‖z‖ ^ 2 := by
  have hz₀ := norm_nonneg z
  have ht : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  have hd : 9 / 10 ≤ ‖1 + z‖ := by linarith
  have hd₀ : 0 < ‖1 + z‖ := by linarith
  have hn : 1 + z ≠ 0 := norm_ne_zero_iff.mp hd₀.ne'
  have hd₂ : (9 / 10 : ℝ) ^ 2 ≤ ‖1 + z‖ ^ 2 := by gcongr
  have htwo : ‖2 + z‖ ≤ 21 / 10 := by
    calc ‖2 + z‖ ≤ ‖(2 : ℂ)‖ + ‖z‖ := norm_add_le _ _
         _ ≤ _ := by norm_num; linarith
  have h₁ : z / (1 + z) - z = -z ^ 2 / (1 + z) := by field_simp [hn]; ring
  have h₂ : z / (1 + z) ^ 2 - z = -z ^ 2 * (2 + z) / (1 + z) ^ 2 := by field_simp [hn]; ring
  constructor
  · change max ‖z / (1 + z)‖ ‖z / (1 + z) ^ 2‖ ≤ _
    rw [max_le_iff, norm_div, norm_div, norm_pow]
    constructor
    · apply (div_le_iff₀ hd₀).mpr
      nlinarith [mul_le_mul_of_nonneg_left hd hz₀]
    · apply (div_le_iff₀ (pow_pos hd₀ 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hd₂ hz₀]
  · change max ‖z / (1 + z) - z‖ ‖z / (1 + z) ^ 2 - z‖ ≤ _
    rw [h₁, h₂, max_le_iff, norm_div, norm_div, norm_mul, norm_neg, norm_pow, norm_pow]
    exact ⟨(div_le_iff₀ hd₀).mpr (by nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ‖z‖)]),
      (div_le_iff₀ (pow_pos hd₀ 2)).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hd₂ (sq_nonneg ‖z‖),
          mul_le_mul_of_nonneg_left htwo (sq_nonneg ‖z‖)])⟩

private theorem partialJet_bound {q z : ℂ} (hq : ‖q‖ ≤ 1 / 10) (hz : ‖z‖ ≤ 1 / 10)
    (n : ℕ) : ‖∑ i ∈ Finset.range n, factorJet (z * q ^ i)‖ ≤ 3 * ‖z‖ := by
  have hq₁ : ‖q‖ < 1 := by linarith
  have hz₀ := norm_nonneg z
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖factorJet (z * q ^ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range n, 2 * ‖z‖ * ‖q‖ ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc, ← norm_pow, ← norm_mul]
      apply (factorJet_bounds ?_).1
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq₁.le)).trans hz
    _ ≤ 2 * ‖z‖ * (1 - ‖q‖)⁻¹ := by
      rw [← Finset.mul_sum]
      gcongr
      rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq₁]
      exact (summable_geometric_of_lt_one (norm_nonneg q) hq₁).sum_le_tsum _ (fun _ _ => by
        positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr hq₁)]
      nlinarith [mul_le_mul_of_nonneg_left hq (norm_nonneg z)]

private theorem tailJet_bound {q z : ℂ} (hq : ‖q‖ ≤ 1 / 10) (hz : ‖z‖ ≤ 1 / 10) :
    ‖J q z‖ ≤ 3 * ‖z‖ := by
  have hq₁ : ‖q‖ < 1 := by linarith
  have hz₀ := P_ne_zero_of_norm_lt hq₁ (lt_of_le_of_lt hz (by norm_num))
  have hlim : Tendsto (fun n : ℕ => z * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq₁).const_mul z
  have he : Tendsto (fun n : ℕ => J q z - J q (z * q ^ n)) atTop (𝓝 (J q z)) := by
    simpa [J, D] using tendsto_const_nhds (x := J q z) |>.sub
      ((J_continuousAt_zero hq₁).tendsto.comp hlim)
  apply le_of_tendsto' he.norm
  intro n
  have hn := (J_sum hq₁ hz₀ n).1
  rw [sub_eq_iff_eq_add.mpr hn]
  exact partialJet_bound hq hz n

private def TailBound (q u : ℂ) (a : ℂ × ℂ) : Prop :=
  ‖a‖ ≤ 3 * ‖u‖ ∧ ‖a - (u, u)‖ ≤ 5 * ‖u‖ ^ 2 + 3 * ‖q‖ * ‖u‖

private theorem tailBound_of_step {q u : ℂ} {a b : ℂ × ℂ} (hu : ‖u‖ ≤ 1 / 10)
    (ha : ‖a‖ ≤ 3 * ‖u‖) (he : a = factorJet u + b) (hb : ‖b‖ ≤ 3 * ‖u * q‖) :
    TailBound q u a := by
  refine ⟨ha, ?_⟩
  rw [he, add_sub_right_comm]
  have ht := (norm_add_le (factorJet u - (u, u)) b).trans (add_le_add (factorJet_bounds hu).2 hb)
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using ht

private theorem both_tailBounds {q u : ℂ} (hq : ‖q‖ ≤ 1 / 10) (hu : ‖u‖ ≤ 1 / 10)
    {n : ℕ} (hn : 0 < n) :
    TailBound q u (J q u) ∧ TailBound q u (∑ j ∈ Finset.range n, factorJet (u * q ^ j)) := by
  have hq₁ : ‖q‖ < 1 := by linarith
  have huq : ‖u * q‖ ≤ 1 / 10 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hq₁.le).trans hu
  refine ⟨tailBound_of_step hu (tailJet_bound hq hu) (J_shift hq₁
    (P_ne_zero_of_norm_lt hq₁ (by linarith))) (tailJet_bound hq huq), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply tailBound_of_step hu (partialJet_bound hq hu _) _ (partialJet_bound hq huq m)
  simp [Finset.sum_range_succ', pow_succ', mul_assoc, add_comm]

private def reflectJet : (ℂ × ℂ) →+ (ℂ × ℂ) where
  toFun a := (-a.1, a.2)
  map_zero' := by simp
  map_add' _ _ := by simp [add_comm]

private theorem factorJet_inv {v : ℂ} (hv : v ≠ 0) (h1 : 1 + v ≠ 0) :
    factorJet v = (1, 0) + reflectJet (factorJet v⁻¹) := by
  have he : 1 + v⁻¹ = (1 + v) / v := by field_simp; ring
  apply Prod.ext
  · simp [factorJet, reflectJet, he]
    field_simp
    ring
  · simp [factorJet, reflectJet, he]
    field_simp

private theorem annulusJet {q w : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (hw : w ≠ 0)
    (n : ℕ) (hn : P q (w / q ^ n) ≠ 0) :
    J q (w / q ^ n) = ((n : ℂ), (0 : ℂ)) + J q w +
      reflectJet (∑ j ∈ Finset.range n, factorJet ((q / w) * q ^ j)) ∧ P q w ≠ 0 := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    let v := w / q ^ (n + 1)
    have hv : v ≠ 0 := div_ne_zero hw (pow_ne_zero _ hq₀)
    have hvq : v * q = w / q ^ n := by dsimp [v]; rw [pow_succ]; field_simp
    have hstep := P_shift hq v
    have hgood := mul_ne_zero_iff.mp (hstep ▸ hn : (1 + v) * P q (v * q) ≠ 0)
    obtain ⟨he, hPw⟩ := ih (hvq ▸ hgood.2)
    refine ⟨?_, hPw⟩
    change J q v = _
    rw [J_shift hq hn, hvq, he, factorJet_inv hv hgood.1, Finset.sum_range_succ, map_add]
    have hvinv : v⁻¹ = q / w * q ^ n := by dsimp [v]; rw [inv_div, pow_succ]; ring
    rw [hvinv]
    push_cast
    apply Prod.ext <;> simp [reflectJet] <;> ring


private noncomputable abbrev ε : ℝ := 1 / 10 ^ 30

private noncomputable def ratio : ℂ := ⟨-3 * ε, 4 * ε⟩

private theorem norm_ratio : ‖ratio‖ = 5 * ε := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num [ε])).mp
  rw [Complex.sq_norm]
  norm_num [ratio, Complex.normSq_apply, ε]

private theorem ratio_small : ‖ratio‖ ≤ 1 / 10 := by rw [norm_ratio]; norm_num [ε]

private theorem ratio_ne : ratio ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_ratio]
  norm_num [ε]

private theorem coord_bounds (z : ℂ) :
    |z.re| ≤ ‖z‖ ∧ |z.im| ≤ ‖z‖ := ⟨Complex.abs_re_le_norm _, Complex.abs_im_le_norm _⟩

private theorem pair_bounds {p : ℂ × ℂ} {c : ℝ} (h : ‖p‖ ≤ c) :
    ‖p.1‖ ≤ c ∧ ‖p.2‖ ≤ c := max_le_iff.mp h

private theorem error_coordinates {p : ℂ × ℂ} {z : ℂ} {c : ℝ} (h : ‖p - (z, z)‖ ≤ c) :
    |p.1.im - z.im| ≤ c ∧ |p.2.re - z.re| ≤ c ∧ |p.2.im - z.im| ≤ c := by
  obtain ⟨h₁, h₂⟩ := pair_bounds h
  exact ⟨(coord_bounds _).2.trans h₁, (coord_bounds _).1.trans h₂, (coord_bounds _).2.trans h₂⟩

private theorem small_curvature {u v H : ℂ} {A B : ℂ × ℂ} {b : ℝ}
    (hu : 0 < ‖u‖) (ht : ‖u‖ ≤ 1 / 1000) (hv : ‖v‖ ≤ ‖u‖) (hp : u * v = ratio)
    (hA : TailBound ratio (u * ratio) A) (hB : TailBound ratio v B)
    (hI : (factorJet u).1.im + A.1.im - B.1.im = 0)
    (hH : H = (factorJet u).2 + A.2 + B.2) (hb : 0 < b) (he : b * H.re = H.normSq) :
    b ≤ 1 / 4 - ε := by
  have hq : 5 * ε ≤ 1 / 1000000 := by norm_num [ε]
  have hV := norm_nonneg v
  have hUV : ‖u‖ * ‖v‖ = 5 * ε := by rw [← norm_mul, hp, norm_ratio]
  have hAe := hA.1
  rw [norm_mul, norm_ratio] at hAe
  have hAc : ‖A‖ ≤ ‖u‖ / 1000 := by
    norm_num [ε] at hAe
    linarith
  have hBe := hB.2
  rw [norm_ratio] at hBe
  have hBc : ‖B - (v, v)‖ ≤ 6 * ‖u‖ / 1000 := by
    nlinarith [pow_le_pow_left₀ hV hv 2, mul_le_mul_of_nonneg_left ht hu.le,
      mul_le_mul hq hv hV (by norm_num [ε])]
  have hUc := (factorJet_bounds (z := u) (by linarith : ‖u‖ ≤ 1 / 10)).2
  have hUe : ‖factorJet u - (u, u)‖ ≤ 5 * ‖u‖ / 1000 := by
    nlinarith [mul_le_mul_of_nonneg_left ht hu.le]
  have ⟨hi, hr, hj⟩ := error_coordinates hUe
  have ⟨ki, kr, kj⟩ := error_coordinates hBc
  have ⟨ai, ar, aj⟩ := error_coordinates (p := A) (z := 0)
    (c := ‖u‖ / 1000) (by simpa only [← Prod.zero_eq_mk, sub_zero] using hAc)
  simp only [Complex.zero_im, Complex.zero_re, sub_zero] at ai ar aj
  have hR := congrArg Complex.re hH
  have hJ := congrArg Complex.im hH
  simp only [Complex.add_re, Complex.add_im] at hR hJ
  have h₁ : |u.im - v.im| ≤ ‖u‖ / 50 := by
    simp only [abs_le] at hi hr hj ki kr kj ai ar aj ⊢
    constructor <;> linarith
  have h₂ : |H.re - (u.re + v.re)| ≤ ‖u‖ / 50 := by
    simp only [abs_le] at hi hr hj ki kr kj ai ar aj ⊢
    constructor <;> linarith
  have hn : ‖H‖ ≤ 3 * ‖u‖ := by
    have hF := (pair_bounds hUe).2
    have hG := (pair_bounds hBc).2
    change ‖(factorJet u).2 - u‖ ≤ _ at hF
    change ‖B.2 - v‖ ≤ _ at hG
    rw [hH]
    calc
      _ ≤ ‖(factorJet u).2‖ + ‖A.2‖ + ‖B.2‖ := (norm_add_le _ _).trans
        (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by linarith [(pair_bounds hAc).2, norm_sub_norm_le (factorJet u).2 u,
        norm_sub_norm_le B.2 v]
  have hgeom : (u.re + v.re) ^ 2 + (u.im - v.im) ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - 6 * ε := by
    have h := congrArg Complex.re hp
    rw [Complex.mul_re] at h
    change u.re * v.re - u.im * v.im = -3 * ε at h
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    linear_combination 2 * h
  have hdist : (u.re + v.re) ^ 2 ≥ ‖u‖ ^ 2 / 3 := by
    have hi₂ := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
    linarith only [hgeom, hi₂, hUV, sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖v‖,
      sq_nonneg ‖u‖]
  have hpos : 0 ≤ H.re := by
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg hb h, Complex.normSq_nonneg H]
  have hlow : ‖u‖ / 3 ≤ H.re := by
    by_contra! h
    have hl : -(‖u‖ / 2) ≤ u.re + v.re := by linarith [(abs_le.mp h₂).2]
    have hh : u.re + v.re ≤ ‖u‖ / 2 := by linarith [(abs_le.mp h₂).1]
    linarith only [hdist, sq_le_sq' hl hh, sq_pos_of_pos hu]
  rw [← Complex.sq_norm] at he
  have hmul : b * (‖u‖ / 3) ≤ (3 * ‖u‖) ^ 2 :=
    (mul_le_mul_of_nonneg_left hlow hb.le).trans
      (he.le.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2))
  have hb' : b ≤ 27 * ‖u‖ := by
    apply le_of_mul_le_mul_right _ hu
    linarith
  norm_num [ε]
  linarith only [hb', ht]

set_option maxHeartbeats 600000 in
-- The two coordinate estimates require polynomial normalization with rational coefficients.
private theorem central_curvature {u v H : ℂ} {A B : ℂ × ℂ} {b : ℝ}
    (ht : 1 / 1000 ≤ ‖u‖) (hu : ‖u‖ ≤ 1) (hp : u * v = ratio) (h₁ : 1 + u ≠ 0)
    (hA : TailBound ratio (u * ratio) A) (hB : TailBound ratio v B)
    (hI : (factorJet u).1.im + A.1.im - B.1.im = 0)
    (hH : H = (factorJet u).2 + A.2 + B.2) (hb : 0 < b) (he : b * H.re = H.normSq) :
    b ≤ 1 / 4 - ε := by
  let d := u / (1 + u)
  have hε : 0 < ε := by norm_num [ε]
  have hv₀ := norm_nonneg v
  have huv : ‖u‖ * ‖v‖ = 5 * ε := by rw [← norm_mul, hp, norm_ratio]
  have hv : ‖v‖ ≤ 5000 * ε := by nlinarith [mul_le_mul_of_nonneg_right ht hv₀]
  have huq : ‖u * ratio‖ ≤ 5 * ε := by
    rw [norm_mul, norm_ratio]
    nlinarith [mul_le_mul_of_nonneg_right hu hε.le]
  have hA₁ : ‖A‖ ≤ 15 * ε := hA.1.trans (by linarith)
  have hB₁ : ‖B‖ ≤ 15000 * ε := hB.1.trans (by linarith)
  have hi : |d.im| ≤ 15015 * ε := by
    change d.im + A.1.im - B.1.im = 0 at hI
    have ha := (coord_bounds A.1).2.trans (pair_bounds hA₁).1
    have hb' := (coord_bounds B.1).2.trans (pair_bounds hB₁).1
    simp only [abs_le] at ha hb' ⊢
    constructor <;> linarith
  have hd : d = u * (1 - d) := by dsimp [d]; field_simp; ring
  have hd' : d * (1 + u) = u := div_mul_cancel₀ _ h₁
  have hsmall : ‖d‖ ≤ ‖1 - d‖ := by
    calc ‖d‖ = ‖u * (1 - d)‖ := congrArg norm hd
         _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hu
  have hx : d.re ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, zero_sub] at h
    linarith
  have hdlo : 1 / 2000 ≤ ‖d‖ := by
    have hde := congrArg norm hd'
    rw [norm_mul] at hde
    have hsum : ‖1 + u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left hsum (norm_nonneg d)]
  have hcurv : (factorJet u).2 = d * (1 - d) := by
    change u / (1 + u) ^ 2 = _
    dsimp [d]; field_simp; ring
  have hR := congrArg Complex.re hH
  have hJ := congrArg Complex.im hH
  simp only [hcurv, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_im, Complex.sub_re, Complex.one_im, Complex.one_re, zero_sub] at hR hJ
  have har := (coord_bounds A.2).1.trans (pair_bounds hA₁).2
  have hai := (coord_bounds A.2).2.trans (pair_bounds hA₁).2
  have hbr := (coord_bounds B.2).1.trans (pair_bounds hB₁).2
  have hbi := (coord_bounds B.2).2.trans (pair_bounds hB₁).2
  have hisq : d.im ^ 2 ≤ ε / 100 := by
    have hs := sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
    exact hs.trans (by norm_num [ε])
  have hpos : 0 ≤ H.re := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hb h, Complex.normSq_nonneg H]
  norm_num [ε] at har hbr hisq
  have hxlo : 1 / 2500 ≤ d.re := by
    by_contra! hh
    have hl : -(1 / 2500) ≤ d.re := by
      linarith only [hR, hisq, hpos, sq_nonneg d.re, (abs_le.mp har).2, (abs_le.mp hbr).2]
    have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2000 : ℝ)) hdlo 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hs
    nlinarith [sq_le_sq' hl hh.le]
  have hHr : 1 / 6000 ≤ H.re := by
    linarith only [hR, hxlo, mul_nonneg (le_trans (by norm_num) hxlo) (sub_nonneg.mpr hx),
      (abs_le.mp har).1, (abs_le.mp hbr).1, sq_nonneg d.im]
  have hHi : |H.im| ≤ 40000 * ε := by
    have hone : |1 - 2 * d.re| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hab : |(1 - 2 * d.re) * d.im| ≤ 15015 * ε := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hone).trans hi
    rw [abs_le] at hab ⊢
    constructor <;> linarith [(abs_le.mp hai).1, (abs_le.mp hai).2,
      (abs_le.mp hbi).1, (abs_le.mp hbi).2]
  have hupper : H.re ≤ 1 / 4 - 2 * ε := by
    by_cases hx' : d.re ≤ 49 / 100
    · have hs := sq_nonneg (49 / 100 - d.re)
      norm_num [ε]
      linarith only [hx', hs, hR, hisq, (abs_le.mp har).2, (abs_le.mp hbr).2]
    have hnear : ‖u - 1‖ ≤ 1 / 8 := by
      have hid : u - 1 = (2 * d - 1) * (1 + u) := by linear_combination -2 * hd'
      have h₂ : ‖2 * d - 1‖ ≤ 1 / 16 := by
        have hs := Complex.sq_norm (2 * d - 1)
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
          zero_mul, add_zero, sub_zero] at hs
        have hr := sq_le_sq' (show -(1 / 50) ≤ 2 * d.re - 1 by linarith)
          (show 2 * d.re - 1 ≤ 1 / 50 by linarith)
        nlinarith [norm_nonneg (2 * d - 1)]
      rw [hid, norm_mul]
      have hsum := norm_add_le (1 : ℂ) u
      rw [norm_one] at hsum
      nlinarith [mul_le_mul h₂ (show ‖1 + u‖ ≤ 2 by linarith) (norm_nonneg _) (by norm_num)]
    have hv' : ‖v‖ ≤ 6 * ε := by
      have hdiff := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one, norm_sub_rev] at hdiff
      nlinarith [mul_le_mul_of_nonneg_right (show 7 / 8 ≤ ‖u‖ by linarith) hv₀]
    have hAu : ‖u * ratio - ratio‖ ≤ ε := by
      rw [← sub_one_mul, norm_mul, norm_ratio]
      nlinarith [mul_le_mul_of_nonneg_right hnear hε.le]
    have hBv : ‖v - ratio‖ ≤ ε := by
      rw [← hp, ← one_sub_mul, norm_mul, norm_sub_rev]
      nlinarith [mul_le_mul hnear hv' hv₀ (by norm_num)]
    have hrem {p : ℂ × ℂ} {z : ℂ} (h : TailBound ratio z p) (hz : ‖z‖ ≤ 6 * ε) :
        |p.2.re - z.re| ≤ ε / 10 := by
      apply (error_coordinates h.2).2.1.trans
      rw [norm_ratio]
      calc
        _ ≤ 5 * (6 * ε) ^ 2 + 3 * (5 * ε) * (6 * ε) := by gcongr
        _ ≤ _ := by norm_num [ε]
    have ha := (abs_le.mp (hrem hA (by linarith))).2
    have hb' := (abs_le.mp (hrem hB hv')).2
    have hua := (abs_le.mp ((coord_bounds _).1.trans hAu)).2
    have hvb := (abs_le.mp ((coord_bounds _).1.trans hBv)).2
    change (u * ratio).re - (-3 * ε) ≤ ε at hua
    change v.re - (-3 * ε) ≤ ε at hvb
    norm_num [ε] at ha hb' hua hvb ⊢
    linarith only [hR, hisq, ha, hb', hua, hvb, sq_nonneg (d.re - 1 / 2)]
  have hs := sq_le_sq' (abs_le.mp hHi).1 (abs_le.mp hHi).2
  rw [Complex.normSq_apply] at he
  apply le_of_mul_le_mul_right _ (by linarith : 0 < H.re)
  have herr : H.im ^ 2 ≤ ε / 6000 := hs.trans (by norm_num [ε])
  linarith only [he, herr, mul_le_mul_of_nonneg_right hupper hpos,
    mul_le_mul_of_nonneg_left hHr hε.le]

private theorem curvature_bound {u v H : ℂ} {A B : ℂ × ℂ} {b : ℝ}
    (hv : ‖v‖ ≤ ‖u‖) (hu : ‖u‖ ≤ 1) (hp : u * v = ratio) (h₁ : 1 + u ≠ 0)
    (hA : TailBound ratio (u * ratio) A) (hB : TailBound ratio v B)
    (hI : (factorJet u).1.im + A.1.im - B.1.im = 0)
    (hH : H = (factorJet u).2 + A.2 + B.2) (hb : 0 < b) (he : b * H.re = H.normSq) :
    b ≤ 1 / 4 - ε := by
  rcases le_total ‖u‖ (1 / 1000) with ht | ht
  · have hu₀ : u ≠ 0 := fun h => ratio_ne (by simpa [h] using hp.symm)
    exact small_curvature (norm_pos_iff.mpr hu₀) ht hv hp hA hB hI hH hb he
  · exact central_curvature ht hu hp h₁ hA hB hI hH hb he

private theorem scale_to_annulus {z : ℂ} (hz : 1 < ‖z‖ * ‖ratio‖ ^ 2) :
    ∃ k : ℕ, ‖ratio‖ < ‖z * ratio ^ (k + 2)‖ ∧ ‖z * ratio ^ (k + 2)‖ ≤ 1 := by
  let R := ‖z‖ * ‖ratio‖ ^ 2
  have hq : ‖ratio‖ < 1 := ratio_small.trans_lt (by norm_num)
  have hlim : Tendsto (fun n : ℕ => R * ‖ratio‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ratio) hq).const_mul R
  have hex : ∃ k : ℕ, R * ‖ratio‖ ^ k ≤ 1 := by
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    exact ⟨k, le_of_lt hk⟩
  classical
  let k := Nat.find hex
  have hk : R * ‖ratio‖ ^ k ≤ 1 := Nat.find_spec hex
  have hne : k ≠ 0 := by intro h; simp [h, R] at hk; linarith
  have hprev : 1 < R * ‖ratio‖ ^ (k - 1) := lt_of_not_ge (Nat.find_min hex (by omega : k - 1 < k))
  have hnorm : ‖z * ratio ^ (k + 2)‖ = R * ‖ratio‖ ^ k := by
    rw [norm_mul, norm_pow, pow_add]
    dsimp [R]; ring
  refine ⟨k, ?_, hnorm.trans_le hk⟩
  have he : (k - 1) + 1 = k := by omega
  calc
    ‖ratio‖ < (R * ‖ratio‖ ^ (k - 1)) * ‖ratio‖ := by
      simpa using mul_lt_mul_of_pos_right hprev (norm_pos_iff.mpr ratio_ne)
    _ = _ := by rw [hnorm, mul_assoc, ← pow_succ, he]

private theorem bound_at_extremum {z : ℂ} {b : ℝ} (hn : P ratio z ≠ 0)
    (hz : 1 < ‖z‖ * ‖ratio‖ ^ 2) (hI : (J ratio z).1.im = 0)
    (hb : 0 < b) (hbJ : b * (J ratio z).2.re = (J ratio z).2.normSq) :
    b ≤ 1 / 4 - ε := by
  obtain ⟨k, hwr, hw₁⟩ := scale_to_annulus hz
  let n := k + 2
  let w := z * ratio ^ n
  let v := ratio / w
  have hq : ‖ratio‖ < 1 := ratio_small.trans_lt (by norm_num)
  have hw₀ : w ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hwr)
  have hv₁ : ‖v‖ < 1 := by
    rw [show ‖v‖ = ‖ratio‖ / ‖w‖ from norm_div _ _]
    exact (div_lt_one (norm_pos_iff.mpr hw₀)).mpr hwr
  have hp : w * v = ratio := by dsimp [v]; field_simp
  have hback : w / ratio ^ n = z := mul_div_cancel_right₀ _ (pow_ne_zero _ ratio_ne)
  obtain ⟨hj, hwP⟩ := annulusJet hq ratio_ne hw₀ n (hback ▸ hn)
  rw [hback] at hj
  let S (m : ℕ) (u : ℂ) := ∑ j ∈ Finset.range m, factorJet (u * ratio ^ j)
  change J ratio z = ((n : ℂ), (0 : ℂ)) + J ratio w + reflectJet (S n v) at hj
  have h₁ : (J ratio w).1.im - (S n v).1.im = 0 := by
    simpa [hj, reflectJet, sub_eq_add_neg] using hI
  have h₂ : (J ratio z).2 = (J ratio w).2 + (S n v).2 := by simp [hj, reflectJet]
  have hprod : ‖w‖ * ‖v‖ = 5 * ε := by rw [← norm_mul, hp, norm_ratio]
  have ht {u : ℂ} (h : ‖u‖ ≤ 1) : ‖u * ratio‖ ≤ 1 / 10 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans ratio_small
  have hmin {x y : ℝ} (hxy : x ≤ y) (h : x * y = 5 * ε) : x ≤ 1 / 10 := by
    by_contra! hx
    have hy := hx.trans_le hxy
    have hlt := mul_lt_mul_of_pos_left hy (lt_trans (by norm_num) hx)
    norm_num [ε] at h
    linarith
  rcases le_total ‖v‖ ‖w‖ with hv | hw
  · have hwJ := J_shift hq hwP
    have hi := congrArg (fun p : ℂ × ℂ => p.1.im) hwJ
    apply curvature_bound hv hw₁ hp (mul_ne_zero_iff.mp ((P_shift hq _) ▸ hwP)).1
      (both_tailBounds ratio_small (ht hw₁) (n := 1) (by decide)).1
      (both_tailBounds ratio_small (hmin hv ((mul_comm ‖v‖ ‖w‖).trans hprod)) (n := n)
        (by dsimp [n]; omega)).2
      _ _ hb hbJ
    · change (J ratio w).1.im = (factorJet w).1.im + (J ratio (w * ratio)).1.im at hi
      linarith
    · simpa only [hwJ, Prod.snd_add] using h₂
  · have he : S n v = factorJet v + S (k + 1) (v * ratio) := by
      simp [S, n, Finset.sum_range_succ' (n := k + 1), pow_succ', mul_assoc, add_comm]
    have hi := congrArg (fun p : ℂ × ℂ => p.1.im) he
    change (S n v).1.im = (factorJet v).1.im + (S (k + 1) (v * ratio)).1.im at hi
    have hvn : 1 + v ≠ 0 := by
      intro h
      have hvneg : v = -1 := by linear_combination h
      simp [hvneg] at hv₁
    apply curvature_bound hw hv₁.le ((mul_comm _ _).trans hp) hvn
      (both_tailBounds ratio_small (ht hv₁.le) (n := k + 1) (by omega)).2
      (both_tailBounds ratio_small (hmin hw hprod) (n := 1) (by decide)).1 _ _ hb hbJ
    · linarith
    · rw [h₂, he]
      simp [S, add_comm]

private theorem logDeriv_exp_product (z : ℂ) :
    logDeriv (P ratio ∘ Complex.exp) z = D ratio (Complex.exp z) := by
  have hq : ‖ratio‖ < 1 := ratio_small.trans_lt (by norm_num)
  rw [D, logDeriv_apply, logDeriv_apply, deriv_comp _ (P_diff hq _) Complex.differentiableAt_exp,
    Complex.deriv_exp, Function.comp_apply]
  ring

private theorem eventual_bound :
    ∀ᶠ r in atTop, haymanB (P ratio) r ≤ 1 / 4 - ε := by
  have hq : ‖ratio‖ < 1 := ratio_small.trans_lt (by norm_num)
  have hq₀ := norm_pos_iff.mpr ratio_ne
  have hzero : P ratio 0 = 1 := by simp [P, qPochhammerInfRaw]
  filter_upwards [eventually_gt_atTop (1 / ‖ratio‖ ^ 2)] with r hr
  have hr₀ : 0 < r := lt_trans (by positivity) hr
  by_cases hb : 0 < haymanB (P ratio) r
  · rw [← Real.exp_log hr₀] at hb ⊢
    obtain ⟨s, hs, hm, hi, he⟩ := curvature_at_max (P_diff hq) (by rw [hzero]; exact one_ne_zero)
      (Real.log r) hb
    let z := Complex.exp s
    have hz : ‖z‖ = r := by rw [Complex.norm_exp, hs, Real.exp_log hr₀]
    have hn : P ratio z ≠ 0 := by
      obtain ⟨w, _, hw, htop⟩ := maxModulus_attained (P_diff hq) hr₀
      have hh := htop 0 (by simpa using hr₀.le)
      rw [Real.exp_log hr₀] at hm
      rw [← hw] at hm
      rw [hzero, norm_one, ← hm] at hh
      exact norm_pos_iff.mp (zero_lt_one.trans_le hh)
    have hd : deriv (logDeriv (P ratio ∘ Complex.exp)) s = (J ratio z).2 := by
      rw [funext logDeriv_exp_product]
      change deriv (D ratio ∘ Complex.exp) s = _
      rw [deriv_comp _ (D_diff hq hn) Complex.differentiableAt_exp, Complex.deriv_exp]
      exact mul_comm _ _
    rw [hd] at he
    rw [logDeriv_exp_product] at hi
    exact bound_at_extremum hn (by rw [hz]; exact (div_lt_iff₀ (by positivity)).mp hr) hi hb he
  · exact (le_of_not_gt hb).trans (by norm_num [ε])
/-- **Hayman's lower bound for the limsup of b(r).**
There is an absolute constant $A$ with $0.18 < A \le 1/4$ such that
$\limsup_{r\to\infty} b(r) \ge A$ for every transcendental entire function $f$, where
$b(r) = (r\,d/dr)^2 \log M(r, f)$, $M(r, f)$ is the maximum modulus of $f$ on $|z| \le r$, and the
limsup is taken in the extended reals. At a radius where a derivative in $b(r)$ does not exist, this
statement takes that derivative to be $0$; the convention is this statement's, not the source's, for
which $b(r)$ exists except at isolated points where its one-sided limits may differ. The source
states the bound for non-constant entire functions, with the monomials excluded; this statement
restricts it to transcendental entire functions.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 29. Problem 2.17: "If $f(z)$ is a non-constant
entire function and $b(r) = \left(r\frac{d}{dr}\right)^2 \log M(r, f)$, then
$\limsup_{r\to\infty} b(r) \ge A$ (2.4) where $A$ is an absolute constant, such that
$0.18 < A \le \frac14$, see Hayman [399]." Update 2.17: "In this problem, and also in Problem 2.18,
the monomials $az^n$ should be excluded." Problem 2.18: "Since $\log M(r, f)$ is an analytic
function of $r$, except for isolated points, $b(r)$ exists except at isolated points where the right
and left limits $b(r \mp 0)$ still exist, but may be different."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 2.17, Update 2.17 and Problem 2.18, p. 29.
-/
def haymanBound : Prop :=
  ∃ A : ℝ, 0.18 < A ∧ A ≤ 1 / 4 ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
      haymanLimsup f ≥ (A : EReal)

/--
**Negation of the conjectured lower bound $1/4$ for the limsup of $b(r)$, as a statement.**
This is the statement that some transcendental entire function $f$ has
$\limsup_{r\to\infty} b(r) < 1/4$, with $b(r) = (r\,d/dr)^2 \log M(r, f)$, $M(r, f)$ the maximum
modulus of $f$ on $|z| \le r$, the limsup taken in the extended reals, and a derivative that does
not exist taken to be $0$, as in Hayman's bound above. The source states the problem for "a
non-constant entire function", with "the monomials $az^n$" excluded (Problem 2.17 and Update 2.17);
the class of transcendental entire functions and the convention at radii where a derivative does not
exist are this statement's.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 29. Problem 2.17: "If $f(z)$ is a non-constant
entire function and $b(r) = \left(r\frac{d}{dr}\right)^2 \log M(r, f)$, then
$\limsup_{r\to\infty} b(r) \ge A$ (2.4) where $A$ is an absolute constant, such that
$0.18 < A \le \frac14$, see Hayman [399]. What is the best value of $A$? It seems fair to conjecture
that the correct constant in (2.4) is in fact $\frac14$." Update 2.17: "Kjellberg [476] proved that
this conjecture is false, and that $0.24 < A < 0.248$. In this problem, and also in Problem 2.18,
the monomials $az^n$ should be excluded."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 2.17 and Update 2.17, p. 29.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  have hq : ‖ratio‖ < 1 := ratio_small.trans_lt (by norm_num)
  have ht : Complex.IsTranscendental (P ratio) := by
    rintro ⟨p, hp⟩
    apply transcendental_product ratio_ne hq
    refine ⟨p.comp (-Polynomial.X), fun z => ?_⟩
    simpa [P, Polynomial.eval_comp] using hp (-z)
  have hlim : haymanLimsup (P ratio) ≤ ((1 / 4 - ε : ℝ) : EReal) :=
    limsup_le_of_le (h := eventual_bound.mono fun _ hr => EReal.coe_le_coe_iff.mpr hr)
  have hle := EReal.coe_le_coe_iff.mp ((h _ (P_diff hq) ht).trans hlim)
  norm_num [ε] at hle

end MathlibExt.Analysis.AMR22Problem2017Wanted
