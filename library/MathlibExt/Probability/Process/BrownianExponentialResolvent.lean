/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Brownian additive functionals and exponential resolvents

Local boundedness of the potential is needed only on the compact range of each continuous
path on a compact time interval. For the Laplace transform the dominating function is instead
deterministic: the discount times a uniform bound for the terminal reward.
-/

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Brownian additive functional.**
For any real-valued process $B$, function $V:\mathbb R\to\mathbb R$, shift $x\in\mathbb R$ and
sample $\omega$, the accumulated potential at time $t\ge0$ is
$A_t(\omega)=\int_0^t V(x+B_s(\omega))\,ds$. Its value is zero if the integrand is not integrable
on $(0,t]$.

Source: Majumdar, *Brownian functionals in Physics and Computer Science*,
[§1, p. 2076](https://www.currentscience.ac.in/Volumes/89/12/2076.pdf#page=1),
for the time integral of a potential along a Brownian path. -/
@[expose] public noncomputable def brownianAdditiveFunctional (B : ℝ≥0 → Ω → ℝ) (V : ℝ → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in (0 : ℝ)..t, V (x + B s.toNNReal ω)

/-- **Damped Brownian expectation.**
For any measure $P$ on the sample space, real-valued process $B$, functions
$V,f:\mathbb R\to\mathbb R$ and shift $x\in\mathbb R$, let $A_t=\int_0^t V(x+B_s)\,ds$.
At time $t\ge0$, the damped payoff has integral
$u(x,t)=\int f(x+B_t(\omega))e^{-A_t(\omega)}\,dP(\omega)$.
Each integral is taken to be zero if its integrand is not integrable. When $P$ is a probability
measure, $u(x,t)$ is the expectation of the damped payoff whenever that payoff is integrable.

Source: Lawler, *Stochastic Calculus: An Introduction with Applications*,
[§4.3, (4.5), p. 134](https://www.math.uchicago.edu/~lawler/finbook.pdf#page=140),
with standard Brownian increments and a time-independent potential. -/
@[expose] public noncomputable def brownianDampedExpectation (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (V f : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, f (x + B t ω) * exp (-brownianAdditiveFunctional B V x t ω) ∂P

/-- **Exponential resolvent of a Brownian additive functional.**
For any measure $P$ on the sample space, real-valued process $B$, functions
$V,f:\mathbb R\to\mathbb R$ and $x,\alpha\in\mathbb R$, put $A_t=\int_0^t V(x+B_s)\,ds$ and
$u(x,t)=\int f(x+B_t(\omega))e^{-A_t(\omega)}\,dP(\omega)$.
The resolvent is $w_\alpha(x)=\int_0^\infty e^{-\alpha t}u(x,t)\,dt$.
Each integral is taken to be zero if its integrand is not integrable.

Source: Fitzsimmons and Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive
functionals of a Markov process*,
[§4, (33)–(34), p. 127](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=11),
for the time-Laplace representation. -/
@[expose] public noncomputable def brownianExponentialResolvent (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (V f : ℝ → ℝ) (α x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-α * t) * brownianDampedExpectation P B V f x t.toNNReal

private lemma measurable_functional (hm : Measurable (Function.uncurry B)) {V : ℝ → ℝ}
    (hV : Measurable V) (x : ℝ) :
    Measurable (Function.uncurry (brownianAdditiveFunctional B V x)) := by
  let g (z : (ℝ≥0 × Ω) × ℝ) := V (x + B z.2.toNNReal z.1.2)
  let E := {z : (ℝ≥0 × Ω) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.1}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd
      (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)))
  have hg : Measurable g := hV.comp (measurable_const.add (hm.comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))
  have hi : Measurable (fun p : ℝ≥0 × Ω ↦ ∫ s : ℝ, E.indicator g (p, s)) :=
    (StronglyMeasurable.integral_prod_right (f := fun p s ↦ E.indicator g (p, s))
      (hg.indicator hE).stronglyMeasurable).measurable
  convert hi using 1
  funext p
  rw [Function.uncurry_apply_pair, brownianAdditiveFunctional,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ ↑p.1 from p.1.2),
    ← integral_indicator measurableSet_Ioc]
  rfl

private lemma regular_path {b : ℝ≥0 → ℝ} (hb : Continuous b) {V : ℝ → ℝ} (hV : Measurable V)
    (hp : ∀ y, 0 ≤ V y) (hl : ∀ K : Set ℝ, IsCompact K → BddAbove (V '' K)) (x : ℝ) :
    let A := fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..t, V (x + b s.toNNReal)
    Continuous A ∧ Monotone A := by
  intro A
  let z (s : ℝ) := x + b s.toNNReal
  have hz : Continuous z := continuous_const.add (hb.comp continuous_real_toNNReal)
  have hint (a c : ℝ) : IntervalIntegrable (fun s ↦ V (z s)) volume a c := by
    obtain ⟨C, hC⟩ := hl (z '' uIcc a c) (isCompact_uIcc.image hz)
    rw [intervalIntegrable_iff]
    have hf : IntegrableOn (fun _ : ℝ ↦ C) (uIoc a c) volume :=
      integrableOn_const (ne_top_of_le_ne_top isCompact_uIcc.measure_ne_top
        (measure_mono uIoc_subset_uIcc))
    apply Integrable.mono hf (hV.comp hz.measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hp _)]
    exact (hC (mem_image_of_mem V (mem_image_of_mem z (uIoc_subset_uIcc hs)))).trans (le_abs_self C)
  refine ⟨(intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe, ?_⟩
  intro a c hac
  exact intervalIntegral.integral_mono_interval le_rfl a.2 hac (.of_forall fun s ↦ hp _) (hint 0 c)

private lemma resolvent_of_measurable [IsProbabilityMeasure P]
    (hm : Measurable (Function.uncurry B)) {V f : ℝ → ℝ} (hV : Measurable V) (hp : ∀ y, 0 ≤ V y)
    (hf : Measurable f)
    (hb : BddAbove (range fun y ↦ |f y|)) (x : ℝ) {α : ℝ} (hα : 0 < α) :
    let A := brownianAdditiveFunctional B V x
    let u := brownianDampedExpectation P B V f x
    let w := brownianExponentialResolvent P B V f α x
    let C := ⨆ y, |f y|
    (∀ t, Integrable (fun ω ↦ f (x + B t ω) * exp (-A t ω)) P ∧ |u t| ≤ C) ∧
      IntegrableOn (fun t : ℝ ↦ exp (-α * t) * u t.toNNReal) (Ioi 0) ∧
      (∀ ω, IntegrableOn (fun t : ℝ ↦ exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω))
        (Ioi 0)) ∧
      w = ∫ ω, (∫ t in Ioi (0 : ℝ), exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω)) ∂P ∧
      |w| ≤ C / α := by
  intro A u w C
  have hC (y) : |f y| ≤ C := le_ciSup hb y
  have hA (t : ℝ≥0) (ω) : 0 ≤ A t ω := intervalIntegral.integral_nonneg t.2 fun s _ ↦ hp _
  let R (t : ℝ≥0) (ω : Ω) := f (x + B t ω) * exp (-A t ω)
  have hR : Measurable (Function.uncurry R) := (hf.comp (measurable_const.add hm)).mul
    ((measurable_functional hm hV x).neg.exp)
  have hr (t : ℝ≥0) (ω) : |R t ω| ≤ C := by
    dsimp only [R]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have he : exp (-A t ω) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (hA t ω))
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hC _)
  have hu (t : ℝ≥0) : |u t| ≤ C := by
    simpa [u, brownianDampedExpectation, R, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := P)
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hr t ω))
  let H (t : ℝ) (ω : Ω) := exp (-α * t) * R t.toNNReal ω
  have hH : Measurable (Function.uncurry H) := (measurable_const.mul measurable_fst).exp.mul
    (hR.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hdom := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const C
  have hle (t : ℝ) (ω : Ω) : ‖H t ω‖ ≤ exp (-α * t) * C := by
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hr _ _) (exp_pos _).le
  have hint : Integrable (Function.uncurry H) ((volume.restrict (Ioi 0)).prod P) :=
    (hdom.comp_fst P).mono' hH.aestronglyMeasurable (.of_forall fun p ↦ hle p.1 p.2)
  have hmean (t : ℝ) : (∫ ω, H t ω ∂P) = exp (-α * t) * u t.toNNReal := integral_const_mul _ _
  have huInt : IntegrableOn (fun t : ℝ ↦ exp (-α * t) * u t.toNNReal) (Ioi 0) := by
    have hI : IntegrableOn (fun t : ℝ ↦ ∫ ω, H t ω ∂P) (Ioi 0) volume := hint.integral_prod_left
    simpa only [hmean] using hI
  have hfactor (t : ℝ) (ω : Ω) : H t ω =
      exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω) := by
    simp only [H, R, sub_eq_add_neg, exp_add]
    ring
  have hpath (ω : Ω) : IntegrableOn (fun t : ℝ ↦ H t ω) (Ioi 0) :=
    hdom.mono' ((hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun t ↦ hle t ω)
  have hw : w = ∫ ω, (∫ t in Ioi (0 : ℝ),
      exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω)) ∂P := by
    calc
      w = ∫ t in Ioi (0 : ℝ), ∫ ω, H t ω ∂P := by simp only [hmean]; rfl
      _ = ∫ ω, (∫ t in Ioi (0 : ℝ), H t ω) ∂P := integral_integral_swap hint
      _ = _ := by simp only [hfactor]
  have hfixed (t : ℝ≥0) : Integrable (R t) P :=
    (integrable_const C).mono' hR.of_uncurry_left.aestronglyMeasurable
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hr t ω))
  refine ⟨fun t ↦ ⟨hfixed t, hu t⟩,
    huInt, fun ω ↦ by simpa only [hfactor] using hpath ω, hw, ?_⟩
  calc |w| ≤ ∫ t in Ioi (0 : ℝ), exp (-α * t) * C := by
        apply (Real.norm_eq_abs _).symm.trans_le
        apply norm_integral_le_of_norm_le hdom
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hu _) (exp_pos _).le
       _ = C / α := by
         rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hα)]
         simp
         ring

-- A modification at individual times suffices here only after upgrading it to agreement of
-- entire paths on one full-measure set. Continuity and a countable dense time set do that.
private lemma measurable_version (hB : IsBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry W) ∧
      ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Z (t : ℝ≥0) := (hB.aemeasurable t).mk (B t)
  have he (t) : B t =ᵐ[P] Z t := (hB.aemeasurable t).ae_eq_mk
  obtain ⟨W, hm, hc, hWZ, _⟩ :=
    (hB.toIsPreBrownianReal.congr he).exists_isBrownianReal_modification
      (fun t ↦ (hB.aemeasurable t).measurable_mk)
  refine ⟨W, measurable_uncurry_of_continuous_of_measurable hc hm, ?_⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hseq : ∀ᵐ ω ∂P, ∀ n : ℕ, W (d n) ω = B (d n) ω :=
    ae_all_iff.2 fun n ↦ (hWZ (d n)).trans (he (d n)).symm
  filter_upwards [hseq, hB.cont] with ω hw hb t
  exact hd.induction_on t (isClosed_eq (hc ω) hb) hw

/-- **Time-Laplace representation of the Brownian resolvent.**
Let $B$ be standard real Brownian motion, $x\in\mathbb R$, and $V$ a locally bounded nonnegative
Borel potential. The process $A_t=\int_0^t V(x+B_s)\,ds$ has almost surely continuous,
nondecreasing paths. For bounded Borel $f:\mathbb R\to\mathbb R$ and every $t\ge0$, the payoff
$f(x+B_t)e^{-A_t}$ is integrable and its expectation $u(x,t)=\mathbb E[f(x+B_t)e^{-A_t}]$
satisfies $|u(x,t)|\le\|f\|_\infty$, where $\|f\|_\infty=\sup_y|f(y)|$.
For $\alpha>0$, the time-Laplace integral converges absolutely and satisfies

$$
w_\alpha(x)=\int_0^\infty e^{-\alpha t}u(x,t)\,dt
=\mathbb E\!\left[\int_0^\infty e^{-\alpha t-A_t}f(x+B_t)\,dt\right].
$$

The integral inside the expectation converges absolutely on almost every path, and
$|w_\alpha(x)|\le\|f\|_\infty/\alpha$.

Source: Fitzsimmons and Pitman, *Kac’s moment formula and the Feynman–Kac formula for additive
functionals of a Markov process*,
[§4, (33)–(34), p. 127](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=11).
The path regularity, exchange of integrations and bounds for signed bounded $f$ are proved here. -/
public theorem IsBrownianReal.exponentialResolvent_eq_integral (hB : IsBrownianReal B P)
    {V f : ℝ → ℝ} (hV : Measurable V) (hp : ∀ y, 0 ≤ V y)
    (hl : ∀ K : Set ℝ, IsCompact K → BddAbove (V '' K)) (hf : Measurable f)
    (hb : BddAbove (range fun y ↦ |f y|)) (x : ℝ) {α : ℝ} (hα : 0 < α) :
    let A := brownianAdditiveFunctional B V x
    let u := brownianDampedExpectation P B V f x
    let w := brownianExponentialResolvent P B V f α x
    let C := ⨆ y, |f y|
    (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω)) ∧
      (∀ t, Integrable (fun ω ↦ f (x + B t ω) * exp (-A t ω)) P ∧ |u t| ≤ C) ∧
      IntegrableOn (fun t : ℝ ↦ exp (-α * t) * u t.toNNReal) (Ioi 0) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ ↦ exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω))
        (Ioi 0)) ∧
      w = ∫ ω, (∫ t in Ioi (0 : ℝ), exp (-α * t - A t.toNNReal ω) * f (x + B t.toNNReal ω)) ∂P ∧
      |w| ≤ C / α := by
  intro A u w C
  obtain ⟨W, hm, he⟩ := measurable_version hB
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hfixed, htime, hpath, hswap, hbound⟩ :=
    resolvent_of_measurable (P := P) hm hV hp hf hb x hα
  have hA : ∀ᵐ ω ∂P, ∀ t, brownianAdditiveFunctional W V x t ω = A t ω := by
    filter_upwards [he] with ω hω t
    simp only [brownianAdditiveFunctional, A, hω]
  have hpay (t : ℝ≥0) : (fun ω ↦ f (x + W t ω) * exp (-brownianAdditiveFunctional W V x t ω)) =ᵐ[P]
      (fun ω ↦ f (x + B t ω) * exp (-A t ω)) := by
    filter_upwards [he, hA] with ω hω ha
    rw [hω, ha]
  have hu (t) : brownianDampedExpectation P W V f x t = u t := integral_congr_ae (hpay t)
  have hw : brownianExponentialResolvent P W V f α x = w := by
    simp only [w, brownianExponentialResolvent, hu, u]
  refine ⟨hB.cont.mono (fun ω hc ↦ regular_path hc hV hp hl x), fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨((hfixed t).1).congr (hpay t), hu t ▸ (hfixed t).2⟩
  · simpa only [hu] using htime
  · filter_upwards [he, hA] with ω hω ha
    simpa only [hω, ha] using hpath ω
  · rw [← hw, hswap]
    apply integral_congr_ae
    filter_upwards [he, hA] with ω hω ha
    simp only [hω, ha]
  · exact hw ▸ hbound

end ProbabilityTheory
