/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Topology.Geometric.JordanCurve

/-!
# No limit cycles under same-sign self-regulation

`WantedExt.Biology.SameSignSelfRegulationWanted.no_limit_cycle_of_same_sign_self_regulation`
excludes isolated nonconstant periodic orbits for two species in the positive quadrant when the
diagonal derivatives of their continuously differentiable per-capita growth rates have weakly
the same sign throughout the quadrant and are not both identically zero.

Logarithmic coordinates turn the sign condition into a divergence bound. The flow preserves
the bounded Jordan interior of a periodic orbit, so the Jacobian change of variables forces
the divergence to vanish there. On the interior side of a transverse section, the local return
map preserves the integral of the transverse flux and therefore fixes nearby points.

Chloe Mian, Sylvain Billiard, Violaine Llaurens, Charline Smadi, "Dynamics of
Two Species with Density-Dependent Interactions and Application to Mutualism", Bulletin of
Mathematical Biology 88(9) (2026), 152, Proposition 4.8 (Section 4), preprint arXiv:2509.06062.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Biology.SameSignSelfRegulationWanted

/-- The vector field `(x f(x, y), y g(x, y))` of system (1) at `p = (x, y)`. -/
def field (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * f p, p.2 * g p)

/-- A solution of system (1) on all of `ℝ`: `z'(t) = field (z t)` for every `t`. -/
def IsSolution (f g : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt z (field f g (z t)) t

/-- A closed orbit of system (1) in the open quadrant: a nonconstant periodic solution
staying in the open quadrant, with some period `T > 0`. -/
def IsClosedOrbitIn (f g : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ) : Prop :=
  IsSolution f g c ∧ (∀ t : ℝ, c t ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    ∃ T : ℝ, 0 < T ∧ (∀ t : ℝ, c (t + T) = c t) ∧ ∃ t : ℝ, c t ≠ c 0

/-- A limit cycle of system (1) in the open quadrant: an isolated closed orbit, i.e. a
closed orbit for which there is some `ε > 0` such that every closed orbit whose range
lies within distance `ε` of its range has the same range. -/
def IsLimitCycleIn (f g : ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ) : Prop :=
  IsClosedOrbitIn f g c ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ → ℝ × ℝ, IsClosedOrbitIn f g d →
      (∀ q ∈ Set.range d, ∃ p ∈ Set.range c, dist q p < ε) → Set.range d = Set.range c

open Set Filter MeasureTheory
open scoped Topology

private abbrev Plane := ℝ × ℝ

private def quadrant : Set Plane := Ioi 0 ×ˢ Ioi 0

private theorem isOpen_quadrant : IsOpen quadrant := isOpen_Ioi.prod isOpen_Ioi

private noncomputable def expPoint (q : Plane) : Plane := (Real.exp q.1, Real.exp q.2)

private noncomputable def logPoint (p : Plane) : Plane := (Real.log p.1, Real.log p.2)

private theorem expPoint_mem (q : Plane) : expPoint q ∈ quadrant :=
  ⟨Real.exp_pos _, Real.exp_pos _⟩

private theorem expPoint_logPoint {p : Plane} (hp : p ∈ quadrant) :
    expPoint (logPoint p) = p :=
  Prod.ext (Real.exp_log hp.1) (Real.exp_log hp.2)

private theorem contDiff_expPoint : ContDiff ℝ 1 expPoint :=
  (Real.contDiff_exp.comp contDiff_fst).prodMk (Real.contDiff_exp.comp contDiff_snd)

private theorem log_solution {f g : Plane → ℝ} {c : ℝ → Plane} (hc : IsSolution f g c)
    (hpos : ∀ t, c t ∈ quadrant) (t : ℝ) :
    HasDerivAt (logPoint ∘ c) (f (expPoint (logPoint (c t))), g (expPoint (logPoint (c t)))) t := by
  rw [expPoint_logPoint (hpos t)]
  have hx : HasDerivAt (fun s => (c s).1) ((c t).1 * f (c t)) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hy : HasDerivAt (fun s => (c s).2) ((c t).2 * g (c t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hc t)
  simpa [logPoint, Function.comp_def, mul_div_cancel_left₀ _ (hpos t).1.ne',
    mul_div_cancel_left₀ _ (hpos t).2.ne'] using
    (hx.log (hpos t).1.ne').prodMk (hy.log (hpos t).2.ne')

private theorem exp_solution {f g : Plane → ℝ} {z : ℝ → Plane}
    (hz : ∀ t, HasDerivAt z (f (expPoint (z t)), g (expPoint (z t))) t) :
    IsSolution f g (expPoint ∘ z) := by
  intro t
  have hx : HasDerivAt (fun s => (z s).1) (f (expPoint (z t))) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
  have hy : HasDerivAt (fun s => (z s).2) (g (expPoint (z t))) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
  simpa [expPoint, field, Function.comp_def, mul_comm] using hx.exp.prodMk hy.exp

private theorem section_deriv {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f quadrant)
    (q : Plane) :
    deriv (fun t : ℝ => f (expPoint (t, q.2))) q.1 =
      Real.exp q.1 * deriv (fun t : ℝ => f (t, (expPoint q).2)) (expPoint q).1 := by
  have hD := ((hf (expPoint q) (expPoint_mem q)).contDiffAt
    (isOpen_quadrant.mem_nhds (expPoint_mem q))).differentiableAt one_ne_zero
  have hs : HasDerivAt (fun x : ℝ => (x, (expPoint q).2)) (1, 0) (expPoint q).1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have h : HasDerivAt (fun x : ℝ => f (x, (expPoint q).2))
      (fderiv ℝ f (expPoint q) (1, 0)) (expPoint q).1 := by
    have hh := hD.hasFDerivAt.comp_hasDerivAt (expPoint q).1 hs
    exact hh
  rw [h.deriv]
  simpa only [expPoint, Function.comp_def, smul_eq_mul] using (h.scomp q.1
    (Real.hasDerivAt_exp q.1)).deriv

private theorem section_deriv_snd {g : Plane → ℝ} (hg : ContDiffOn ℝ 1 g quadrant)
    (q : Plane) :
    deriv (fun t : ℝ => g (expPoint (q.1, t))) q.2 =
      Real.exp q.2 * deriv (fun t : ℝ => g ((expPoint q).1, t)) (expPoint q).2 := by
  have hD := ((hg (expPoint q) (expPoint_mem q)).contDiffAt
    (isOpen_quadrant.mem_nhds (expPoint_mem q))).differentiableAt one_ne_zero
  have hs : HasDerivAt (fun y : ℝ => ((expPoint q).1, y)) (0, 1) (expPoint q).2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h : HasDerivAt (fun y : ℝ => g ((expPoint q).1, y))
      (fderiv ℝ g (expPoint q) (0, 1)) (expPoint q).2 := by
    have hh := hD.hasFDerivAt.comp_hasDerivAt (expPoint q).2 hs
    exact hh
  rw [h.deriv]
  simpa only [expPoint, Function.comp_def, smul_eq_mul] using (h.scomp q.2
    (Real.hasDerivAt_exp q.2)).deriv

private def e₁ : Plane := (1, 0)

private def e₂ : Plane := (0, 1)

private def area (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

private noncomputable def divergence (F : Plane → Plane) (p : Plane) : ℝ :=
  (fderiv ℝ F p e₁).1 + (fderiv ℝ F p e₂).2

private theorem divergence_eq {F : Plane → Plane} {p : Plane}
    (h : DifferentiableAt ℝ F p) :
    divergence F p =
      deriv (fun x : ℝ => (F (x, p.2)).1) p.1 + deriv (fun y : ℝ => (F (p.1, y)).2) p.2 := by
  have h₁ := h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h₂ := h.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hd₁ : HasDerivAt (fun x : ℝ => (F (x, p.2)).1) (fderiv ℝ F p e₁).1 p.1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 h₁
  have hd₂ : HasDerivAt (fun y : ℝ => (F (p.1, y)).2) (fderiv ℝ F p e₂).2 p.2 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2 h₂
  rw [hd₁.deriv, hd₂.deriv]
  rfl

private theorem area_derivative (A : Plane →L[ℝ] Plane) (u v : Plane) :
    area (A u) v + area u (A v) = ((A e₁).1 + (A e₂).2) * area u v := by
  have coordinates (w : Plane) : w = w.1 • e₁ + w.2 • e₂ := by
    ext <;> simp [e₁, e₂]
  conv_lhs =>
    arg 1
    arg 1
    rw [coordinates u]
  conv_lhs =>
    arg 2
    arg 2
    rw [coordinates v]
  simp [area, map_add, map_smul, smul_eq_mul]
  ring

private structure Flow (F : Plane → Plane) where
  atTime : ℝ → Plane → Plane
  zero : ∀ x, atTime 0 x = x
  ode : ∀ x t, HasDerivAt (fun s => atTime s x) (F (atTime t x)) t
  add : ∀ s t x, atTime (s + t) x = atTime s (atTime t x)

private theorem Flow.injective {F : Plane → Plane} (φ : Flow F) (t : ℝ) :
    Function.Injective (φ.atTime t) := by
  intro x y h
  have h' := congrArg (φ.atTime (-t)) h
  simpa only [← φ.add, neg_add_cancel, φ.zero] using h'

private theorem Flow.contDiff {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun p : ℝ × Plane => φ.atTime p.1 p.2) := by
  apply contDiffOn_univ.mp
  have h := ODE.contDiffOn_one_solutions (θ := fun p => φ.atTime p.1 p.2)
    (t₀ := 0) isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hF.contDiffOn
    (mapsTo_univ _ _) (fun x _ => φ.zero x) (fun x _ t _ => (φ.ode x t).hasDerivWithinAt)
    (mem_univ _)
  simpa using h

private theorem Flow.variational {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F)
    (t : ℝ) (p v : Plane) :
    HasDerivAt (fun s => fderiv ℝ (φ.atTime s) p v)
      (fderiv ℝ F (φ.atTime t p) (fderiv ℝ (φ.atTime t) p v)) t :=
  ODE.hasDerivAt_fderiv_solutions_apply (θ := fun q => φ.atTime q.1 q.2) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hF.contDiffOn (mapsTo_univ _ _)
    (fun x _ => φ.zero x) (fun x _ s _ => (φ.ode x s).hasDerivWithinAt)
    (mem_univ _) (mem_univ t) (mem_univ p) v

private theorem Flow.push_velocity {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F)
    (t : ℝ) (p : Plane) :
    fderiv ℝ (φ.atTime t) p (F p) = F (φ.atTime t p) := by
  have hcd : ContDiff ℝ 1 (φ.atTime t) :=
    (φ.contDiff hF).comp (contDiff_const.prodMk contDiff_id)
  have h := hcd.differentiable one_ne_zero p
  have h₀ := φ.ode p 0
  rw [φ.zero] at h₀
  have h' : HasFDerivAt (φ.atTime t) (fderiv ℝ (φ.atTime t) p) (φ.atTime 0 p) := by
    rw [φ.zero]
    exact h.hasFDerivAt
  have hd : HasDerivAt (fun s => φ.atTime t (φ.atTime s p))
      (fderiv ℝ (φ.atTime t) p (F p)) 0 := h'.comp_hasDerivAt 0 h₀
  have ht := (φ.ode p (t + 0)).comp_const_add t 0
  have he : (fun s => φ.atTime t (φ.atTime s p)) = (fun s => φ.atTime (t + s) p) :=
    funext fun s => (φ.add t s p).symm
  rw [he] at hd
  exact hd.unique (by simpa using ht)

-- The linearized flow scales oriented area by the exponential of the divergence integral.
private theorem Flow.area_transport {F : Plane → Plane} (φ : Flow F)
    (hF : ContDiff ℝ 1 F) (p u v : Plane) (t : ℝ) :
    area (fderiv ℝ (φ.atTime t) p u) (fderiv ℝ (φ.atTime t) p v) =
      Real.exp (∫ s in 0..t, divergence F (φ.atTime s p)) * area u v := by
  let a := fun s => fderiv ℝ (φ.atTime s) p
  let d := fun s => divergence F (φ.atTime s p)
  let w := fun s => area (a s u) (a s v)
  have hw (s : ℝ) : HasDerivAt w (d s * w s) s := by
    have hu : HasDerivAt (fun r => a r u) (fderiv ℝ F (φ.atTime s p) (a s u)) s :=
      φ.variational hF s p u
    have hv : HasDerivAt (fun r => a r v) (fderiv ℝ F (φ.atTime s p) (a s v)) s :=
      φ.variational hF s p v
    have hu₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hu
    have hu₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hu
    have hv₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    have hv₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    change HasDerivAt w
      (((fderiv ℝ F (φ.atTime s p) e₁).1 + (fderiv ℝ F (φ.atTime s p) e₂).2) *
        area (a s u) (a s v)) s
    rw [← area_derivative]
    convert (hu₁.mul hv₂).sub (hu₂.mul hv₁) using 1
    · rfl
    · unfold area
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply]
      ring
  have hd : Continuous d := by
    have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    have hC : Continuous (fun s => φ.atTime s p) :=
      continuous_iff_continuousAt.mpr fun s => (φ.ode p s).continuousAt
    exact (((hD.comp hC).clm_apply continuous_const).fst).add
      (((hD.comp hC).clm_apply continuous_const).snd)
  let I := fun r => ∫ s in 0..r, d s
  have hI (s : ℝ) : HasDerivAt I (d s) s :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have hconst : w t * Real.exp (-I t) = w 0 * Real.exp (-I 0) := by
    apply is_const_of_deriv_eq_zero (f := fun s => w s * Real.exp (-I s))
    · intro s
      exact ((hw s).mul ((hI s).neg.exp)).differentiableAt
    · intro s
      have hh : HasDerivAt (fun r => w r * Real.exp (-I r))
          (d s * w s * Real.exp (-I s) + w s * (Real.exp (-I s) * (-d s))) s :=
        (hw s).mul ((hI s).neg.exp)
      rw [hh.deriv]
      ring
  have haz : φ.atTime 0 = id := funext φ.zero
  rw [show w 0 = area u v by simp [w, a, haz, fderiv_id],
    show I 0 = 0 by simp [I], neg_zero, Real.exp_zero, mul_one] at hconst
  calc
    w t = Real.exp (I t) * (w t * Real.exp (-I t)) := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (I t) * area u v := by rw [hconst]

private theorem exists_flow_eqOn {F : Plane → Plane} (hF : ContDiff ℝ 1 F)
    {K : Set Plane} (hK : Bornology.IsBounded K) :
    ∃ G : Plane → Plane, ContDiff ℝ 1 G ∧
      (∀ x ∈ K, G =ᶠ[𝓝 x] F) ∧ ∃ φ : Flow G,
      ∀ c : ℝ → Plane, (∀ t, HasDerivAt c (G (c t)) t) →
        c = fun t => φ.atTime t (c 0) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  let B : ContDiffBump (0 : Plane) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let G := fun p => B p • F p
  have hGc : ContDiff ℝ 1 G := B.contDiff.smul hF
  obtain ⟨L, hL⟩ := hGc.lipschitzWith_of_hasCompactSupport B.hasCompactSupport.smul_right
    one_ne_zero
  have he (x : Plane) :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => G) 0 x L
      (hGc.continuous.comp continuous_snd) (fun _ => hL)
  let φ : ℝ → Plane → Plane := fun t x => (he x).exists.choose t
  have hzero (x : Plane) : φ 0 x = x := (he x).exists.choose_spec.1
  have hode (x : Plane) (t : ℝ) : HasDerivAt (fun s => φ s x) (G (φ t x)) t :=
    (he x).exists.choose_spec.2 t
  have hunique (c : ℝ → Plane) (hc : ∀ t, HasDerivAt c (G (c t)) t) :
      c = fun t => φ t (c 0) := (he (c 0)).unique ⟨rfl, hc⟩ ⟨hzero _, hode _⟩
  refine ⟨G, hGc, ?_, ⟨φ, hzero, hode, ?_⟩, hunique⟩
  · intro x hx
    have hn : x ∈ Metric.ball (0 : Plane) B.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hR x hx).trans_lt (by dsimp [B]; linarith [le_abs_self R])
    filter_upwards [Metric.isOpen_ball.mem_nhds hn] with y hy
    exact (congrArg (fun a : ℝ => a • F y)
      (B.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))).trans (one_smul ℝ (F y))
  · intro s t x
    have h := hunique (fun r => φ (t + r) x) fun r => (hode x (t + r)).comp_const_add t r
    simpa only [add_zero, add_comm t s] using congrFun h s

private theorem Flow.periodic_of_return {F : Plane → Plane} (φ : Flow F) {p : Plane} {T : ℝ}
    (h : φ.atTime T p = p) : Function.Periodic (fun t => φ.atTime t p) T :=
  fun t => (φ.add t T p).trans (congrArg (φ.atTime t) h)

private theorem Flow.simple_period {F : Plane → Plane} (φ : Flow F) {p : Plane}
    (hp : F p ≠ 0) {P : ℝ} (hP : 0 < P) (hr : φ.atTime P p = p) :
    ∃ T > 0, φ.atTime T p = p ∧ InjOn (fun t => φ.atTime t p) (Ico 0 T) := by
  let c := fun t => φ.atTime t p
  have hcont : Continuous c := continuous_iff_continuousAt.mpr fun t => (φ.ode p t).continuousAt
  have hder : HasDerivAt c (F p) 0 := by simpa only [φ.zero] using φ.ode p 0
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ≠ p := by
    filter_upwards [hder.tendsto_slope.eventually_ne hp] with t ht
    intro he
    apply ht
    simp [slope, he, c, φ.zero]
  obtain ⟨U, hUo, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hrp, hrU⟩ := Metric.mem_nhds_iff.mp hUo
  let S : Set ℝ := {t | c t = p} ∩ Ici r
  have hlarge (t : ℝ) (ht : 0 < t) (he : c t = p) : r ≤ t := by
    by_contra! h
    apply hU ⟨hrU (by simpa [Real.dist_eq, abs_of_pos ht] using h), by simpa using ht.ne'⟩ he
  have hS : IsClosed S := (isClosed_singleton.preimage hcont).inter isClosed_Ici
  have hSn : S.Nonempty := ⟨P, hr, hlarge P hP hr⟩
  have hsb : BddBelow S := ⟨r, fun _ h => h.2⟩
  let T := sInf S
  have hT := hS.csInf_mem hSn hsb
  refine ⟨T, hrp.trans_le hT.2, hT.1, ?_⟩
  have noReturn (t : ℝ) (ht : 0 < t) (ht' : t < T) : c t ≠ p := by
    intro h
    exact (not_le_of_gt ht') (csInf_le hsb ⟨h, hlarge t ht h⟩)
  intro s hs t ht he
  have hdiff (a b : ℝ) (hab : c a = c b) : c (b - a) = p := by
    have h := congrArg (φ.atTime (-a)) hab
    simpa only [c, ← φ.add, neg_add_cancel, φ.zero, sub_eq_add_neg, add_comm,
      add_neg_cancel] using h.symm
  rcases lt_trichotomy s t with h | h | h
  · exact (noReturn (t - s) (sub_pos.mpr h) (by linarith [hs.1, ht.2]) (hdiff s t he)).elim
  · exact h
  · exact (noReturn (s - t) (sub_pos.mpr h) (by linarith [ht.1, hs.2]) (hdiff t s he.symm)).elim

private theorem jordan_interior {c : ℝ → Plane} (hc : Continuous c)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic c T) (hi : InjOn c (Ico 0 T)) :
    ∃ D : Set Plane, IsOpen D ∧ Bornology.IsBounded D ∧ frontier D = range c := by
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  let g : AddCircle T → Plane := hp.lift
  have hg : Continuous g := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    simpa only [g, Function.comp_def, hp.lift_coe] using hc
  have hgi : Function.Injective g := by
    intro x y h
    let e := AddCircle.equivIco T 0
    have hco (a : AddCircle T) : (((e a).val : ℝ) : AddCircle T) = a := by
      simp [e]
    have hxy : c (e x).val = c (e y).val := by
      rw [← hp.lift_coe, ← hp.lift_coe, hco, hco]
      exact h
    have heq := hi (by simpa using (e x).property) (by simpa using (e y).property) hxy
    exact e.injective (Subtype.ext heq)
  let e : Metric.sphere (0 : ℂ) 1 ≃ₜ AddCircle T := (AddCircle.homeomorphCircle hT.ne').symm
  let C := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨U, V, hU, -, -, -, hu, -, -, -, hf, -⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation
      (C ∘ g ∘ e) (C.continuous.comp (hg.comp e.continuous))
      (C.injective.comp (hgi.comp e.injective))
  have hrg : range g = range c := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      have hsurj : Function.Surjective ((↑) : ℝ → AddCircle T) := QuotientAddGroup.mk_surjective
      obtain ⟨t, rfl⟩ := hsurj q
      exact ⟨t, (Function.Periodic.lift_coe hp t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t : AddCircle T), Function.Periodic.lift_coe hp t⟩
  refine ⟨C ⁻¹' U, hU.preimage C.continuous, ?_, ?_⟩
  · apply (Complex.equivRealProdCLM.toContinuousLinearMap.lipschitzWith.isBounded_image hu).subset
    intro x hx
    exact ⟨C x, hx, C.symm_apply_apply x⟩
  · rw [← C.preimage_frontier, hf, Set.range_comp, e.surjective.range_comp, hrg,
      C.injective.preimage_image]

private theorem Flow.invariant {F : Plane → Plane} (φ : Flow F) {p : Plane}
    {D : Set Plane} (hD : IsOpen D) (hf : frontier D = range (fun t => φ.atTime t p)) :
    ∀ t, MapsTo (φ.atTime t) D D := by
  intro t x hx
  let c := fun s => φ.atTime s x
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun s => (φ.ode x s).continuousAt
  have hn (s : ℝ) : c s ∉ frontier D := by
    rw [hf]
    rintro ⟨u, hu⟩
    have he := congrArg (φ.atTime (-s)) hu
    have hx' : x = φ.atTime (-s + u) p := by
      simpa only [c, ← φ.add, neg_add_cancel, φ.zero] using he.symm
    exact (hD.frontier_eq ▸ (show x ∈ frontier D by rw [hf]; exact ⟨_, hx'.symm⟩)).2 hx
  have he : c ⁻¹' D = c ⁻¹' closure D := by
    ext s
    exact ⟨fun hs => subset_closure hs,
      fun hs => not_not.mp fun h => hn s (hD.frontier_eq ▸ ⟨hs, h⟩)⟩
  have hcl : IsClopen (c ⁻¹' D) :=
    ⟨he ▸ isClosed_closure.preimage hc, hD.preimage hc⟩
  have heq := hcl.eq_univ ⟨0, by simpa [c, φ.zero] using hx⟩
  change t ∈ c ⁻¹' D
  rw [heq]
  trivial

private theorem det_eq_area (A : Plane →L[ℝ] Plane) :
    A.det = area (A e₁) (A e₂) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, area, e₁, e₂, mul_comm]

-- A bijective time map cannot strictly contract area on a finite-volume invariant open set.
private theorem divergence_zero_inside {F : Plane → Plane} (hF : ContDiff ℝ 1 F)
    (φ : Flow F) {D : Set Plane} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hinv : ∀ t, MapsTo (φ.atTime t) D D)
    (hsign : (∀ p ∈ D, divergence F p ≤ 0) ∨ (∀ p ∈ D, 0 ≤ divergence F p)) :
    ∀ p ∈ D, divergence F p = 0 := by
  let μ : Measure Plane := Measure.addHaar
  have hφ (t : ℝ) : ContDiff ℝ 1 (φ.atTime t) :=
    (φ.contDiff hF).comp (contDiff_const.prodMk contDiff_id)
  have hdet t p : (fderiv ℝ (φ.atTime t) p).det =
      Real.exp (∫ s in 0..t, divergence F (φ.atTime s p)) := by
    rw [det_eq_area, φ.area_transport hF]
    simp [area, e₁, e₂]
  have hdiv : Continuous (divergence F) :=
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).fst).add
      (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).snd)
  have hJpos (t : ℝ) (p : Plane) : 0 < (fderiv ℝ (φ.atTime t) p).det := by
    rw [hdet]
    exact Real.exp_pos _
  have hJac (t : ℝ) (hJ : ∀ p ∈ D, (fderiv ℝ (φ.atTime t) p).det ≤ 1)
      (p : Plane) (hp : p ∈ D) : (fderiv ℝ (φ.atTime t) p).det = 1 := by
    have himg : φ.atTime t '' D = D := by
      refine (hinv t).image_subset.antisymm fun x hx => ⟨φ.atTime (-t) x, hinv (-t) hx, ?_⟩
      rw [← φ.add, add_neg_cancel, φ.zero]
    let J := fun x => (fderiv ℝ (φ.atTime t) x).det
    have hDc := (hφ t).continuous_fderiv one_ne_zero
    have hJc : Continuous J := by
      simp only [J, det_eq_area, area]
      exact (((hDc.clm_apply continuous_const).fst).mul
        ((hDc.clm_apply continuous_const).snd)).sub
        (((hDc.clm_apply continuous_const).snd).mul ((hDc.clm_apply continuous_const).fst))
    have hJi : IntegrableOn J D μ :=
      (hJc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    have hone : IntegrableOn (fun _ : Plane => (1 : ℝ)) D μ :=
      (continuous_const.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
        subset_closure
    have heq : (∫ x in D, J x ∂μ) = ∫ _ : Plane in D, (1 : ℝ) ∂μ := by
      have h := integral_image_eq_integral_abs_det_fderiv_smul μ hD.measurableSet
        (f := φ.atTime t) (f' := fderiv ℝ (φ.atTime t))
        (fun x _ => ((hφ t).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        (φ.injective t).injOn (fun _ => (1 : ℝ))
      rw [himg] at h
      rw [h]
      apply setIntegral_congr_fun hD.measurableSet
      intro x _
      simp [J, abs_of_pos (hJpos t x)]
    have hae : (fun x => (1 : ℝ) - J x) =ᵐ[μ.restrict D] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae ?_ (hone.sub hJi)).mp
      · change (∫ x in D, (1 - J x) ∂μ) = 0
        rw [integral_sub hone hJi, heq, sub_self]
      · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        exact sub_nonneg.mpr (hJ x hx)
    have hall := Measure.eqOn_of_ae_eq hae (continuous_const.sub hJc).continuousOn
      continuousOn_const (by rw [hD.interior_eq]; exact subset_closure)
    have he := hall hp
    change 1 - J p = 0 at he
    linarith
  intro p hp
  let d := fun s => divergence F (φ.atTime s p)
  have hdc : Continuous d := hdiv.comp (continuous_iff_continuousAt.mpr
    fun s => (φ.ode p s).continuousAt)
  have hd (t : ℝ) (ht : ∀ x ∈ D, (∫ s in 0..t, divergence F (φ.atTime s x)) ≤ 0) :
      (∫ s in 0..t, d s) = 0 := by
    have he := hJac t (fun x hx => by
      rw [hdet, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (ht x hx)) p hp
    apply Real.exp_injective
    rwa [Real.exp_zero, ← hdet]
  have hright : HasDerivAt (fun t => ∫ s in 0..t, d s) (d 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hdc.intervalIntegrable _ _)
      hdc.stronglyMeasurable.stronglyMeasurableAtFilter hdc.continuousAt
  have he : d 0 = 0 := by
    rcases hsign with hn | hn
    · have hz : HasDerivWithinAt (fun t => ∫ s in 0..t, d s) 0 (Ici 0) 0 := by
        apply (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr _ (by simp)
        intro t ht
        apply hd
        intro x hx
        have hn' := intervalIntegral.integral_nonneg (μ := volume) ht
          (f := fun s => -divergence F (φ.atTime s x)) fun s _ => neg_nonneg.mpr (hn _ (hinv s hx))
        rw [intervalIntegral.integral_neg] at hn'
        exact neg_nonneg.mp hn'
      exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hright.hasDerivWithinAt hz
    · have hz : HasDerivWithinAt (fun t => ∫ s in 0..t, d s) 0 (Iic 0) 0 := by
        apply (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr _ (by simp)
        intro t ht
        apply hd
        intro x hx
        rw [intervalIntegral.integral_symm t 0]
        exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht fun s _ => hn _ (hinv s hx))
      exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hright.hasDerivWithinAt hz
  simpa [d, φ.zero] using he

private theorem Flow.deriv_comp {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F)
    {a : ℝ → ℝ} {x : ℝ → Plane} {r da : ℝ} {dx : Plane}
    (ha : HasDerivAt a da r) (hx : HasDerivAt x dx r) :
    HasDerivAt (fun s => φ.atTime (a s) (x s))
      (da • F (φ.atTime (a r) (x r)) + fderiv ℝ (φ.atTime (a r)) (x r) dx) r := by
  let θ : ℝ × Plane → Plane := fun u => φ.atTime u.1 u.2
  have hθ := fun p : ℝ × Plane => ODE.hasFDerivAt_solutions (θ := θ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hF.contDiffOn (mapsTo_univ _ _)
    (fun y _ => φ.zero y) (fun y _ s _ => (φ.ode y s).hasDerivWithinAt)
    (mem_univ _) (t := p.1) (x := p.2) (mem_univ _) (mem_univ _)
  have hh := ODE.hasFDerivAt_solutions_initial (θ := θ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ ordConnected_univ hF.contDiffOn (mapsTo_univ _ _)
    (fun y _ => φ.zero y) (fun y _ s _ => (φ.ode y s).hasDerivWithinAt)
    (mem_univ _) (t := a r) (x := x r) (mem_univ _) (mem_univ _)
  rw [hh.fderiv]
  have hax : HasDerivAt (fun s => (a s, x s)) (da, dx) r := ha.prodMk hx
  exact (hθ (a r, x r)).comp_hasDerivAt r hax

set_option maxHeartbeats 1000000 in
-- Building the local return map and differentiating its flux integral share this budget.
private theorem Flow.nearby_periodic {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F)
    {p : Plane} (hp : F p ≠ 0) {T : ℝ} (hT : 0 < T) (hret : φ.atTime T p = p)
    (hinj : InjOn (fun t => φ.atTime t p) (Ico 0 T))
    {D : Set Plane} (hD : IsOpen D) (hb : frontier D = range (fun t => φ.atTime t p))
    (hzero : ∀ x ∈ D, divergence F x = 0) {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ D ∩ U, F q ≠ 0 ∧ ∃ S ∈ Ioo 0 (T + 1), φ.atTime S q = q := by
  let n : Plane := (-(F p).2, (F p).1)
  let l := fun r : ℝ => p + r • n
  have hl (r : ℝ) : HasDerivAt l n r := by
    simpa [l] using ((hasDerivAt_id' r).smul_const n).const_add p
  let k : Plane → Plane := fun u => φ.atTime u.1 (l u.2)
  have hkc : ContDiff ℝ 1 k :=
    (φ.contDiff hF).comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hk0 : k 0 = p := by simp [k, l, φ.zero]
  let M : Plane →L[ℝ] Plane :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (F p)).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight n)
  have hM : HasFDerivAt k M 0 := by
    have hdiff := hkc.differentiable one_ne_zero (0 : Plane)
    refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    have hu := φ.deriv_comp hF ((hasDerivAt_id' 0).mul_const u.1)
      ((hl (0 * u.2)).scomp 0 ((hasDerivAt_id' 0).mul_const u.2))
    have hpath : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
    have hk : HasFDerivAt k (fderiv ℝ k 0) ((0 : ℝ) • u) := by
      simpa only [zero_smul] using hdiff.hasFDerivAt
    have hh := hk.comp_hasDerivAt 0 hpath
    have hid : φ.atTime 0 = id := funext φ.zero
    simpa [k, M, l, hid, φ.zero, mul_comm] using hh.unique hu
  have hpos : 0 < area (F p) n := by
    have hn : (F p).1 ≠ 0 ∨ (F p).2 ≠ 0 := by
      contrapose! hp
      exact Prod.ext hp.1 hp.2
    rcases hn with h | h <;> simp only [n, area] <;>
      nlinarith [sq_nonneg (F p).1, sq_nonneg (F p).2,
        sq_pos_of_ne_zero (by assumption : _)]
  have hdM : IsUnit M.det := by
    rw [det_eq_area]
    simpa [M, e₁, e₂] using hpos.ne'
  let E := (LinearEquiv.ofIsUnitDet (v := Module.Basis.finTwoProd ℝ)
    (v' := Module.Basis.finTwoProd ℝ) (f := M.toLinearMap) (by
      simpa [LinearMap.det_toMatrix] using hdM)).toContinuousLinearEquiv
  have heM : HasFDerivAt k (E : Plane →L[ℝ] Plane) 0 := hM
  let hs := hkc.contDiffAt.hasStrictFDerivAt heM one_ne_zero
  let B := hs.toOpenPartialHomeomorph k
  have hB0 : (0 : Plane) ∈ B.source := hs.mem_toOpenPartialHomeomorph_source
  have hBp : p ∈ B.target := hk0 ▸ hs.image_mem_toOpenPartialHomeomorph_target
  have hBinv : B.symm p = 0 := by rw [← hk0]; exact B.left_inv hB0
  have hBc : ContDiffAt ℝ 1 B.symm p := by
    rw [← hk0]
    exact hkc.contDiffAt.to_localInverse heM one_ne_zero
  -- Express the time-T flow in the local coordinates of the section.
  let g := fun r : ℝ => B.symm (φ.atTime T (l r))
  have hg0 : g 0 = 0 := by simpa [g, l, hret] using hBinv
  have hg : ContDiffAt ℝ 1 g 0 := by
    apply (show ContDiffAt ℝ 1 B.symm (φ.atTime T (l 0)) by
      simpa [l, hret] using hBc).comp 0
    exact ((φ.contDiff hF).comp (contDiff_const.prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const)))).contDiffAt
  have heq : ∀ᶠ s in 𝓝 (0 : ℝ), φ.atTime T (l s) = k (g s) := by
    have hc : Continuous fun s => φ.atTime T (l s) :=
      (φ.contDiff hF).continuous.comp (continuous_const.prodMk (by fun_prop))
    filter_upwards [hc.continuousAt (show B.target ∈ 𝓝 (φ.atTime T (l 0)) by
      simpa [l, hret] using B.open_target.mem_nhds hBp)] with s hs
    exact (B.right_inv hs).symm
  have hf : Continuous fun s => area (F (l s)) n := by
    have hc : Continuous (F ∘ l) := hF.continuous.comp
      (continuous_iff_continuousAt.mpr fun r => (hl r).continuousAt)
    exact (hc.fst.mul continuous_const).sub (hc.snd.mul continuous_const)
  have hnK : ∀ᶠ s in 𝓝 (0 : ℝ), l s ∈ frontier D → s = 0 := by
    have hJ : ∀ᶠ t in 𝓝 (0 : ℝ), (t, (0 : ℝ)) ∈ B.source := by
      exact (continuous_id.prodMk continuous_const).continuousAt
        (B.open_source.mem_nhds hB0)
    obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp hJ
    let P := Icc (-(T / 2)) (T / 2)
    let c := fun t => φ.atTime t p
    have hper := φ.periodic_of_return hret
    have hP : range c = c '' P := by
      refine subset_antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico hT t (-(T / 2))
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, he.symm⟩
    have hpre (t : ℝ) (ht : t ∈ P) (htp : c t = p) : t = 0 := by
      rcases le_total 0 t with h | h
      · apply hinj (x₁ := t) (x₂ := 0) ⟨h, by linarith [ht.2]⟩ ⟨le_rfl, hT⟩
        simpa [c, φ.zero] using htp
      · have he : c (t + T) = c T := (hper t).trans (htp.trans hret.symm)
        have hn : t + T = T := by
          by_contra hne
          have hlt : t + T < T := lt_of_le_of_ne (by linarith) hne
          have hEq : c (t + T) = c 0 := by simpa [c, hret, φ.zero] using he
          have hZ := hinj ⟨by linarith [ht.1], hlt⟩ ⟨le_rfl, hT⟩ hEq
          linarith [ht.1]
        linarith
    have hK : IsCompact (c '' (P \ Metric.ball 0 r)) :=
      (isCompact_Icc.diff Metric.isOpen_ball).image
        (continuous_iff_continuousAt.mpr fun t => (φ.ode p t).continuousAt)
    have hpK : p ∉ c '' (P \ Metric.ball 0 r) := by
      rintro ⟨t, ht, he⟩
      exact ht.2 (hpre t ht.1 he ▸ Metric.mem_ball_self hr)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
      (B.open_source.mem_nhds hB0),
      (hl 0).continuousAt (show (c '' (P \ Metric.ball 0 r))ᶜ ∈ 𝓝 (l 0) by
        simpa [l] using hK.isClosed.isOpen_compl.mem_nhds hpK)] with s hs hsc ht
    obtain ⟨t, htP, he⟩ := (hb.trans hP) ▸ ht
    have htr : t ∈ Metric.ball 0 r := by
      by_contra ht'
      exact hsc ⟨t, ⟨htP, ht'⟩, he⟩
    have H : (t, (0 : ℝ)) = (0, s) := B.injOn (hsmall htr) hs (by
      change k (t, (0 : ℝ)) = k (0, s)
      simpa [k, c, l, φ.zero] using he)
    exact (congrArg Prod.snd H).symm
  have hfp : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < area (F (l s)) n :=
    hf.continuousAt (Ioi_mem_nhds (by simpa [l] using hpos))
  obtain ⟨δ, hδ, hδm⟩ := Metric.mem_nhds_iff.mp
    (hnK.and (hfp.and ((hl 0).continuousAt (show U ∈ 𝓝 (l 0) by simpa [l] using hU))))
  have hδpos (s : ℝ) (hs : s ∈ Metric.ball 0 δ) : 0 < area (F (l s)) n := (hδm hs).2.1
  let A := fun s : ℝ => ∫ r in 0..s, area (F (l r)) n
  have hA (s : ℝ) : HasDerivAt A (area (F (l s)) n) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hAinj : InjOn A (Metric.ball 0 δ) :=
    (strictMonoOn_of_deriv_pos (convex_ball _ _) (fun s _ => (hA s).continuousAt.continuousWithinAt)
      fun s hs => by rw [(hA s).deriv]; exact hδpos s (interior_subset hs)).injOn
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ),
      φ.atTime T (l s) = k (g s) ∧ DifferentiableAt ℝ g s ∧
      (g s).2 ∈ Metric.ball 0 δ ∧ T - (g s).1 ∈ Ioo 0 (T + 1) := by
    have hdg : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s :=
      (hg.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
    refine heq.and (hdg.and ?_)
    have hc := hg.continuousAt
    have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), (g s).2 ∈ Metric.ball 0 δ :=
      hc.snd (by simpa [hg0] using Metric.ball_mem_nhds (0 : ℝ) hδ)
    refine h₁.and ?_
    have h : ContinuousAt (fun s => T - (g s).1) 0 := continuousAt_const.sub hc.fst
    apply h
    change Ioo 0 (T + 1) ∈ 𝓝 (T - (g 0).1)
    simpa only [hg0, Prod.fst_zero, sub_zero] using
      Ioo_mem_nhds hT (show T < T + 1 by linarith)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp
    (hevent.and (Metric.ball_mem_nhds (0 : ℝ) hδ))
  have hnearD : ∀ᶠ y in 𝓝 p, y ∈ B.target ∧ (B.symm y).2 ∈ Metric.ball 0 ρ :=
    Filter.Eventually.and (B.open_target.mem_nhds hBp)
      ((B.continuousAt_symm hBp).snd (by simpa [hBinv] using Metric.ball_mem_nhds 0 hρ))
  have hpfr : p ∈ frontier D := by rw [hb]; exact ⟨0, φ.zero p⟩
  have hpcl : p ∈ closure D := frontier_subset_closure hpfr
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp hpcl _ hnearD
  let r := (B.symm y).2
  have hr := hy.2
  have hxy : φ.atTime (B.symm y).1 (l r) = y := B.right_inv hy.1
  have hinv := φ.invariant hD hb
  have hrD : l r ∈ D := by
    have hr' := hinv (-(B.symm y).1) hyD
    have he := congrArg (φ.atTime (-(B.symm y).1)) hxy
    rw [← φ.add, neg_add_cancel, φ.zero] at he
    exact he.symm ▸ hr'
  have hrn : r ≠ 0 := by
    intro h
    have hrF : l r ∈ frontier D := by
      rw [h, hb]
      exact ⟨0, by simp [l, φ.zero]⟩
    exact (hD.frontier_eq ▸ hrF).2 hrD
  let L := uIcc 0 r
  have hL : L ⊆ Metric.ball 0 ρ :=
    (convex_ball (0 : ℝ) ρ).ordConnected.uIcc_subset (Metric.mem_ball_self hρ) hr
  -- The short section segment joining the boundary to the chosen interior point lies inside.
  have hDside : ∀ s ∈ L, s ≠ 0 → l s ∈ D := by
    let J := L \ {0}
    have hJc : IsPreconnected J := by
      rcases lt_or_gt_of_ne hrn with h | h
      · have he : J = Ico r 0 := by ext x; simp [J, L, uIcc_of_ge h.le]
        rw [he]
        exact isPreconnected_Ico
      · have he : J = Ioc 0 r := by ext x; simp [J, L, uIcc_of_le h.le]
        rw [he]
        exact isPreconnected_Ioc
    have hcover : J ⊆ l ⁻¹' D ∪ l ⁻¹' (closure D)ᶜ := by
      intro s hs
      by_contra hn
      have hfr : l s ∈ frontier D := by
        rw [hD.frontier_eq]
        simpa [and_comm] using hn
      exact hs.2 ((hδm (hρb (hL hs.1)).2).1 hfr)
    have hc : Continuous l := continuous_iff_continuousAt.mpr fun s => (hl s).continuousAt
    have hdj : Disjoint (l ⁻¹' D) (l ⁻¹' (closure D)ᶜ) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)
    have hsub := hJc.subset_left_of_subset_union (hD.preimage hc)
      (isClosed_closure.isOpen_compl.preimage hc) hdj hcover
      ⟨r, ⟨right_mem_uIcc, hrn⟩, hrD⟩
    exact fun s hs hns => hsub ⟨hs, hns⟩
  have hflux {q : Plane} (hq : q ∈ D) (t : ℝ) (v : Plane) :
      area (F (φ.atTime t q)) (fderiv ℝ (φ.atTime t) q v) = area (F q) v := by
    rw [← φ.push_velocity hF, φ.area_transport hF]
    simp [hzero _ (hinv _ hq)]
  have hgD {s : ℝ} (hs : s ∈ L) (hsp : s ≠ 0) : l (g s).2 ∈ D := by
    have hi := hinv (-(g s).1) (hinv T (hDside s hs hsp))
    rw [(hρb (hL hs)).1.1] at hi
    simpa [k, ← φ.add, φ.zero] using hi
  -- Differentiating the return relation in the section coordinate gives flux preservation.
  have hdA (s : ℝ) (hs : s ∈ interior L) :
      deriv (fun s => A (g s).2 - A s) s = 0 := by
    have hsL := interior_subset hs
    have hsne : s ≠ 0 := by
      change s ∈ interior (uIcc 0 r) at hs
      rcases le_total 0 r with h | h
      · rw [uIcc_of_le h, interior_Icc] at hs
        exact hs.1.ne'
      · rw [uIcc_of_ge h, interior_Icc] at hs
        exact hs.2.ne
    have hgd := (hρb (hL hsL)).1.2.1.hasDerivAt
    have hh₁ := φ.deriv_comp hF (hasDerivAt_const s T) (hl s)
    have h₁ : HasDerivAt (fun z => (g z).1) (deriv g s).1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hgd
    have h₂ : HasDerivAt (fun z => (g z).2) (deriv g s).2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hgd
    have hlg : HasDerivAt (fun z => l (g z).2) ((deriv g s).2 • n) s :=
      (hl (g s).2).scomp s h₂
    have hh₂ := φ.deriv_comp hF h₁ hlg
    have hge : (fun z => φ.atTime T (l z)) =ᶠ[𝓝 s] (fun z => k (g z)) :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (hL hsL))
        fun z hz => (hρb hz).1.1
    have H := (hh₁.congr_of_eventuallyEq hge.symm).unique hh₂
    have hd := congrArg (area (F (φ.atTime T (l s)))) H
    rw [(hρb (hL hsL)).1.1] at hd
    change area (F (k (g s))) _ = _ at hd
    have hpoint := (hρb (hL hsL)).1.1
    have hleft := hflux (hDside s hsL hsne) T n
    rw [hpoint] at hleft
    have hright := hflux (hgD hsL hsne) (g s).1 n
    have hdd : HasDerivAt (fun z => A (g z).2 - A z)
        ((deriv g s).2 * area (F (l (g s).2)) n - area (F (l s)) n) s := by
      simpa only [Function.comp_def, Pi.sub_def, smul_eq_mul] using
        ((hA (g s).2).scomp s h₂).sub (hA s)
    rw [hdd.deriv]
    simp only [zero_smul, zero_add, map_smul, k] at hd
    simp only [area, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at hd hleft hright ⊢
    linear_combination -hd + hleft - (deriv g s).2 * hright
  have hcont : ContinuousOn (fun s => A (g s).2 - A s) L := by
    intro s hs
    exact (((hA _).continuousAt.comp ((hρb (hL hs)).1.2.1.continuousAt.snd)).sub
      (hA _).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => A (g s).2 - A s) (interior L) := by
    intro s hs
    exact (((hA _).differentiableAt.comp s
      (hρb (hL (interior_subset hs))).1.2.1.snd).sub (hA _).differentiableAt).differentiableWithinAt
  have hconst : A (g r).2 - A r = A (g 0).2 - A 0 := by
    apply le_antisymm
    · rcases le_total 0 r with h | h
      · exact (antitoneOn_of_deriv_nonpos (convex_uIcc _ _) hcont hdiff
          (fun s hs => (hdA s hs).le)) left_mem_uIcc right_mem_uIcc h
      · exact (monotoneOn_of_deriv_nonneg (convex_uIcc _ _) hcont hdiff
          (fun s hs => (hdA s hs).ge)) right_mem_uIcc left_mem_uIcc h
    · rcases le_total 0 r with h | h
      · exact (monotoneOn_of_deriv_nonneg (convex_uIcc _ _) hcont hdiff
          (fun s hs => (hdA s hs).ge)) left_mem_uIcc right_mem_uIcc h
      · exact (antitoneOn_of_deriv_nonpos (convex_uIcc _ _) hcont hdiff
          (fun s hs => (hdA s hs).le)) right_mem_uIcc left_mem_uIcc h
  have hgfixed : (g r).2 = r := by
    apply hAinj (hρb hr).1.2.2.1 (hρb hr).2
    simp only [hg0, Prod.snd_zero, sub_self] at hconst
    exact sub_eq_zero.mp hconst
  refine ⟨l r, ⟨hrD, (hδm (hρb hr).2).2.2⟩, ?_, T - (g r).1, (hρb hr).1.2.2.2, ?_⟩
  · intro he
    have h := hδpos r (hρb hr).2
    simp [he, area] at h
  · have he := (hρb hr).1.1
    change φ.atTime T (l r) = φ.atTime (g r).1 (l (g r).2) at he
    rw [hgfixed] at he
    have h := congrArg (φ.atTime (-(g r).1)) he
    rw [← φ.add, ← φ.add, neg_add_cancel, φ.zero] at h
    rwa [sub_eq_add_neg, add_comm T]

private theorem close_on_period {F : Plane → Plane} (φ : Flow F) (hF : ContDiff ℝ 1 F)
    (p : Plane) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (T + 1),
      dist (expPoint (φ.atTime t q)) (expPoint (φ.atTime t p)) < ε := by
  let K := Icc 0 (T + 1) ×ˢ Metric.closedBall p 1
  have hc : Continuous (fun a : ℝ × Plane => expPoint (φ.atTime a.1 a.2)) :=
    contDiff_expPoint.continuous.comp (φ.contDiff hF).continuous
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  filter_upwards [Metric.ball_mem_nhds p (lt_min hδ zero_lt_one)] with q hq t ht
  have hd := lt_min_iff.mp (Metric.mem_ball.mp hq)
  exact hh (t, q) ⟨ht, Metric.mem_closedBall.mpr hd.2.le⟩
    (t, p) ⟨ht, Metric.mem_closedBall_self zero_le_one⟩
    (by simpa [Prod.dist_eq, max_eq_right (dist_nonneg : 0 ≤ dist q p)] using hd.1)

/-- **No limit cycles under same-sign self-regulation.** Let `f, g` be `C¹` on the open
quadrant. If the self-regulation terms `∂f/∂x` and `∂g/∂y` are both nonpositive everywhere,
or both nonnegative everywhere, in the open quadrant, and are not both identically zero
there, then system (1) has no limit cycle in the open quadrant (no isolated nonconstant
periodic solution there).

Source: Mian et al. (2026), Proposition 4.8. -/
public theorem no_limit_cycle_of_same_sign_self_regulation
    (f g : ℝ × ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hg : ContDiffOn ℝ 1 g (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hsign : (∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), deriv (fun u : ℝ => f (u, p.2)) p.1 ≤ 0 ∧
        ∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), deriv (fun v : ℝ => g (p.1, v)) p.2 ≤ 0) ∨
      (∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), 0 ≤ deriv (fun u : ℝ => f (u, p.2)) p.1 ∧
        ∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), 0 ≤ deriv (fun v : ℝ => g (p.1, v)) p.2))
    (hnontriv : ¬ ((∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), deriv (fun u : ℝ => f (u, p.2)) p.1 = 0) ∧
        (∀ p ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0), deriv (fun v : ℝ => g (p.1, v)) p.2 = 0))) :
    ¬ ∃ c : ℝ → ℝ × ℝ, IsLimitCycleIn f g c := by
  -- Weak sign control suffices: zero divergence on the inside gives nearby periodic orbits.
  have _ := hnontriv
  rintro ⟨c, ⟨⟨hc, hq, P, hP, hper, t₁, hnc⟩, ε, hε, hiso⟩⟩
  let z : ℝ → Plane := logPoint ∘ c
  let F : Plane → Plane := fun q => (f (expPoint q), g (expPoint q))
  have hF : ContDiff ℝ 1 F := by
    apply contDiffOn_univ.mp
    exact (hf.prodMk hg).comp contDiff_expPoint.contDiffOn (fun q _ => expPoint_mem q)
  have hode (t : ℝ) : HasDerivAt z (F (z t)) t := log_solution hc hq t
  have hc_exp (t : ℝ) : expPoint (z t) = c t := expPoint_logPoint (hq t)
  have hzp : Function.Periodic z P := fun t => congrArg logPoint (hper t)
  have hzn : z t₁ ≠ z 0 := by
    intro h
    exact hnc (by simpa only [hc_exp] using congrArg expPoint h)
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  have hzK : range z = z '' Icc 0 P := by
    refine subset_antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, he⟩ := hzp.exists_mem_Ico₀ hP t
    exact ⟨u, Ico_subset_Icc_self hu, he.symm⟩
  have hzcompact : IsCompact (range z) := hzK ▸ isCompact_Icc.image hzc
  obtain ⟨G, hG, hGF, ψ, hu⟩ := exists_flow_eqOn hF hzcompact.isBounded
  have hzG (t : ℝ) : HasDerivAt z (G (z t)) t := by
    rw [(hGF _ (mem_range_self t)).eq_of_nhds]
    exact hode t
  have hzψ := hu z hzG
  have hG0 : G (z 0) ≠ 0 := by
    intro he
    have hconst := hu (fun _ => z 0) fun t => by simpa [he] using hasDerivAt_const t (z 0)
    exact hzn ((congrFun hzψ t₁).trans (congrFun hconst t₁).symm)
  have hPret : ψ.atTime P (z 0) = z 0 := by
    rw [← congrFun hzψ P]
    simpa using hzp 0
  obtain ⟨T, hT, hTr, hTi⟩ := ψ.simple_period hG0 hP hPret
  have hTr' : z T = z 0 := (congrFun hzψ T).trans hTr
  have hTper : Function.Periodic z T := hzψ ▸ ψ.periodic_of_return hTr
  have hTinj : InjOn z (Ico 0 T) := hzψ ▸ hTi
  obtain ⟨D, hD, hbD, hfront⟩ := jordan_interior hzc hT hTper hTinj
  obtain ⟨V, hV, hVF, φ, hv⟩ := exists_flow_eqOn hF hbD.closure
  have hzV (t : ℝ) : HasDerivAt z (V (z t)) t := by
    have ht : z t ∈ closure D := frontier_subset_closure (hfront.symm ▸ mem_range_self t)
    rw [(hVF _ ht).eq_of_nhds]
    exact hode t
  have hzφ := hv z hzV
  have hV0 : V (z 0) ≠ 0 := by
    intro he
    have hconst := hv (fun _ => z 0) fun t => by simpa [he] using hasDerivAt_const t (z 0)
    exact hzn ((congrFun hzφ t₁).trans (congrFun hconst t₁).symm)
  have hTφ : φ.atTime T (z 0) = z 0 := (congrFun hzφ T).symm.trans hTr'
  have hfφ : frontier D = range (fun t => φ.atTime t (z 0)) := hfront.trans (congrArg range hzφ)
  have hinv := φ.invariant hD hfφ
  have hdV (q : Plane) (hq' : q ∈ D) :
      divergence V q =
        Real.exp q.1 * deriv (fun x : ℝ => f (x, (expPoint q).2)) (expPoint q).1 +
        Real.exp q.2 * deriv (fun y : ℝ => g ((expPoint q).1, y)) (expPoint q).2 := by
    rw [divergence, (hVF _ (subset_closure hq')).fderiv_eq]
    change divergence F q = _
    rw [divergence_eq (hF.differentiable one_ne_zero q)]
    exact congrArg₂ (· + ·) (section_deriv hf q) (section_deriv_snd hg q)
  have hVsign : (∀ q ∈ D, divergence V q ≤ 0) ∨ (∀ q ∈ D, 0 ≤ divergence V q) := by
    rcases hsign with h | h
    · exact Or.inl fun q hq' => (hdV q hq').symm ▸ add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ((h _ (expPoint_mem q)).1))
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          ((h _ (expPoint_mem q)).2 _ (expPoint_mem q)))
    · exact Or.inr fun q hq' => (hdV q hq').symm ▸ add_nonneg
        (mul_nonneg (Real.exp_pos _).le ((h _ (expPoint_mem q)).1))
        (mul_nonneg (Real.exp_pos _).le ((h _ (expPoint_mem q)).2 _ (expPoint_mem q)))
  have hdiv := divergence_zero_inside hV φ hD hbD hinv hVsign
  obtain ⟨q, hqD, hneq, S, hS, hSr⟩ := φ.nearby_periodic hV hV0 hT hTφ
    (hzφ ▸ hTinj) hD hfφ hdiv (close_on_period φ hV (z 0) T hε)
  let d := fun t => expPoint (φ.atTime t q)
  have hdper : Function.Periodic d S := fun t =>
    congrArg expPoint (φ.periodic_of_return hSr t)
  have hds : IsSolution f g d := by
    apply exp_solution
    intro t
    have h := φ.ode q t
    rw [(hVF _ (subset_closure (hinv t hqD.1))).eq_of_nhds] at h
    exact h
  have hdnc : ∃ t, d t ≠ d 0 := by
    by_contra! h
    have he : (fun t => φ.atTime t q) = fun _ => q := by
      funext t
      have h' := congrArg logPoint (h t)
      simpa [d, logPoint, expPoint, Real.log_exp, φ.zero] using h'
    have h' := φ.ode q 0
    rw [he, φ.zero] at h'
    exact hneq (h'.unique (hasDerivAt_const 0 q))
  have hdr := hiso d ⟨hds, fun _ => expPoint_mem _, S, hS.1, hdper, hdnc⟩ (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, heq⟩ := hdper.exists_mem_Ico₀ hS.1 t
    refine ⟨c u, mem_range_self u, ?_⟩
    rw [heq, ← hc_exp u, congrFun hzφ u]
    exact hqD.2 u ⟨hu.1, hu.2.le.trans hS.2.le⟩)
  have hqd : d 0 ∈ range c := hdr ▸ mem_range_self 0
  obtain ⟨t, ht⟩ := hqd
  have hqz : z t = q := by
    have h := congrArg logPoint ht
    simpa [z, d, logPoint, expPoint, Real.log_exp, φ.zero] using h
  have hqfr : q ∈ frontier D := hfront.symm ▸ ⟨t, hqz⟩
  exact (hD.frontier_eq ▸ hqfr).2 hqD.1

end WantedExt.Biology.SameSignSelfRegulationWanted
