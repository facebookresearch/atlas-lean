/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SISRecruitmentFreeBoundary
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit infection profiles for the SIS model with recruitment

The free-boundary limits for convex risk functions have a contact interval
around the minimum, or concentrate at a boundary according to its slope.
-/

namespace WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted

open MeasureTheory Filter Topology
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
open scoped ContDiff ENNReal

/-- $\mu$ has the infection density $\rho(x) = (\Lambda - h(x) + d_S\, h''(x)) / \eta(x)$ on the
open interval $(a, b)$: $\rho$ is nonnegative and integrable on $(a, b)$, and $\mu(B)$ is
`ENNReal.ofReal` of $\int_B \rho(x)\, dx$ for every measurable $B \subseteq (a, b)$. -/
@[expose] public def HasInfectionDensity (a b Λ dS : ℝ) (h η : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  let ρ := fun x => (Λ - h x + dS * deriv (deriv h) x) / η x
  (∀ x ∈ Set.Ioo a b, 0 ≤ ρ x) ∧
    IntegrableOn ρ (Set.Ioo a b) ∧
    ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioo a b →
      μ B = ENNReal.ofReal (∫ x in B, ρ x)

/-- $u$ is $C^2$ on $[a, b]$ and satisfies $-d_S\, u''(x) = \Lambda - u(x)$ for every
$x \in (a, b)$. -/
public def IsSusceptibleProfile (a b Λ dS : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc a b) ∧
    ∀ x ∈ Set.Ioo a b, -dS * deriv (deriv u) x = Λ - u x

/-- The left contact boundary equation
$\tanh(a / \sqrt{d_S}) = -\sqrt{d_S}\, h'(a) / (\Lambda - h(a))$, where $h'$ is the derivative
of $h$ within $[0, L]$, one-sided at the endpoints. -/
@[expose] public def LeftBoundaryEquation (L Λ dS a : ℝ) (h : ℝ → ℝ) : Prop :=
  Real.tanh (a / Real.sqrt dS) =
    -(Real.sqrt dS * derivWithin h (Set.Icc (0 : ℝ) L) a) / (Λ - h a)

/-- The right contact boundary equation
$\tanh((b - L) / \sqrt{d_S}) = -\sqrt{d_S}\, h'(b) / (\Lambda - h(b))$, where $h'$ is the
derivative of $h$ within $[0, L]$, one-sided at the endpoints. -/
@[expose] public def RightBoundaryEquation (L Λ dS b : ℝ) (h : ℝ → ℝ) : Prop :=
  Real.tanh ((b - L) / Real.sqrt dS) =
    -(Real.sqrt dS * derivWithin h (Set.Icc (0 : ℝ) L) b) / (Λ - h b)

/-- A contact-interval profile: $\hat S = h$ on $[a, b]$; $\mu$ has the infection density
$(\Lambda - h + d_S\, h'') / \eta$ on $(a, b)$ (`HasInfectionDensity`); on $[0, a) \cup (b, L]$,
$\hat S < h$ and $\mu$ vanishes. If $0 < a$, then $\hat S$ is $C^2$ on $[0, a]$ with
$-d_S\, \hat S'' = \Lambda - \hat S$ on $(0, a)$ and $\hat S'(0) = 0$; if $b < L$, then $\hat S$ is
$C^2$ on $[b, L]$ with $-d_S\, \hat S'' = \Lambda - \hat S$ on $(b, L)$ and $\hat S'(L) = 0$.
Endpoint derivatives are taken within $[0, L]$. -/
@[expose] public def HasContactIntervalProfile (L Λ dS a b : ℝ) (h η Ŝ : ℝ → ℝ)
    (μ : Measure ℝ) : Prop :=
  Set.EqOn Ŝ h (Set.Icc a b) ∧
    HasInfectionDensity a b Λ dS h η μ ∧
    (∀ x ∈ Set.Ico (0 : ℝ) a ∪ Set.Ioc b L, Ŝ x < h x) ∧
    μ (Set.Ico (0 : ℝ) a ∪ Set.Ioc b L) = 0 ∧
    (0 < a → IsSusceptibleProfile 0 a Λ dS Ŝ ∧
      derivWithin Ŝ (Set.Icc (0 : ℝ) L) 0 = 0) ∧
    (b < L → IsSusceptibleProfile b L Λ dS Ŝ ∧
      derivWithin Ŝ (Set.Icc (0 : ℝ) L) L = 0)

/-- $u$ is $C^2$ on $[0, L]$, satisfies $-d_S\, u''(x) = \Lambda - u(x)$ on $(0, L)$, is
positive on $[0, L]$, has $u'(n) = 0$ at the Neumann endpoint $n$ (derivative within
$[0, L]$), and touches $h$ at the contact endpoint: $u(e) = h(e)$. -/
public def IsBoundaryProfile (L Λ dS e n : ℝ) (h u : ℝ → ℝ) : Prop :=
  IsSusceptibleProfile 0 L Λ dS u ∧
    (∀ x ∈ Set.Icc (0 : ℝ) L, 0 < u x) ∧
    derivWithin u (Set.Icc (0 : ℝ) L) n = 0 ∧ u e = h e

open Set

variable {L Λ d a b : ℝ} {h η u : ℝ → ℝ} {μ : Measure ℝ}

private noncomputable def slopeOn (L : ℝ) (f : ℝ → ℝ) := derivWithin f (Icc 0 L)

private lemma slope_deriv (hL : 0 < L) (hf : ContDiffOn ℝ 2 h (Icc 0 L))
    {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt h (slopeOn L h x) x ∧
    HasDerivAt (slopeOn L h) (deriv (deriv h) x) x ∧
    slopeOn L (slopeOn L h) x = deriv (deriv h) x := by
  have hn := Icc_mem_nhds hx.1 hx.2
  have hm := Ioo_subset_Icc_self hx
  have hc := hf.derivWithin (uniqueDiffOn_Icc hL) (m := 1) (by decide)
  have eq : slopeOn L (slopeOn L h) x = deriv (deriv h) x := by
    rw [slopeOn, derivWithin_of_mem_nhds hn]
    exact (show EqOn (slopeOn L h) (deriv h) (Ioo 0 L) from
      fun _ ht => derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).deriv isOpen_Ioo hx
  refine ⟨(hf.differentiableOn (by decide) x hm).hasDerivWithinAt.hasDerivAt hn, ?_, eq⟩
  rw [← eq]
  exact (hc.differentiableOn (by decide) x hm).hasDerivWithinAt.hasDerivAt hn

private structure LimitData (L Λ d : ℝ) (h η u : ℝ → ℝ) (μ : Measure ℝ) where
  length : 0 < L
  diffusion : 0 < d
  risk : ContDiffOn ℝ 2 h (Icc 0 L)
  positive : ∀ x ∈ Icc 0 L, 0 < h x
  below : ∀ x ∈ Icc 0 L, h x < Λ
  rate : ContinuousOn η (Icc 0 L)
  mortality : ∀ x ∈ Icc 0 L, 0 < η x
  cont : ContinuousOn u (Icc 0 L)
  obstacle : ∀ x ∈ Icc 0 L, u x ≤ h x
  contact : μ {x ∈ Icc 0 L | u x ≠ h x} = 0
  weak : IsWeakFreeBoundarySolution L d Λ u η μ
  β : ℝ → ℝ
  trans : ContinuousOn β (Icc 0 L)
  transPos : ∀ x ∈ Icc 0 L, 0 < β x
  S : ℕ → ℝ → ℝ
  I : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiffOn ℝ 2 (S n) (Icc 0 L)
  infected : ∀ n, ContinuousOn (I n) (Icc 0 L)
  ipos : ∀ n x, x ∈ Icc 0 L → 0 < I n x
  left : ∀ n, slopeOn L (S n) 0 = 0
  right : ∀ n, slopeOn L (S n) L = 0
  ode : ∀ n x, x ∈ Ioo 0 L → d * deriv (deriv (S n)) x =
    S n x - Λ + I n x * (β x * (S n x - h x) + η x)
  uniform : TendstoUniformlyOn S u atTop (Icc 0 L)
  measures : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 L) →
    Tendsto (fun n => ∫ x in (0 : ℝ)..L, I n x * ζ x) atTop (𝓝 (∫ x in Icc 0 L, ζ x ∂μ))

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

-- The infection term in the energy estimate is bounded below by a single
-- error on the whole habitat. It tends to zero by contact and convergence.
private lemma infection_error :
    ∃ E : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (E n) (Icc 0 L)) ∧
      (∀ n x, x ∈ Icc 0 L → 0 ≤ E n x) ∧
      Tendsto (fun n => ∫ x in (0 : ℝ)..L, E n x) atTop (𝓝 0) ∧
      ∀ n x, x ∈ Icc 0 L → ∀ v, 0 ≤ v → v ≤ h x →
        -(E n x) ≤ D.I n x * (D.β x * (D.S n x - h x) + η x) * (D.S n x - v) := by
  have hm (n : ℕ) := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr D.length.le)
    (D.cont.sub (D.smooth n).continuousOn).abs
  choose t ht hmax using hm
  let r (n : ℕ) := |u (t n) - D.S n (t n)|
  have hr : Tendsto r atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp D.uniform ε hε] with n hn
    simpa [Real.dist_eq, r] using hn _ (ht n)
  let K (x : ℝ) := D.β x * h x + η x
  have hK : ContinuousOn K (Icc 0 L) := (D.trans.mul D.risk.continuousOn).add D.rate
  let W (x : ℝ) := K x * |u x - h x|
  have hW : ContinuousOn W (Icc 0 L) := hK.mul (D.cont.sub D.risk.continuousOn).abs
  have hw : (∫ x in Icc 0 L, W x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx => ?_) D.contact
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨hx, hn⟩ := hx
    exact ⟨hx, fun e => hn (by simp [W, e])⟩
  let E (n : ℕ) (x : ℝ) := D.I n x * W x + r n * (D.I n x * K x)
  have ec (n : ℕ) := ((D.infected n).mul hW).add (((D.infected n).mul hK).const_mul (r n))
  have kp (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ K x :=
    (add_pos (mul_pos (D.transPos x hx) (D.positive x hx)) (D.mortality x hx)).le
  refine ⟨E, ec, ?_, ?_, ?_⟩
  · intro n x hx
    have := D.ipos n x hx
    have := kp x hx
    dsimp only [E, W, r]
    positivity
  · have lim := (D.measures W hW).add (hr.mul (D.measures K hK))
    rw [hw, zero_mul, add_zero] at lim
    refine lim.congr' (.of_forall fun n => ?_)
    dsimp only [E]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
    · exact ((D.infected n).mul hW).intervalIntegrable_of_Icc D.length.le
    · exact (((D.infected n).mul hK).const_mul (r n)).intervalIntegrable_of_Icc D.length.le
  · intro n x hx v hv hvh
    have h₁ : |u x - D.S n x| ≤ r n := hmax n hx
    have h₂ : -(r n + |u x - h x|) ≤ D.S n x - h x := by
      linarith [le_abs_self (u x - D.S n x), neg_le_abs (u x - h x)]
    have h₃ : 0 ≤ D.β x * (h x - v) + η x :=
      add_nonneg (mul_nonneg (D.transPos x hx).le (sub_nonneg.mpr hvh)) (D.mortality x hx).le
    have h₄ : D.β x * (h x - v) + η x ≤ K x := by
      unfold K
      gcongr
      · exact (D.transPos x hx).le
      · exact sub_le_self _ hv
    have h₅ := mul_le_mul_of_nonneg_left h₂ h₃
    have h₆ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ r n + |u x - h x| by
      dsimp [r]; positivity)
    have h₇ : -(K x * |u x - h x| + r n * K x) ≤
        (D.β x * (D.S n x - h x) + η x) * (D.S n x - v) := by
      linarith only [h₅, h₆, mul_nonneg (D.transPos x hx).le (sq_nonneg (D.S n x - h x)),
        mul_nonneg (D.mortality x hx).le (sub_nonneg.mpr hvh)]
    dsimp only [E, W]
    linarith only [mul_le_mul_of_nonneg_left h₇ (D.ipos n x hx).le]

end LimitData

-- A lower bound on a flux increment, with a rigidity statement in the zero case.
private def Gain (p q : ℕ → ℝ) (P : Prop) : Prop :=
  ∃ (f : ℕ → ℝ) (c : ℝ), Tendsto f atTop (𝓝 c) ∧ 0 ≤ c ∧
    (c = 0 → P) ∧ ∀ n, f n ≤ q n - p n

private lemma Gain.trans {p q r : ℕ → ℝ} {P Q : Prop} (hp : Gain p q P) (hq : Gain q r Q) :
    Gain p r (P ∧ Q) := by
  obtain ⟨f, c, hf, hc, hP, hp⟩ := hp
  obtain ⟨g, e, hg, he, hQ, hq⟩ := hq
  exact ⟨_, _, hf.add hg, add_nonneg hc he, fun h => ⟨hP (by linarith), hQ (by linarith)⟩,
    fun n => by linarith [hp n, hq n]⟩

private lemma Gain.close {p q : ℕ → ℝ} {P : Prop} {x y : ℝ} (g : Gain p q P)
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y)) (h : y ≤ x) : P := by
  obtain ⟨f, c, hf, hc, hP, hbound⟩ := g
  apply hP
  linarith [le_of_tendsto_of_tendsto hf (hq.sub hp) (.of_forall hbound)]

private lemma product_limit {S : ℕ → ℝ → ℝ} {v w : ℝ → ℝ} (hab : a ≤ b)
    (hs : TendstoUniformlyOn S u atTop (Icc a b)) (hc : ContinuousOn u (Icc a b))
    (hsc : ∀ n, ContinuousOn (S n) (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, (S n x - v x) * (S n x - w x)) atTop
      (𝓝 (∫ x in a..b, (u x - v x) * (u x - w x))) := by
  have sub (g : ℝ → ℝ) : TendstoLocallyUniformlyOn (fun n x => S n x - g x)
      (fun x => u x - g x) atTop (Icc a b) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    simpa only [Metric.tendstoUniformlyOn_iff, dist_sub_right] using hs
  apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
  · rw [uIcc_of_le hab]
    exact .of_forall fun n => ((hsc n).sub hv).mul ((hsc n).sub hw)
  rw [uIcc_of_le hab, ← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc]
  exact (sub v).mul₀ (sub w) (hc.sub hv) (hc.sub hw)

private lemma square_integral {f : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn h (Icc a b))
    (hl : ∀ x ∈ Ioo a b, (u x - h x) ^ 2 ≤ f x) :
    0 ≤ (∫ x in a..b, f x) ∧ ((∫ x in a..b, f x) = 0 → EqOn u h (Icc a b)) := by
  have cs := (hu.sub hv).pow 2
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (cs.intervalIntegrable_of_Icc (μ := volume) hab.le) (hc.intervalIntegrable_of_Icc hab.le) hl
  refine ⟨(intervalIntegral.integral_nonneg hab.le fun x _ => sq_nonneg _).trans hm, ?_⟩
  intro hz x hx
  by_contra hne
  have hp := intervalIntegral.integral_pos hab cs (fun _ _ => sq_nonneg _)
    ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  exact (hp.trans_le hm).ne hz.symm

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

private noncomputable def flux (x z p : ℝ) (n : ℕ) :=
  d * (slopeOn L (D.S n) x - p) * (D.S n x - z)

private lemma endpoint {x : ℝ} (hx : x ∈ Icc 0 L) (hx' : ∀ n, slopeOn L (D.S n) x = 0)
    (v p : ℝ) : Tendsto (D.flux x v p) atTop (𝓝 (d * (0 - p) * (u x - v))) := by
  refine (((D.uniform.tendsto_at hx).sub_const v).const_mul (d * (0 - p))).congr' ?_
  exact .of_forall fun n => by simp only [flux, hx']

private lemma compare {v p q : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hv : ContinuousOn v (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt v (p x) x)
    (hd' : ∀ x ∈ Ioo a b, HasDerivAt p (q x) x)
    (hbound : ∀ x ∈ Ioo a b, 0 ≤ v x ∧ v x ≤ h x)
    (hres : ∀ x ∈ Ioo a b, (Λ + d * q x - v x) * (u x - v x) ≤ 0) :
    Gain (D.flux a (v a) (p a)) (D.flux b (v b) (p b)) (EqOn u v (Icc a b)) := by
  have sub := Icc_subset_Icc ha hb
  have hu := D.cont.mono sub
  let w (x : ℝ) := Λ + d * q x
  have hw : ContinuousOn w (Icc a b) := continuousOn_const.add (hq.const_mul d)
  let f (s : ℝ → ℝ) (x : ℝ) := (s x - v x) * (s x - w x)
  have hf := product_limit hab.le (D.uniform.mono sub) hu
    (fun n => (D.smooth n).continuousOn.mono sub) hv hw
  have hn := square_integral (f := f u) hab ((hu.sub hv).mul (hu.sub hw)) hu hv (by
    intro x hx
    dsimp only [f, w]
    linarith only [hres x hx])
  obtain ⟨E, ec, ep, el, eb⟩ := D.infection_error
  have ht := hf.sub el
  rw [sub_zero] at ht
  refine ⟨_, _, ht, hn.1, hn.2, fun n => ?_⟩
  have sc := (D.smooth n).continuousOn.mono sub
  let P := slopeOn L (D.S n)
  have pc : ContinuousOn P (Icc a b) := ((D.smooth n).continuousOn_derivWithin
    (uniqueDiffOn_Icc D.length) (by decide)).mono sub
  let G (x : ℝ) := d * (P x - p x) * (D.S n x - v x)
  let g (x : ℝ) := d * (slopeOn L P x - q x) * (D.S n x - v x) +
    d * (P x - p x) * (P x - p x)
  have gc : ContinuousOn g (Icc a b) := by
    have hc := (D.smooth n).derivWithin (uniqueDiffOn_Icc D.length) (m := 1) (by decide)
    have qc : ContinuousOn (slopeOn L P) (Icc a b) :=
      (hc.continuousOn_derivWithin (uniqueDiffOn_Icc D.length) le_rfl).mono sub
    exact (((qc.sub hq).const_mul d).mul (sc.sub hv)).add
      (((pc.sub hp).const_mul d).mul (pc.sub hp))
  have gi := gc.intervalIntegrable_of_Icc (μ := volume) hab.le
  have ge : (∫ x in a..b, g x) = G b - G a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (((pc.sub hp).const_mul d).mul (sc.sub hv)) ?_ gi
    intro x hx
    obtain ⟨hs, hs', h₂⟩ := slope_deriv D.length (D.smooth n) (Ioo_subset_Ioo ha hb hx)
    rw [← h₂] at hs'
    exact ((hs'.sub (hd' x hx)).const_mul d).mul (hs.sub (hd x hx))
  have fi : IntervalIntegrable (f (D.S n)) volume a b :=
    ((sc.sub hv).mul (sc.sub hw)).intervalIntegrable_of_Icc hab.le
  have ei := ((ec n).mono sub).intervalIntegrable_of_Icc (μ := volume) hab.le
  have em := intervalIntegral.integral_mono_interval ha hab.le hb
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx =>
      ep n x (Ioc_subset_Icc_self hx))) ((ec n).intervalIntegrable_of_Icc (μ := volume) D.length.le)
  change (∫ x in a..b, f (D.S n) x) - (∫ x in (0 : ℝ)..L, E n x) ≤ G b - G a
  refine (sub_le_sub_left em _).trans ?_
  rw [← ge, ← intervalIntegral.integral_sub fi ei]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le (fi.sub ei) gi ?_
  intro x hx
  have hx' := Ioo_subset_Ioo ha hb hx
  have h₂ := (slope_deriv D.length (D.smooth n) hx').2.2
  have he := eb n x (Ioo_subset_Icc_self hx') (v x) (hbound x hx).1 (hbound x hx).2
  change (D.S n x - v x) * (D.S n x - w x) - E n x ≤ g x
  dsimp only [w, g, P]
  rw [h₂]
  linarith only [he, congrArg (fun z => z * (D.S n x - v x)) (D.ode n x hx'),
    mul_nonneg D.diffusion.le (sq_nonneg (slopeOn L (D.S n) x - p x))]

end LimitData

private lemma test_ibp {v p : ℝ → ℝ} (hL : 0 < L) (hv : ContinuousOn v (Icc 0 L))
    (hp : ContinuousOn p (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt v (p x) x) :
    IsWeakDeriv1D L v p := by
  intro φ hφ _ hs
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := L) (u := v) (u' := p) (v := φ) (v' := deriv φ)
    (by rwa [uIcc_of_le hL.le]) hφ.continuous.continuousOn
    (by rwa [min_eq_left hL.le, max_eq_right hL.le])
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (hp.intervalIntegrable_of_Icc hL.le) (hφ'.intervalIntegrable _ _)
  have e₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hs h).1.false
  have eL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun h => (hs h).2.false
  simpa only [e₀, eL, mul_zero, sub_zero, zero_sub, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo] using eq

private lemma weighted_density [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ → ℝ} (hr : Integrable r ν) (he : Integrable η μ)
    (hη : ∀ x ∈ Ioo a b, 0 < η x)
    (test : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ x, η x * φ x ∂μ) = ∫ x, r x * φ x ∂ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hs : B ⊆ Ioo a b) :
    (∫ _ in B, (1 : ℝ) ∂μ) = ∫ x in B, r x / η x ∂ν := by
  let σ := μ + ν
  have hm : μ ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : ν ≪ σ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let f (x : ℝ) := (μ.rnDeriv σ x).toReal * η x - (ν.rnDeriv σ x).toReal * r x
  have fi : Integrable f σ := ((integrable_toReal_rnDeriv_mul_iff hm).mpr he).sub
    ((integrable_toReal_rnDeriv_mul_iff hn).mpr hr)
  have ae : ∀ᵐ x ∂σ, x ∈ Ioo a b → f x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (fi.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ hc hs
    have e : (fun x => φ x • f x) = fun x => (μ.rnDeriv σ x).toReal * (η x * φ x) -
        (ν.rnDeriv σ x).toReal * (r x * φ x) := by
      funext x
      simp only [f, smul_eq_mul]
      ring
    rw [e, integral_sub, integral_toReal_rnDeriv_mul hm,
      integral_toReal_rnDeriv_mul hn, test φ hφ hc hs, sub_self]
    · exact (integrable_toReal_rnDeriv_mul_iff hm).mpr
        (he.mul_of_top_left (hφ.continuous.memLp_of_hasCompactSupport hc))
    · exact (integrable_toReal_rnDeriv_mul_iff hn).mpr
        (hr.mul_of_top_left (hφ.continuous.memLp_of_hasCompactSupport hc))
  rw [← setIntegral_toReal_rnDeriv_mul hm hB,
    ← setIntegral_toReal_rnDeriv_mul hn hB]
  refine integral_congr_ae ((ae_restrict_iff' hB).mpr ?_)
  filter_upwards [ae] with x hx hxB
  have hh := sub_eq_zero.mp (hx (hs hxB))
  rw [mul_one, ← mul_div_assoc, eq_div_iff (hη x (hs hxB)).ne']
  exact hh

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

include D

private lemma jet : ContinuousOn (slopeOn L h) (Icc 0 L) ∧
    ContinuousOn (slopeOn L (slopeOn L h)) (Icc 0 L) ∧
    ∀ x ∈ Ioo 0 L, HasDerivAt h (slopeOn L h x) x ∧
      HasDerivAt (slopeOn L h) (slopeOn L (slopeOn L h) x) x := by
  have hc := D.risk.derivWithin (uniqueDiffOn_Icc D.length) (m := 1) (by decide)
  refine ⟨hc.continuousOn, hc.continuousOn_derivWithin (uniqueDiffOn_Icc D.length) le_rfl, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, eq⟩ := slope_deriv D.length D.risk hx
  rw [eq]
  exact ⟨h₁, h₂⟩

private lemma contact_test (ha : 0 ≤ a) (hb : b ≤ L) (heq : EqOn u h (Icc a b))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ x in Icc 0 L, η x * φ x ∂μ) =
      ∫ x in Icc 0 L, (Λ - h x + d * slopeOn L (slopeOn L h) x) * φ x := by
  obtain ⟨Du, -, hw, ht⟩ := D.weak
  obtain ⟨pc, qc, hd⟩ := D.jet
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
  have su := hs.trans (Ioo_subset_Ioo ha hb)
  have dm : MemLp (deriv φ) 2 (volume.restrict (Ioo 0 L)) :=
    (hφ'.continuous.memLp_of_hasCompactSupport hc.deriv).restrict _
  have wφ := test_ibp D.length hφ.continuous.continuousOn hφ'.continuous.continuousOn
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
  have e := ht φ (deriv φ) ⟨(hφ.continuous.memLp_of_hasCompactSupport hc).restrict _,
    _, dm, wφ⟩ wφ dm hφ.continuous.continuousOn
  have w₁ := test_ibp D.length D.risk.continuousOn pc (fun x hx => (hd x hx).1)
  have w₂ := test_ibp D.length pc qc (fun x hx => (hd x hx).2)
  have dc := (tsupport_deriv_subset.trans su : tsupport (deriv φ) ⊆ Ioo 0 L)
  have eg {g : ℝ → ℝ} (s : tsupport g ⊆ Ioo a b) (x : ℝ) :
      u x * g x = h x * g x := by
    by_cases hx : x ∈ tsupport g
    · rw [heq (Ioo_subset_Icc_self (s hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have ep : (∫ x in Ioo 0 L, u x * deriv (deriv φ) x) =
      ∫ x in Ioo 0 L, h x * deriv (deriv φ) x :=
    integral_congr_ae (.of_forall
      (eg (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs))))
  rw [hw _ hφ' hc.deriv dc, w₁ _ hφ' hc.deriv dc, neg_inj, w₂ φ hφ hc su] at ep
  have em : (∫ x in Ioo 0 L, (Λ - u x) * φ x) = ∫ x in Ioo 0 L, (Λ - h x) * φ x := by
    exact integral_congr_ae (.of_forall fun x => by dsimp; rw [sub_mul, sub_mul, eg hs])
  rw [ep, em] at e
  simp_rw [add_mul, mul_assoc d]
  have ai := ((continuousOn_const (c := Λ) |>.sub D.risk.continuousOn).mul
    hφ.continuous.continuousOn).integrableOn_Icc (μ := volume)
  have bi := ((qc.mul hφ.continuous.continuousOn).const_mul d).integrableOn_Icc (μ := volume)
  rw [integral_add, integral_const_mul, integral_Icc_eq_integral_Ioo (μ := volume),
    integral_Icc_eq_integral_Ioo (μ := volume)]
  · linarith only [e]
  · exact ai
  · exact bi

private lemma density [IsFiniteMeasure μ] (ha : 0 ≤ a) (hb : b ≤ L)
    (heq : EqOn u h (Icc a b))
    (hr : ∀ x ∈ Ioo a b, -d * deriv (deriv h) x ≤ Λ - h x) :
    HasInfectionDensity a b Λ d h η μ := by
  let r (x : ℝ) := Λ - h x + d * slopeOn L (slopeOn L h) x
  have rc : ContinuousOn r (Icc 0 L) :=
    (continuousOn_const.sub D.risk.continuousOn).add (D.jet.2.1.const_mul d)
  let ρ (x : ℝ) := (Λ - h x + d * deriv (deriv h) x) / η x
  have sub : Ioo a b ⊆ Icc 0 L := (Ioo_subset_Ioo ha hb).trans Ioo_subset_Icc_self
  have eq (x : ℝ) (hx : x ∈ Ioo a b) : ρ x = r x / η x := by
    dsimp only [ρ, r]
    rw [(slope_deriv D.length D.risk (Ioo_subset_Ioo ha hb hx)).2.2]
  refine ⟨fun x hx => div_nonneg (by linarith [hr x hx]) (D.mortality x (sub hx)).le, ?_, ?_⟩
  · have hi := (rc.div D.rate (fun x hx => (D.mortality x hx).ne')).integrableOn_Icc
      (μ := volume)
    exact (hi.mono_set sub).congr_fun (fun x hx => (eq x hx).symm) measurableSet_Ioo
  · intro B hB hs
    have e := weighted_density (μ := μ.restrict (Icc 0 L)) (ν := volume.restrict (Icc 0 L))
      (r := r) rc.integrableOn_Icc D.rate.integrableOn_Icc
      (fun x hx => D.mortality x (sub hx)) (D.contact_test ha hb heq) B hB hs
    rw [Measure.restrict_restrict_of_subset (hs.trans sub),
      Measure.restrict_restrict_of_subset (hs.trans sub), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def] at e
    have hρ : (∫ x in B, ρ x) = (μ B).toReal := by
      rw [e]
      exact setIntegral_congr_fun hB (fun x hx => eq x (hs hx))
    exact (congrArg ENNReal.ofReal hρ).trans (ENNReal.ofReal_toReal (measure_ne_top μ B)) |>.symm

end LimitData

-- For a Neumann endpoint n, the two quantities below determine the
-- coefficient of the homogeneous solution and its matching condition.
private noncomputable def ratio (Λ d n : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (Λ - f x) / Real.cosh ((x - n) / Real.sqrt d)

private noncomputable def matching (L Λ d n : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  Real.sqrt d * slopeOn L f x * Real.cosh ((x - n) / Real.sqrt d) +
    (Λ - f x) * Real.sinh ((x - n) / Real.sqrt d)

private lemma matching_cont (hL : 0 < L) (hf : ContDiffOn ℝ 2 h (Icc 0 L))
    (Λ d n : ℝ) : ContinuousOn (matching L Λ d n h) (Icc 0 L) := by
  have hp : ContinuousOn (slopeOn L h) (Icc 0 L) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by decide)
  have hc := hf.continuousOn
  unfold matching
  fun_prop

private lemma matching_deriv (hL : 0 < L) (hd : 0 < d) (hf : ContDiffOn ℝ 2 h (Icc 0 L))
    (Λ n : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (matching L Λ d n h)
      ((d * deriv (deriv h) x + (Λ - h x)) * Real.cosh ((x - n) / Real.sqrt d) /
        Real.sqrt d) x := by
  obtain ⟨h₁, h₂, _⟩ := slope_deriv hL hf hx
  have ht := ((hasDerivAt_id' x).sub_const n).div_const (Real.sqrt d)
  convert ((h₂.const_mul (Real.sqrt d)).mul ht.cosh).add
    ((h₁.const_sub Λ).mul ht.sinh) using 1
  · rfl
  have hs := Real.sqrt_pos.mpr hd
  field_simp
  linear_combination -(deriv (deriv h) x * Real.cosh ((x - n) / Real.sqrt d)) *
    Real.sq_sqrt hd.le

private lemma ratio_deriv (hL : 0 < L) (hd : 0 < d) (hf : ContDiffOn ℝ 2 h (Icc 0 L))
    (Λ n : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (ratio Λ d n h)
      (-matching L Λ d n h x / (Real.sqrt d * Real.cosh ((x - n) / Real.sqrt d) ^ 2)) x := by
  have ht := ((hasDerivAt_id' x).sub_const n).div_const (Real.sqrt d)
  convert ((slope_deriv hL hf hx).1.const_sub Λ).div ht.cosh (Real.cosh_pos _).ne' using 1
  · rfl
  have hs := Real.sqrt_pos.mpr hd
  unfold matching
  field_simp
  ring

private lemma constant_on_habitat {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L))
    (h₀ : ∀ x ∈ Ioo 0 L, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ Icc 0 L)
    (hy : y ∈ Icc 0 L) : f x = f y := by
  have hm : ∀ z ∈ interior (Icc 0 L), HasDerivWithinAt f 0 (interior (Icc 0 L)) z := by
    rw [interior_Icc]
    exact fun z hz => (h₀ z hz).hasDerivWithinAt
  have h₁ := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc (f' := fun _ => 0)
    hm (fun _ _ => le_rfl)
  have h₂ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc (f' := fun _ => 0)
    hm (fun _ _ => le_rfl)
  rcases le_total x y with h | h
  · exact le_antisymm (h₁ hx hy h) (h₂ hx hy h)
  · exact le_antisymm (h₂ hy hx h) (h₁ hy hx h)

private noncomputable def wing (Λ d n e : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  Λ - ratio Λ d n h e * Real.cosh ((x - n) / Real.sqrt d)

private noncomputable def wingSlope (Λ d n e : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  -(ratio Λ d n h e * Real.sinh ((x - n) / Real.sqrt d) / Real.sqrt d)

private lemma wing_contact (Λ d n e : ℝ) (h : ℝ → ℝ) : wing Λ d n e h e = h e := by
  rw [wing, ratio, div_mul_cancel₀ _ (Real.cosh_pos _).ne', sub_sub_cancel]

private lemma wing_neumann (Λ d n e : ℝ) (h : ℝ → ℝ) : wingSlope Λ d n e h n = 0 := by
  simp [wingSlope]

private lemma wing_deriv (Λ d n e : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (wing Λ d n e h) (wingSlope Λ d n e h x) x := by
  have ht := ((hasDerivAt_id' x).sub_const n).div_const (Real.sqrt d)
  convert (ht.cosh.const_mul (ratio Λ d n h e)).const_sub Λ using 1
  · rfl
  unfold wingSlope
  ring

private lemma wing_second (hd : 0 < d) (Λ n e : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (wingSlope Λ d n e h) ((wing Λ d n e h x - Λ) / d) x := by
  have ht := ((hasDerivAt_id' x).sub_const n).div_const (Real.sqrt d)
  convert ((ht.sinh.const_mul (ratio Λ d n h e)).div_const (Real.sqrt d)).neg using 1
  · rfl
  have hs := Real.sqrt_pos.mpr hd
  unfold wing
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

private lemma wing_smooth (Λ d n e : ℝ) (h : ℝ → ℝ) :
    ContDiff ℝ 2 (wing Λ d n e h) := by
  unfold wing
  fun_prop

private lemma wing_profile {n e : ℝ} (hd : 0 < d) (heq : EqOn u (wing Λ d n e h) (Icc a b)) :
    IsSusceptibleProfile a b Λ d u := by
  refine ⟨(wing_smooth Λ d n e h).contDiffOn.congr (fun _ hx => heq hx), ?_⟩
  intro x hx
  have h₁ : EqOn (deriv u) (wingSlope Λ d n e h) (Ioo a b) := fun y hy =>
    ((heq.mono Ioo_subset_Icc_self).deriv isOpen_Ioo hy).trans (wing_deriv _ _ _ _ _ _).deriv
  rw [h₁.deriv isOpen_Ioo hx, (wing_second hd _ _ _ _ x).deriv, heq (Ioo_subset_Icc_self hx)]
  field_simp
  ring

private lemma boundary_unique {n e : ℝ} (hL : 0 < L) (hd : 0 < d) (hn : n ∈ Icc 0 L)
    (he : e ∈ Icc 0 L) (hu : IsBoundaryProfile L Λ d e n h u) :
    EqOn u (wing Λ d n e h) (Icc 0 L) := by
  obtain ⟨⟨hc, ho⟩, -, hz, heq⟩ := hu
  have hw (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt (matching L Λ d n u) 0 x := by
    have eq : d * deriv (deriv u) x + (Λ - u x) = 0 := by linarith [ho x hx]
    simpa only [eq, zero_mul, zero_div] using matching_deriv hL hd hc Λ n hx
  have hm (x : ℝ) (hx : x ∈ Ioo 0 L) : HasDerivAt (ratio Λ d n u) 0 x := by
    have eq := constant_on_habitat (matching_cont hL hc Λ d n) hw (Ioo_subset_Icc_self hx) hn
    have hnz : matching L Λ d n u n = 0 := by simp [matching, slopeOn, hz]
    simpa only [eq, hnz, neg_zero, zero_div] using ratio_deriv hL hd hc Λ n hx
  have rc : ContinuousOn (ratio Λ d n u) (Icc 0 L) :=
    (continuousOn_const.sub hc.continuousOn).div (by fun_prop) (fun _ _ => (Real.cosh_pos _).ne')
  intro x hx
  have e₁ := constant_on_habitat rc hm hx he
  unfold wing ratio at *
  rw [heq, div_eq_iff (Real.cosh_pos _).ne'] at e₁
  linarith only [e₁]

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

include D

private lemma atom [IsFiniteMeasure μ] {e : ℝ} (he : e ∈ Icc 0 L)
    (hs : ∀ x ∈ Icc 0 L, x ≠ e → u x < h x) :
    0 < (Λ * L - ∫ x in Ioo 0 L, u x) / η e ∧
    μ {e} = ENNReal.ofReal ((Λ * L - ∫ x in Ioo 0 L, u x) / η e) := by
  obtain ⟨Du, -, -, ht⟩ := D.weak
  have hw : IsWeakDeriv1D L (fun _ => 1) (fun _ => 0) :=
    test_ibp D.length continuousOn_const continuousOn_const (fun x _ => hasDerivAt_const x 1)
  have eq := ht (fun _ => 1) (fun _ => 0) ⟨memLp_const _, _, memLp_const _, hw⟩ hw
    (memLp_const _) continuousOn_const
  simp only [mul_one, mul_zero, integral_zero] at eq
  have ea : Icc 0 L =ᵐ[μ] ({e} : Set ℝ) := by
    rw [ae_eq_set, sdiff_eq_empty.mpr (singleton_subset_iff.mpr he), measure_empty]
    refine ⟨measure_mono_null ?_ D.contact, rfl⟩
    intro x hx
    exact ⟨hx.1, (hs x hx.1 hx.2).ne⟩
  have em : (∫ x in Icc 0 L, η x ∂μ) = (μ {e}).toReal * η e := by
    rw [setIntegral_congr_set ea, setIntegral_congr_fun (measurableSet_singleton e)
      (g := fun _ => η e) (by simp [EqOn]), setIntegral_const, measureReal_def, smul_eq_mul]
  have hi : IntegrableOn u (Ioo 0 L) := D.cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha : (∫ x in Ioo 0 L, Λ - u x) = Λ * L - ∫ x in Ioo 0 L, u x := by
    rw [integral_sub (integrable_const Λ) hi, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left D.length.le, smul_eq_mul, mul_comm]
  have hp : 0 < ∫ x in Ioo 0 L, Λ - u x := by
    have hpos (x : ℝ) (hx : x ∈ Icc 0 L) := sub_pos.mpr ((D.obstacle x hx).trans_lt (D.below x hx))
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le D.length.le]
    exact intervalIntegral.integral_pos D.length (continuousOn_const.sub D.cont)
      (fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le) ⟨e, he, hpos e he⟩
  rw [ha] at hp
  rw [em, ha] at eq
  refine ⟨div_pos hp (D.mortality e he), ?_⟩
  rw [show Λ * L - (∫ x in Ioo 0 L, u x) = (μ {e}).toReal * η e by linarith only [eq],
    mul_div_cancel_right₀ _ (D.mortality e he).ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]

end LimitData

private lemma matching_scale {x : ℝ} (hx : h x < Λ) (L d n : ℝ) :
    matching L Λ d n h x =
      (Real.tanh ((x - n) / Real.sqrt d) - -(Real.sqrt d * slopeOn L h x) / (Λ - h x)) *
        ((Λ - h x) * Real.cosh ((x - n) / Real.sqrt d)) := by
  have := sub_pos.mpr hx
  rw [matching, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

private lemma matching_slope {n x : ℝ} (hd : 0 < d) (he : matching L Λ d n h x = 0) :
    wingSlope Λ d n x h x = slopeOn L h x := by
  have := Real.sqrt_pos.mpr hd
  unfold wingSlope ratio
  unfold matching at he
  field_simp
  linarith only [he]

private lemma root {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hc : ContinuousOn f (Icc 0 L)) (hm : StrictMonoOn f (Icc 0 L))
    (hl : f a < 0) (hr : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 ∧ ∀ y ∈ Ioo a b, f y = 0 → y = x := by
  have sub := Icc_subset_Icc ha hb
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab.le (hc.mono sub) ⟨hl.le, hr.le⟩
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, he, fun y hy ey =>
    hm.injOn (sub (Ioo_subset_Icc_self hy)) (sub hx) (ey.trans he.symm)⟩
  · rintro rfl; exact hl.ne he
  · rintro rfl; exact hr.ne he.symm

private lemma wing_lt {x n e : ℝ} (h : ℝ → ℝ) (Λ d : ℝ)
    (he : ratio Λ d n h x < ratio Λ d n h e) : wing Λ d n e h x < h x := by
  rw [ratio, div_lt_iff₀ (Real.cosh_pos _)] at he
  unfold wing
  linarith only [he]

private lemma wing_pos {x n e : ℝ} (he : 0 < h e) (hb : h e < Λ) (d : ℝ)
    (hx : |x - n| ≤ |e - n|) : 0 < wing Λ d n e h x := by
  have ht : Real.cosh ((x - n) / Real.sqrt d) ≤ Real.cosh ((e - n) / Real.sqrt d) := by
    rw [Real.cosh_le_cosh, abs_div, abs_div]
    exact div_le_div_of_nonneg_right hx (abs_nonneg _)
  have hp : 0 ≤ ratio Λ d n h e := div_nonneg (sub_nonneg.mpr hb.le) (Real.cosh_pos _).le
  refine he.trans_le ?_
  calc
    h e = wing Λ d n e h e := (wing_contact _ _ _ _ _).symm
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left ht hp) _

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

include D

private lemma curvature (hm : MonotoneOn (slopeOn L h) (Icc 0 L))
    {x : ℝ} (hx : x ∈ Ioo 0 L) : 0 ≤ deriv (deriv h) x := by
  rw [← (slope_deriv D.length D.risk hx).2.2]
  exact hm.derivWithin_nonneg

private lemma increasing (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) (n : ℝ) :
    StrictMonoOn (matching L Λ d n h) (Icc 0 L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (matching_cont D.length D.risk _ _ _)
  rw [interior_Icc]
  intro x hx
  rw [(matching_deriv D.length D.diffusion D.risk Λ n hx).deriv]
  exact div_pos (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg D.diffusion.le (D.curvature hm hx))
    (sub_pos.mpr (D.below x (Ioo_subset_Icc_self hx)))) (Real.cosh_pos _))
    (Real.sqrt_pos.mpr D.diffusion)

private lemma left_iff {x : ℝ} (hx : x ∈ Icc 0 L) :
    LeftBoundaryEquation L Λ d x h ↔ matching L Λ d 0 h x = 0 := by
  rw [matching_scale (D.below x hx), sub_zero, mul_eq_zero, sub_eq_zero,
    or_iff_left (mul_pos (sub_pos.mpr (D.below x hx)) (Real.cosh_pos _)).ne']
  rfl

private lemma right_iff {x : ℝ} (hx : x ∈ Icc 0 L) :
    RightBoundaryEquation L Λ d x h ↔ matching L Λ d L h x = 0 := by
  rw [matching_scale (D.below x hx), mul_eq_zero, sub_eq_zero,
    or_iff_left (mul_pos (sub_pos.mpr (D.below x hx)) (Real.cosh_pos _)).ne']
  rfl

private lemma left_root (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) {t : ℝ}
    (ht : 0 < t) (htL : t ≤ L) (hd : h t < h 0) (hp : 0 < matching L Λ d 0 h t) :
    ∃ a : ℝ, (0 < a ∧ a < t) ∧ LeftBoundaryEquation L Λ d a h ∧
      ∀ x : ℝ, 0 < x → x < t → LeftBoundaryEquation L Λ d x h → x = a := by
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) htL
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope h (slopeOn L h) ht
    (D.risk.continuousOn.mono sub) (fun _ hy => (D.jet.2.2 _ (Ioo_subset_Ioo le_rfl htL hy)).1)
  have hs : slopeOn L h 0 < 0 := (hm (left_mem_Icc.mpr D.length.le)
    (sub (Ioo_subset_Icc_self hx)) hx.1.le).trans_lt
    (he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hd) (sub_pos.mpr ht)))
  have h₀ : matching L Λ d 0 h 0 < 0 := by
    simpa [matching] using mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr D.diffusion) hs
  obtain ⟨a, ha, eq, uniq⟩ := root le_rfl ht htL (matching_cont D.length D.risk _ _ _)
    (D.increasing hm 0) h₀ hp
  exact ⟨a, ha, (D.left_iff (sub (Ioo_subset_Icc_self ha))).mpr eq,
    fun y hy hyt e => uniq y ⟨hy, hyt⟩ ((D.left_iff ⟨hy.le, hyt.le.trans htL⟩).mp e)⟩

private lemma right_root (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) {t : ℝ}
    (ht : 0 ≤ t) (htL : t < L) (hd : h t < h L) (hp : matching L Λ d L h t < 0) :
    ∃ b : ℝ, (t < b ∧ b < L) ∧ RightBoundaryEquation L Λ d b h ∧
      ∀ x : ℝ, t < x → x < L → RightBoundaryEquation L Λ d x h → x = b := by
  have sub := Icc_subset_Icc ht (le_refl L)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope h (slopeOn L h) htL
    (D.risk.continuousOn.mono sub) (fun _ hy => (D.jet.2.2 _ (Ioo_subset_Ioo ht le_rfl hy)).1)
  have hs : 0 < slopeOn L h L := lt_of_lt_of_le
    (he.symm ▸ div_pos (sub_pos.mpr hd) (sub_pos.mpr htL) : 0 < slopeOn L h x)
    (hm (sub (Ioo_subset_Icc_self hx)) (right_mem_Icc.mpr D.length.le) hx.2.le)
  have h₀ : 0 < matching L Λ d L h L := by
    simpa [matching] using mul_pos (Real.sqrt_pos.mpr D.diffusion) hs
  obtain ⟨b, hb, eq, uniq⟩ := root ht htL le_rfl (matching_cont D.length D.risk _ _ _)
    (D.increasing hm L) hp h₀
  exact ⟨b, hb, (D.right_iff (sub (Ioo_subset_Icc_self hb))).mpr eq,
    fun y hy hyL e => uniq y ⟨hy, hyL⟩ ((D.right_iff ⟨ht.trans hy.le, hyL.le⟩).mp e)⟩

private lemma left_gap (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) (ha : a ≤ L)
    (he : matching L Λ d 0 h a ≤ 0) {x : ℝ} (hx : x ∈ Ico 0 a) :
    wing Λ d 0 a h x < h x := by
  have sub := Icc_subset_Icc hx.1 ha
  have hc : ContinuousOn (ratio Λ d 0 h) (Icc x a) :=
    (continuousOn_const.sub (D.risk.continuousOn.mono sub)).div (by fun_prop)
      (fun _ _ => (Real.cosh_pos _).ne')
  apply wing_lt
  suffices hs : StrictMonoOn (ratio Λ d 0 h) (Icc x a) from
    hs (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  rw [interior_Icc]
  intro y hy
  rw [(ratio_deriv D.length D.diffusion D.risk Λ 0 (Ioo_subset_Ioo hx.1 ha hy)).deriv]
  have hn := D.increasing hm 0 (sub (Ioo_subset_Icc_self hy)) ⟨hx.1.trans hx.2.le, ha⟩ hy.2
  exact div_pos (neg_pos.mpr (hn.trans_le he))
    (mul_pos (Real.sqrt_pos.mpr D.diffusion) (sq_pos_of_pos (Real.cosh_pos _)))

private lemma right_gap (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) (hb : 0 ≤ b)
    (he : 0 ≤ matching L Λ d L h b) {x : ℝ} (hx : x ∈ Ioc b L) :
    wing Λ d L b h x < h x := by
  have sub := Icc_subset_Icc hb hx.2
  have hc : ContinuousOn (ratio Λ d L h) (Icc b x) :=
    (continuousOn_const.sub (D.risk.continuousOn.mono sub)).div (by fun_prop)
      (fun _ _ => (Real.cosh_pos _).ne')
  apply wing_lt
  suffices hs : StrictAntiOn (ratio Λ d L h) (Icc b x) from
    hs (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
  rw [interior_Icc]
  intro y hy
  rw [(ratio_deriv D.length D.diffusion D.risk Λ L (Ioo_subset_Ioo hb hx.2 hy)).deriv]
  have hn := D.increasing hm L ⟨hb, hx.1.le.trans hx.2⟩ (sub (Ioo_subset_Icc_self hy)) hy.1
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (he.trans_lt hn))
    (mul_pos (Real.sqrt_pos.mpr D.diffusion) (sq_pos_of_pos (Real.cosh_pos _)))

end LimitData

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

include D

private lemma contact_gain (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hr : ∀ x ∈ Ioo a b, -d * deriv (deriv h) x ≤ Λ - h x) :
    Gain (D.flux a (h a) (slopeOn L h a)) (D.flux b (h b) (slopeOn L h b))
      (EqOn u h (Icc a b)) := by
  have sub := Icc_subset_Icc ha hb
  obtain ⟨pc, qc, hd⟩ := D.jet
  refine D.compare ha hab hb (D.risk.continuousOn.mono sub) (pc.mono sub) (qc.mono sub)
    (fun x hx => (hd x (Ioo_subset_Ioo ha hb hx)).1)
    (fun x hx => (hd x (Ioo_subset_Ioo ha hb hx)).2)
    (fun x hx => ⟨(D.positive x (sub (Ioo_subset_Icc_self hx))).le, le_rfl⟩) ?_
  intro x hx
  rw [(slope_deriv D.length D.risk (Ioo_subset_Ioo ha hb hx)).2.2]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hr x hx])
    (sub_nonpos.mpr (D.obstacle x (sub (Ioo_subset_Icc_self hx))))

private lemma wing_gain {n e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hbound : ∀ x ∈ Ioo a b, 0 ≤ wing Λ d n e h x ∧ wing Λ d n e h x ≤ h x) :
    Gain (D.flux a (wing Λ d n e h a) (wingSlope Λ d n e h a))
      (D.flux b (wing Λ d n e h b) (wingSlope Λ d n e h b))
      (EqOn u (wing Λ d n e h) (Icc a b)) := by
  have hc := (wing_smooth Λ d n e h).continuous.continuousOn (s := Icc a b)
  have pc : ContinuousOn (wingSlope Λ d n e h) (Icc a b) :=
    fun x _ => (wing_second D.diffusion Λ n e h x).continuousAt.continuousWithinAt
  refine D.compare (q := fun x => (wing Λ d n e h x - Λ) / d) ha hab hb hc pc
    ((hc.sub continuousOn_const).div_const d) (fun x _ => wing_deriv _ _ _ _ _ x)
    (fun x _ => wing_second D.diffusion _ _ _ _ x) hbound ?_
  intro x _
  rw [mul_div_cancel₀ _ D.diffusion.ne', add_sub_cancel, sub_self, zero_mul]

private lemma left_gain (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) (ha : 0 < a)
    (hb : a ≤ L) (he : matching L Λ d 0 h a ≤ 0) :
    Gain (D.flux 0 (wing Λ d 0 a h 0) 0) (D.flux a (h a) (wingSlope Λ d 0 a h a))
      (EqOn u (wing Λ d 0 a h) (Icc 0 a)) := by
  have ha' : a ∈ Icc 0 L := ⟨ha.le, hb⟩
  have g := D.wing_gain (n := 0) (e := a) le_rfl ha hb (fun x hx =>
    ⟨(wing_pos (D.positive a ha') (D.below a ha') d (by
      simpa only [sub_zero, abs_of_pos hx.1, abs_of_pos ha] using hx.2.le)).le,
      (D.left_gap hm hb he (Ioo_subset_Ico_self hx)).le⟩)
  rwa [wing_neumann, wing_contact] at g

private lemma right_gain (hm : MonotoneOn (slopeOn L h) (Icc 0 L)) (ha : 0 ≤ b)
    (hb : b < L) (he : 0 ≤ matching L Λ d L h b) :
    Gain (D.flux b (h b) (wingSlope Λ d L b h b)) (D.flux L (wing Λ d L b h L) 0)
      (EqOn u (wing Λ d L b h) (Icc b L)) := by
  have hb' : b ∈ Icc 0 L := ⟨ha, hb.le⟩
  have g := D.wing_gain (n := L) (e := b) ha hb le_rfl (fun x hx =>
    ⟨(wing_pos (D.positive b hb') (D.below b hb') d (by
      rw [abs_of_neg (sub_neg.mpr hx.2), abs_of_neg (sub_neg.mpr hb)]
      linarith [hx.1])).le, (D.right_gap hm ha he (Ioo_subset_Ioc_self hx)).le⟩)
  rwa [wing_contact, wing_neumann] at g

omit D in
private lemma gain_refl {p : ℕ → ℝ} {x : ℝ} {P : Prop} : Gain p p (x < x → P) := by
  refine ⟨fun _ => 0, 0, tendsto_const_nhds, le_rfl, fun _ hx => hx.false.elim, ?_⟩
  intro n
  rw [sub_self]

private lemma contact_profile [IsFiniteMeasure μ] (hm : MonotoneOn (slopeOn L h) (Icc 0 L))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (hl : (a = 0 ∧ u 0 = h 0) ∨ (0 < a ∧ LeftBoundaryEquation L Λ d a h))
    (hr : (b = L ∧ u L = h L) ∨ (b < L ∧ RightBoundaryEquation L Λ d b h)) :
    HasContactIntervalProfile L Λ d a b h η u μ := by
  have hineq (x : ℝ) (hx : x ∈ Ioo a b) : -d * deriv (deriv h) x ≤ Λ - h x := by
    have hx' := Ioo_subset_Ioo ha hb hx
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.diffusion.le)
      (D.curvature hm hx')).trans (sub_nonneg.mpr (D.below x (Ioo_subset_Icc_self hx')).le)
  have hg := D.contact_gain ha hab hb hineq
  have l : ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧
      Gain p (D.flux a (h a) (slopeOn L h a))
        (0 < a → EqOn u (wing Λ d 0 a h) (Icc 0 a)) := by
    rcases hl with ⟨rfl, e⟩ | ⟨ht, eq⟩
    · refine ⟨D.flux 0 (h 0) (slopeOn L h 0), ?_, gain_refl⟩
      simpa only [e, sub_self, mul_zero] using
        D.endpoint (left_mem_Icc.mpr D.length.le) D.left (h 0) (slopeOn L h 0)
    · have m := (D.left_iff ⟨ha, hab.le.trans hb⟩).mp eq
      obtain ⟨f, z, hf, hz, hP, hq⟩ := D.left_gain hm ht (hab.le.trans hb) m.le
      rw [matching_slope D.diffusion m] at hq
      refine ⟨D.flux 0 (wing Λ d 0 a h 0) 0, ?_, f, z, hf, hz, fun e _ => hP e, hq⟩
      simpa using D.endpoint (left_mem_Icc.mpr D.length.le) D.left (wing Λ d 0 a h 0) 0
  have r : ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧
      Gain (D.flux b (h b) (slopeOn L h b)) p
        (b < L → EqOn u (wing Λ d L b h) (Icc b L)) := by
    rcases hr with ⟨rfl, e⟩ | ⟨ht, eq⟩
    · refine ⟨D.flux b (h b) (slopeOn b h b), ?_, gain_refl⟩
      simpa only [e, sub_self, mul_zero] using
        D.endpoint (right_mem_Icc.mpr D.length.le) D.right (h b) (slopeOn b h b)
    · have m := (D.right_iff ⟨ha.trans hab.le, hb⟩).mp eq
      obtain ⟨f, z, hf, hz, hP, hq⟩ := D.right_gain hm (ha.trans hab.le) ht m.ge
      rw [matching_slope D.diffusion m] at hq
      refine ⟨D.flux L (wing Λ d L b h L) 0, ?_, f, z, hf, hz, fun e _ => hP e, hq⟩
      simpa using D.endpoint (right_mem_Icc.mpr D.length.le) D.right (wing Λ d L b h L) 0
  obtain ⟨_, lt, lg⟩ := l
  obtain ⟨_, rt, rg⟩ := r
  obtain ⟨⟨el, em⟩, er⟩ := ((lg.trans hg).trans rg).close lt rt le_rfl
  have hs (x : ℝ) (hx : x ∈ Ico 0 a ∪ Ioc b L) : u x < h x := by
    rcases hx with hx | hx
    · have ht := hx.1.trans_lt hx.2
      have eq := hl.resolve_left (fun t => ht.ne t.1.symm)
      rw [el ht (Ico_subset_Icc_self hx)]
      exact D.left_gap hm (hab.le.trans hb) ((D.left_iff ⟨ha, hab.le.trans hb⟩).mp eq.2).le hx
    · have ht := hx.1.trans_le hx.2
      have eq := hr.resolve_left (fun t => ht.ne t.1)
      rw [er ht (Ioc_subset_Icc_self hx)]
      exact D.right_gap hm (ha.trans hab.le) ((D.right_iff ⟨ha.trans hab.le, hb⟩).mp eq.2).ge hx
  refine ⟨em, D.density ha hb em hineq, hs, measure_mono_null ?_ D.contact, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, (hs x hx).ne⟩
    rcases hx with hx | hx
    · exact ⟨hx.1, hx.2.le.trans (hab.le.trans hb)⟩
    · exact ⟨(ha.trans hab.le).trans hx.1.le, hx.2⟩
  · intro ht
    refine ⟨wing_profile D.diffusion (el ht), ?_⟩
    have eq : u =ᶠ[𝓝[Icc 0 L] 0] wing Λ d 0 a h := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht)] with x hx hxa
      exact el ht ⟨hx.1, le_of_lt hxa⟩
    exact (((wing_deriv Λ d 0 a h 0).hasDerivWithinAt.congr_of_eventuallyEq eq
      (el ht (left_mem_Icc.mpr ht.le))).derivWithin
        (uniqueDiffOn_Icc D.length 0 (left_mem_Icc.mpr D.length.le))).trans
      (wing_neumann _ _ _ _ _)
  · intro ht
    refine ⟨wing_profile D.diffusion (er ht), ?_⟩
    have eq : u =ᶠ[𝓝[Icc 0 L] L] wing Λ d L b h := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with x hx hxb
      exact er ht ⟨le_of_lt hxb, hx.2⟩
    exact (((wing_deriv Λ d L b h L).hasDerivWithinAt.congr_of_eventuallyEq eq
      (er ht (right_mem_Icc.mpr ht.le))).derivWithin
        (uniqueDiffOn_Icc D.length L (right_mem_Icc.mpr D.length.le))).trans
      (wing_neumann _ _ _ _ _)

end LimitData

namespace LimitData

variable (D : LimitData L Λ d h η u μ)

include D

private lemma at_boundary {e n : ℝ} (he : e ∈ Icc 0 L) (hn : n ∈ Icc 0 L)
    (hdist : ∀ x ∈ Icc 0 L, |x - n| ≤ |e - n|)
    (eq : EqOn u (wing Λ d n e h) (Icc 0 L)) :
    IsBoundaryProfile L Λ d e n h u ∧
    (∀ v : ℝ → ℝ, IsBoundaryProfile L Λ d e n h v → EqOn v u (Icc 0 L)) := by
  refine ⟨⟨wing_profile D.diffusion eq, ?_, ?_, (eq he).trans (wing_contact _ _ _ _ _)⟩,
    fun v hv => (boundary_unique D.length D.diffusion hn he hv).trans eq.symm⟩
  · intro x hx
    rw [eq hx]
    exact wing_pos (D.positive e he) (D.below e he) d (hdist x hx)
  · have h₁ := (wing_deriv Λ d n e h n).hasDerivWithinAt (s := Icc 0 L)
    rw [wing_neumann] at h₁
    exact (h₁.congr (fun _ hx => eq hx) (eq hn)).derivWithin (uniqueDiffOn_Icc D.length n hn)

private lemma stationary {x : ℝ} (hx : x ∈ Ioo 0 L) (hmin : IsMinOn h (Icc 0 L) x) :
    slopeOn L h x = 0 :=
  (hmin.isLocalMin (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero (D.jet.2.2 x hx).1

private lemma interior_contact [IsFiniteMeasure μ] {l r : ℝ} (hl : 0 < l) (hm : l ≤ r)
    (hr : r < L) (hl₀ : h l < h 0) (hrL : h r < h L)
    (hml : IsMinOn h (Icc 0 L) l) (hmr : IsMinOn h (Icc 0 L) r)
    (mono : MonotoneOn (slopeOn L h) (Icc 0 L)) :
    ∃ a b : ℝ, (0 < a ∧ a < l ∧ r < b ∧ b < L) ∧
      LeftBoundaryEquation L Λ d a h ∧ RightBoundaryEquation L Λ d b h ∧
      (∀ x : ℝ, 0 < x → x < l → LeftBoundaryEquation L Λ d x h → x = a) ∧
      (∀ x : ℝ, r < x → x < L → RightBoundaryEquation L Λ d x h → x = b) ∧
      HasContactIntervalProfile L Λ d a b h η u μ := by
  have h₁ : l ∈ Ioo 0 L := ⟨hl, hm.trans_lt hr⟩
  have h₂ : r ∈ Ioo 0 L := ⟨hl.trans_le hm, hr⟩
  have sq := Real.sqrt_pos.mpr D.diffusion
  have ml : 0 < matching L Λ d 0 h l := by
    rw [matching, D.stationary h₁ hml, mul_zero, zero_mul, zero_add, sub_zero]
    exact mul_pos (sub_pos.mpr (D.below _ (Ioo_subset_Icc_self h₁)))
      (Real.sinh_pos_iff.mpr (div_pos hl sq))
  have mr : matching L Λ d L h r < 0 := by
    rw [matching, D.stationary h₂ hmr, mul_zero, zero_mul, zero_add]
    apply mul_neg_of_pos_of_neg (sub_pos.mpr (D.below _ (Ioo_subset_Icc_self h₂)))
    simpa only [Real.sinh_zero] using Real.sinh_lt_sinh.mpr
      (div_neg_of_neg_of_pos (sub_neg.mpr hr) sq)
  obtain ⟨a, ha, eq₁, uq₁⟩ := D.left_root mono hl h₁.2.le hl₀ ml
  obtain ⟨b, hb, eq₂, uq₂⟩ := D.right_root mono h₂.1.le hr hrL mr
  exact ⟨a, b, ⟨ha.1, ha.2, hb.1, hb.2⟩, eq₁, eq₂, uq₁, uq₂,
    D.contact_profile mono ha.1.le ((ha.2.trans_le hm).trans hb.1) hb.2.le
      (.inr ⟨ha.1, eq₁⟩) (.inr ⟨hb.2, eq₂⟩)⟩

end LimitData

private lemma plateau_mono {p : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hb : b < L)
    (hl : MonotoneOn p (Icc 0 a)) (hr : MonotoneOn p (Icc b L))
    (hz : ∀ x ∈ Icc a b, p x = 0) : MonotoneOn p (Icc 0 L) := by
  have ea := hz a (left_mem_Icc.mpr hab.le)
  have eb := hz b (right_mem_Icc.mpr hab.le)
  intro x hx y hy hxy
  by_cases h₁ : y ≤ a
  · exact hl ⟨hx.1, hxy.trans h₁⟩ ⟨hy.1, h₁⟩ hxy
  by_cases h₂ : b ≤ x
  · exact hr ⟨h₂, hx.2⟩ ⟨h₂.trans hxy, hy.2⟩ hxy
  apply le_trans (b := 0)
  · rcases le_total x a with h | h
    · exact (hl ⟨hx.1, h⟩ (right_mem_Icc.mpr ha.le) h).trans_eq ea
    · exact (hz x ⟨h, le_of_not_ge h₂⟩).le
  · rcases le_total b y with h | h
    · exact eb.symm.trans_le (hr (left_mem_Icc.mpr hb.le) ⟨h, hy.2⟩ h)
    · exact (hz y ⟨le_of_not_ge h₁, h⟩).ge

/-- **Explicit infection profiles of the SIS model with recruitment.**
For the endemic-equilibrium subsequential limits in
`SISRecruitmentFreeBoundaryWanted.exists_freeBoundary_limit`, assume the risk
function is `C²` and constant recruitment exceeds it on the habitat.

Write `h'` for the derivative of `h` within `[0, L]` and `Θ` for the
high-risk set. The seven conclusions are:
* (i) if `-dS * h'' ≤ Λ - h` on `(0, L)`, `0 ≤ h' 0` and `h' L ≤ 0`, then `Ŝ = h`
  on `[0, L]` and `μ` has the infection density on `(0, L)`;
* (ii) if `h'` is nondecreasing on `[0, L]` and `Θ = {τ₀}` with `0 < τ₀ < L`, then
  the two boundary equations have unique roots `0 < τ₁ < τ₀ < τ₂ < L`, and the
  profile is a contact-interval profile on `[τ₁, τ₂]`;
* (iii) if `h'` is nondecreasing, `Θ = {L}` and
  `tanh (L / √dS) ≤ -(√dS * h' L) / (Λ - h L)`, then `Ŝ` is the unique boundary
  profile with contact at `L` and Neumann condition at `0`, `μ [0, L) = 0`, and
  `μ {L} = (Λ * L - ∫ Ŝ) / η L > 0`;
* (iv) if `h'` is nondecreasing, `Θ = {L}` and
  `-(√dS * h' L) / (Λ - h L) < tanh (L / √dS)`, then the left boundary equation has
  a unique root `τ₁ ∈ (0, L)`, and the profile is a contact-interval profile on
  `[τ₁, L]`;
* (v) if `h'` is nondecreasing, `Θ = {0}` and
  `tanh (L / √dS) ≤ (√dS * h' 0) / (Λ - h 0)`, then `Ŝ` is the unique boundary
  profile with contact at `0` and Neumann condition at `L`, `μ (0, L] = 0`, and
  `μ {0} = (Λ * L - ∫ Ŝ) / η 0 > 0`;
* (vi) if `h'` is nondecreasing, `Θ = {0}` and
  `(√dS * h' 0) / (Λ - h 0) < tanh (L / √dS)`, then the right boundary equation has
  a unique root `τ₂ ∈ (0, L)`, and the profile is a contact-interval profile on
  `[0, τ₂]`;
* (vii) if `Θ = [ϱ₁, ϱ₂]` with `0 < ϱ₁ < ϱ₂ < L` and `h'` nondecreasing on
  `[0, ϱ₁]` and on `[ϱ₂, L]`, then the boundary equations have unique roots
  `τ₁ ∈ (0, ϱ₁)` and `τ₂ ∈ (ϱ₂, L)`, and the profile is a contact-interval profile
  on `[τ₁, τ₂]`. Boundary uniqueness concerns the displayed equations;
profile uniqueness means equality on the habitat, since functions are
represented on all of `ℝ`.

The hypotheses retain the prerequisite's finite measure, weak equation,
convergence, contact support, positive infection mass, and obstacle bounds.
Density statements apply to Borel subsets of open contact intervals.
Endpoint derivatives use `derivWithin` on the closed habitat, as in the
prerequisite.

Source: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, Novel spatial profiles of
some diffusive SIS epidemic models, J. Math. Biol. 87, 81 (2023),
https://doi.org/10.1007/s00285-023-02013-4; preprint arXiv:2301.01012v1, under the title
"Novel Spatial Profiles of Population Distribution of Two Diffusive SIS Epidemic Models with
Mass Action Infection Mechanism and Small Movement Rate for the Infected Individuals".
Journal version: Theorem 2.3 (i)-(iii), equations (2.9)-(2.21) (equations (2.15)-(2.27) in the
arXiv preprint). The interior singleton notation in the source is interpreted as a density
according to the weak formulation of Theorem 2.2. -/
public theorem explicit_infection_profiles
    (L Λ dS : ℝ) (hL : 0 < L) (hΛ : 0 < Λ) (hdS : 0 < dS)
    (β γ η : ℝ → ℝ)
    (hβpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < γ x)
    (hηpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < η x)
    (hβhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r β (Set.Icc (0 : ℝ) L))
    (hγhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r γ (Set.Icc (0 : ℝ) L))
    (hηhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r η (Set.Icc (0 : ℝ) L))
    (hΛh : ∀ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x < Λ)
    (hC2 : ContDiffOn ℝ 2 (riskFunction β γ η) (Set.Icc (0 : ℝ) L))
    (hmin : ℝ)
    (hxmin : ∃ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x = hmin)
    (hmin_le : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ riskFunction β γ η x)
    (dI : ℕ → ℝ) (S I : ℕ → ℝ → ℝ)
    (hdIpos : ∀ n, 0 < dI n) (hdIlim : Tendsto dI atTop (𝓝 0))
    (hEE : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (Ŝ : ℝ → ℝ) (μ : Measure ℝ)
    (hμfinite : IsFiniteMeasure μ)
    (hμsupport : μ ((Set.Icc (0 : ℝ) L)ᶜ) = 0)
    (hW12 : MemW12 L Ŝ)
    (hweak : IsWeakFreeBoundarySolution L dS Λ Ŝ η μ)
    (hSlim : TendstoUniformlyOn (fun n => S (φ n)) Ŝ atTop (Set.Icc (0 : ℝ) L))
    (hIlim : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc (0 : ℝ) L) →
      Tendsto (fun n => ∫ x in Set.Ioo (0 : ℝ) L, I (φ n) x * ζ x) atTop
        (𝓝 (∫ x in Set.Icc (0 : ℝ) L, ζ x ∂μ)))
    (hμcontact : μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x ≠ riskFunction β γ η x} = 0)
    (hμpos : 0 < μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x = riskFunction β γ η x})
    (hScont : ContinuousOn Ŝ (Set.Icc (0 : ℝ) L))
    (hSbounds : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ Ŝ x ∧ Ŝ x ≤ riskFunction β γ η x)
    (hhighRisk : highRiskSet β γ η L hmin ⊆ {x | Ŝ x = riskFunction β γ η x})
    (hgap : ∀ x1 x2 : ℝ, x1 ∈ highRiskSet β γ η L hmin →
      x2 ∈ highRiskSet β γ η L hmin → x1 < x2 →
      (Set.Ioo x1 x2 ∩ highRiskSet β γ η L hmin = ∅) →
      ∀ x ∈ Set.Ioo x1 x2, hmin < Ŝ x) :
    let h := riskFunction β γ η
    let h' := derivWithin h (Set.Icc (0 : ℝ) L)
    (∀ (hineq : ∀ x ∈ Set.Ioo (0 : ℝ) L,
        -dS * deriv (deriv h) x ≤ Λ - h x)
      (hleft : 0 ≤ h' 0) (hright : h' L ≤ 0),
      Set.EqOn Ŝ h (Set.Icc (0 : ℝ) L) ∧ HasInfectionDensity 0 L Λ dS h η μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L)) (τ₀ : ℝ)
      (hΘ : highRiskSet β γ η L hmin = {τ₀}) (hτ₀ : τ₀ ∈ Set.Ioo (0 : ℝ) L),
      ∃ τ₁ τ₂ : ℝ, (0 < τ₁ ∧ τ₁ < τ₀ ∧ τ₀ < τ₂ ∧ τ₂ < L) ∧
        LeftBoundaryEquation L Λ dS τ₁ h ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ a : ℝ, 0 < a → a < τ₀ → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        (∀ b : ℝ, τ₀ < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS τ₁ τ₂ h η Ŝ μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {L})
      (hthreshold : Real.tanh (L / Real.sqrt dS) ≤
        -(Real.sqrt dS * h' L) / (Λ - h L)),
      IsBoundaryProfile L Λ dS L 0 h Ŝ ∧
        (∀ u : ℝ → ℝ, IsBoundaryProfile L Λ dS L 0 h u →
          Set.EqOn u Ŝ (Set.Icc (0 : ℝ) L)) ∧
        μ (Set.Ico (0 : ℝ) L) = 0 ∧
        0 < (Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η L ∧
        μ {L} = ENNReal.ofReal ((Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η L)) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {L})
      (hthreshold : -(Real.sqrt dS * h' L) / (Λ - h L) <
        Real.tanh (L / Real.sqrt dS)),
      ∃ τ₁ : ℝ, (0 < τ₁ ∧ τ₁ < L) ∧ LeftBoundaryEquation L Λ dS τ₁ h ∧
        (∀ a : ℝ, 0 < a → a < L → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        HasContactIntervalProfile L Λ dS τ₁ L h η Ŝ μ) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {0})
      (hthreshold : Real.tanh (L / Real.sqrt dS) ≤
        (Real.sqrt dS * h' 0) / (Λ - h 0)),
      IsBoundaryProfile L Λ dS 0 L h Ŝ ∧
        (∀ u : ℝ → ℝ, IsBoundaryProfile L Λ dS 0 L h u →
          Set.EqOn u Ŝ (Set.Icc (0 : ℝ) L)) ∧
        μ (Set.Ioc (0 : ℝ) L) = 0 ∧
        0 < (Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η 0 ∧
        μ {0} = ENNReal.ofReal ((Λ * L - ∫ x in Set.Ioo (0 : ℝ) L, Ŝ x) / η 0)) ∧
    (∀ (hmono : MonotoneOn h' (Set.Icc (0 : ℝ) L))
      (hΘ : highRiskSet β γ η L hmin = {0})
      (hthreshold : (Real.sqrt dS * h' 0) / (Λ - h 0) <
        Real.tanh (L / Real.sqrt dS)),
      ∃ τ₂ : ℝ, (0 < τ₂ ∧ τ₂ < L) ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ b : ℝ, 0 < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS 0 τ₂ h η Ŝ μ) ∧
    (∀ (ϱ₁ ϱ₂ : ℝ) (hϱ : 0 < ϱ₁ ∧ ϱ₁ < ϱ₂ ∧ ϱ₂ < L)
      (hΘ : highRiskSet β γ η L hmin = Set.Icc ϱ₁ ϱ₂)
      (hleftMono : MonotoneOn h' (Set.Icc (0 : ℝ) ϱ₁))
      (hrightMono : MonotoneOn h' (Set.Icc ϱ₂ L)),
      ∃ τ₁ τ₂ : ℝ, (0 < τ₁ ∧ τ₁ < ϱ₁ ∧ ϱ₂ < τ₂ ∧ τ₂ < L) ∧
        LeftBoundaryEquation L Λ dS τ₁ h ∧ RightBoundaryEquation L Λ dS τ₂ h ∧
        (∀ a : ℝ, 0 < a → a < ϱ₁ → LeftBoundaryEquation L Λ dS a h → a = τ₁) ∧
        (∀ b : ℝ, ϱ₂ < b → b < L → RightBoundaryEquation L Λ dS b h → b = τ₂) ∧
        HasContactIntervalProfile L Λ dS τ₁ τ₂ h η Ŝ μ) := by
  intro h h'
  obtain ⟨_, _, rb, hβ⟩ := hβhold
  obtain ⟨_, _, re, hη⟩ := hηhold
  have D : LimitData L Λ dS h η Ŝ μ := {
    length := hL
    diffusion := hdS
    risk := hC2
    positive := fun x hx => div_pos (add_pos (hγpos x hx) (hηpos x hx)) (hβpos x hx)
    below := hΛh
    rate := hη.continuousOn re
    mortality := hηpos
    cont := hScont
    obstacle := fun x hx => (hSbounds x hx).2
    contact := hμcontact
    weak := hweak
    β := β
    trans := hβ.continuousOn rb
    transPos := hβpos
    S := fun n => S (φ n)
    I := fun n => I (φ n)
    smooth := fun n => (hEE (φ n)).1
    infected := fun n => (hEE (φ n)).2.1.continuousOn
    ipos := fun n x hx => ((hEE (φ n)).2.2.2.2.2.2.2.2 x hx).2
    left := fun n => (hEE (φ n)).2.2.1
    right := fun n => (hEE (φ n)).2.2.2.1
    ode := by
      intro n x hx
      have hs := (hEE (φ n)).2.2.2.2.2.2.1 x hx
      have e : β x * h x = γ x + η x := mul_div_cancel₀ _ (hβpos _ (Ioo_subset_Icc_self hx)).ne'
      linarith only [hs, congrArg (fun z => I (φ n) x * z) e]
    uniform := hSlim
    measures := fun ζ hc => by
      simp_rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      exact hIlim ζ hc
  }
  let Θ := highRiskSet β γ η L hmin
  have h₀ : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have h₁ : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  have low {x : ℝ} (hx : x ∈ Θ) : IsMinOn h (Icc 0 L) x :=
    fun y hy => hx.2.trans_le (hmin_le y hy)
  have drop {x y : ℝ} (hx : x ∈ Θ) (hy : y ∈ Icc 0 L) (hn : y ∉ Θ) : h x < h y :=
    hx.2.trans_lt ((hmin_le y hy).lt_of_ne (fun e => hn ⟨hy, e.symm⟩))
  have hh₀ := sub_pos.mpr (D.below _ h₀)
  have hh₁ := sub_pos.mpr (D.below _ h₁)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hi hl hr
    have g := D.contact_gain le_rfl hL le_rfl hi
    have eq := g.close (D.endpoint h₀ D.left _ _) (D.endpoint h₁ D.right _ _) (by
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdS.le (sub_nonneg.mpr hr))
        (sub_nonpos.mpr (D.obstacle _ h₁))).trans
          (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hdS.le
            (sub_nonpos.mpr hl)) (sub_nonpos.mpr (D.obstacle _ h₀))))
    exact ⟨eq, D.density le_rfl le_rfl eq hi⟩
  · intro hm t hΘ ht
    have ht' : t ∈ Θ := by rw [show Θ = {t} from hΘ]; exact mem_singleton t
    exact D.interior_contact ht.1 le_rfl ht.2
      (drop ht' h₀ (by rw [show Θ = {t} from hΘ]; exact ht.1.ne))
      (drop ht' h₁ (by rw [show Θ = {t} from hΘ]; exact ht.2.ne')) (low ht') (low ht') hm
  · intro hm hΘ ht
    have hl : Ŝ L = h L := hhighRisk (by rw [hΘ]; exact mem_singleton L)
    have hs : matching L Λ dS 0 h L ≤ 0 := by
      rw [matching_scale (D.below _ h₁), sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
        (mul_pos hh₁ (Real.cosh_pos _)).le
    have eq := (D.left_gain hm hL le_rfl hs).close (D.endpoint h₀ D.left _ _)
      (D.endpoint h₁ D.right _ _) (by simp [hl])
    have gap (x : ℝ) (hx : x ∈ Ico 0 L) : Ŝ x < h x :=
      (eq (Ico_subset_Icc_self hx)).trans_lt (D.left_gap hm le_rfl hs hx)
    obtain ⟨hp, hu⟩ := D.at_boundary h₁ h₀ (fun x hx => by
      simpa only [sub_zero, abs_of_nonneg hx.1, abs_of_pos hL] using hx.2) eq
    refine ⟨hp, hu, measure_mono_null ?_ D.contact,
      D.atom h₁ (fun x hx ne => gap x ⟨hx.1, hx.2.lt_of_ne ne⟩)⟩
    exact fun x hx => ⟨Ico_subset_Icc_self hx, (gap x hx).ne⟩
  · intro hm hΘ ht
    have hl : L ∈ Θ := by rw [show Θ = {L} from hΘ]; exact mem_singleton L
    have hs : 0 < matching L Λ dS 0 h L := by
      rw [matching_scale (D.below _ h₁), sub_zero]
      exact mul_pos (sub_pos.mpr ht) (mul_pos hh₁ (Real.cosh_pos _))
    obtain ⟨x, hx, he, hu⟩ := D.left_root hm hL le_rfl
      (drop hl h₀ (by rw [show Θ = {L} from hΘ]; exact hL.ne)) hs
    exact ⟨x, hx, he, hu, D.contact_profile hm hx.1.le hx.2 le_rfl
      (.inr ⟨hx.1, he⟩) (.inl ⟨rfl, hhighRisk hl⟩)⟩
  · intro hm hΘ ht
    have hz : Ŝ 0 = h 0 := hhighRisk (by rw [hΘ]; exact mem_singleton 0)
    have hs : 0 ≤ matching L Λ dS L h 0 := by
      rw [matching_scale (D.below _ h₀), zero_sub, neg_div, Real.tanh_neg, neg_div]
      exact mul_nonneg (sub_nonneg.mpr (neg_le_neg ht)) (mul_pos hh₀ (Real.cosh_pos _)).le
    have eq := (D.right_gain hm le_rfl hL hs).close (D.endpoint h₀ D.left _ _)
      (D.endpoint h₁ D.right _ _) (by simp [hz])
    have gap (x : ℝ) (hx : x ∈ Ioc 0 L) : Ŝ x < h x :=
      (eq (Ioc_subset_Icc_self hx)).trans_lt (D.right_gap hm le_rfl hs hx)
    obtain ⟨hp, hu⟩ := D.at_boundary h₀ h₁ (fun x hx => by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_neg (sub_neg.mpr hL)]
      linarith [hx.1]) eq
    refine ⟨hp, hu, measure_mono_null ?_ D.contact,
      D.atom h₀ (fun x hx ne => gap x ⟨hx.1.lt_of_ne ne.symm, hx.2⟩)⟩
    exact fun x hx => ⟨Ioc_subset_Icc_self hx, (gap x hx).ne⟩
  · intro hm hΘ ht
    have hz : (0 : ℝ) ∈ Θ := by rw [show Θ = {0} from hΘ]; exact mem_singleton 0
    have hs : matching L Λ dS L h 0 < 0 := by
      rw [matching_scale (D.below _ h₀), zero_sub, neg_div, Real.tanh_neg, neg_div]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg ht)) (mul_pos hh₀ (Real.cosh_pos _))
    obtain ⟨x, hx, he, hu⟩ := D.right_root hm le_rfl hL
      (drop hz h₁ (by rw [show Θ = {0} from hΘ]; exact hL.ne')) hs
    exact ⟨x, hx, he, hu, D.contact_profile hm le_rfl hx.1 hx.2.le
      (.inl ⟨rfl, hhighRisk hz⟩) (.inr ⟨hx.2, he⟩)⟩
  · rintro l r ⟨hl, hlr, hr⟩ hΘ hm₁ hm₂
    have eq : Θ = Icc l r := hΘ
    have he : l ∈ Θ := eq.symm ▸ left_mem_Icc.mpr hlr.le
    have hf : r ∈ Θ := eq.symm ▸ right_mem_Icc.mpr hlr.le
    have hm := plateau_mono hl hlr hr hm₁ hm₂ (by
      intro x hx
      exact D.stationary ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩ (low (eq.symm ▸ hx)))
    exact D.interior_contact hl hlr.le hr (drop he h₀ (by rw [eq]; exact fun hx => hl.not_ge hx.1))
      (drop hf h₁ (by rw [eq]; exact fun hx => hr.not_ge hx.2)) (low he) (low hf) hm

end WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted
