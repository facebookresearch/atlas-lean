/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Input-to-state stability and smooth Lyapunov functions

`WantedExt.Physics.input_to_state_stable_iff_iss_lyapunov` characterizes input-to-state
stability of a continuously differentiable vector field vanishing at the origin. The forward
implication constructs a smooth Lyapunov function by averaging worst-case trajectory bounds
and summing the resulting functions on annuli. The reverse implication uses the Lyapunov
estimate to bound solutions and continue them globally. The implication and dissipation
bounds are equivalent for the same Lyapunov function.
-/

@[expose] public section

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Interval

namespace WantedExt.Physics

noncomputable section

/-- Comparison function of class `K`: continuous and strictly increasing on `[0, ∞)` with
`α 0 = 0`, mapping `[0, ∞)` into itself. -/
public def IsClassK (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ici 0) ∧ StrictMonoOn α (Ici 0) ∧ α 0 = 0 ∧ ∀ r ∈ Ici 0, 0 ≤ α r

/-- Comparison function of class `K∞`: class `K` with `α r → ∞` as `r → ∞`. -/
public def IsClassKInf (α : ℝ → ℝ) : Prop :=
  IsClassK α ∧ Tendsto α atTop atTop

/-- Comparison function of class `KL`: `β (·, t)` is class `K` for each fixed `t ≥ 0`, and for
each fixed `r ≥ 0`, `β r t` is nonincreasing in `t` and tends to `0` as `t → ∞`. -/
public def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici 0, IsClassK (fun r => β r t)) ∧
  (∀ r ∈ Ici 0, Tendsto (fun t => β r t) atTop (nhds 0)) ∧
  (∀ r ∈ Ici 0, AntitoneOn (fun t => β r t) (Ici 0))

/-- Carathéodory solution of `ẋ = f (x, d)` on `[0, ∞)` from `x0`: `x` is continuous on
`[0, ∞)` with `x 0 = x0`, the map `s ↦ f (x s, d s)` is integrable on every `(0, T]`, `x`
satisfies the integral equation `x t = x0 + ∫ s in 0..t, f (x s, d s)` for all `t ≥ 0`, and
the ODE holds almost everywhere. The integral equation rules out singular (Cantor-type)
fake solutions that satisfy the ODE only almost everywhere. -/
public def IsCaratheodorySolution {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x0 : EuclideanSpace ℝ (Fin n)) (d : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x0 ∧ ContinuousOn x (Ici 0) ∧
  (∀ T ∈ Ici (0 : ℝ), IntegrableOn (fun s => f (x s, d s)) (Ioc 0 T) volume) ∧
  (∀ t ∈ Ici (0 : ℝ), x t = x0 + ∫ s in (0 : ℝ)..t, f (x s, d s)) ∧
  (∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt x (f (x t, d t)) t)

/-- Input-to-state stability of `ẋ = f (x, d)` with `L∞` disturbances on `[0, ∞)`: there are
`β ∈ KL` and `γ ∈ K` such that for every initial state and every essentially bounded
measurable disturbance, a global Carathéodory solution exists and every such solution
satisfies `‖x t‖ ≤ β ‖x0‖ t + γ ‖d‖∞` for all `t ≥ 0`, where `‖d‖∞` is the essential
supremum on `[0, ∞)`. -/
public def IsInputToStateStable {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ β γ, IsClassKL β ∧ IsClassK γ ∧
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ d : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp d ⊤ (volume.restrict (Ici 0)) →
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x) ∧
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodorySolution f x0 d x →
        ∀ t ∈ Ici 0,
          ‖x t‖ ≤ β ‖x0‖ t + γ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal

/-- Smooth ISS-Lyapunov function (implication form): `V` is `C^∞` and nonnegative, sandwiched
between two `K∞` functions of `‖x‖`, with `⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖` whenever
`‖x‖ ≥ χ ‖d‖`. -/
public def IsISSLyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 χ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK χ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, χ ‖d‖ ≤ ‖x‖ → ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖

/-- Smooth ISS-Lyapunov function (dissipation form): as in `IsISSLyapunov`, but with
`⟪∇V x, f (x, d)⟫ ≤ -α3 ‖x‖ + σ ‖d‖` for all `x` and `d`. -/
public def IsISSLyapunovDiss {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x, 0 ≤ V x) ∧
  ∃ α1 α2 α3 σ : ℝ → ℝ,
    IsClassKInf α1 ∧ IsClassKInf α2 ∧ IsClassKInf α3 ∧ IsClassK σ ∧
    (∀ x, α1 ‖x‖ ≤ V x ∧ V x ≤ α2 ‖x‖) ∧
    ∀ x d, ⟪gradient V x, f (x, d)⟫_ℝ ≤ -α3 ‖x‖ + σ ‖d‖

private theorem exists_radial_gain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {g : E → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) :
    ∃ k, IsClassK k ∧ ∀ z, g z ≤ k ‖z‖ := by
  let M (r : ℝ) := sSup ((fun z : E => g (r • z)) '' Metric.closedBall 0 1)
  have hc : Continuous M := (isCompact_closedBall (0 : E) 1).continuous_sSup
    (hg.comp (continuous_fst.smul continuous_snd))
  have hM {r : ℝ} (hr : 0 ≤ r) : M r = sSup (g '' Metric.closedBall 0 r) := by
    rw [← smul_unitClosedBall_of_nonneg hr, ← Set.image_smul, image_image]
  have hmono : MonotoneOn M (Ici 0) := by
    intro a ha b hb hab
    rw [hM ha, hM hb]
    exact csSup_le_csSup ((isCompact_closedBall _ _).bddAbove_image hg.continuousOn)
      ((Metric.nonempty_closedBall.mpr ha).image g)
      (image_mono (Metric.closedBall_subset_closedBall hab))
  have hzero : M 0 = 0 := by simp [hM le_rfl, hg0]
  refine ⟨fun r => r + M r, ⟨continuous_id.continuousOn.add hc.continuousOn, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    exact add_lt_add_of_lt_of_le hab (hmono ha hb hab.le)
  · simp [hzero]
  · intro r hr
    exact add_nonneg hr (hzero ▸ hmono (le_refl 0) hr hr)
  · intro z
    have hz : g z ≤ M ‖z‖ := by
      rw [hM (norm_nonneg z)]
      exact le_csSup ((isCompact_closedBall _ _).bddAbove_image hg.continuousOn)
        (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr le_rfl))
    exact hz.trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem classKInf_inverse {a : ℝ → ℝ} (ha : IsClassKInf a) :
    ∃ b, IsClassK b ∧ ∀ y ≥ 0, a (b y) = y := by
  let A (x : NNReal) : NNReal := ⟨a x, ha.1.2.2.2 _ x.2⟩
  have hm : StrictMono A := fun x y hxy => ha.1.2.1 x.2 y.2 hxy
  have hs : Function.Surjective A := by
    intro y
    obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp ha.2 (y : ℝ)
    have hR0 : 0 ≤ max 0 R := le_max_left _ _
    obtain ⟨x, hx, hax⟩ := intermediate_value_Icc hR0
      (ha.1.1.mono Icc_subset_Ici_self)
      (show (y : ℝ) ∈ Icc (a 0) (a (max 0 R)) from
        ⟨ha.1.2.2.1.le.trans y.coe_nonneg, hR _ (le_max_right _ _)⟩)
    exact ⟨⟨x, hx.1⟩, Subtype.ext hax⟩
  let e := hm.orderIsoOfSurjective A hs
  let b (y : ℝ) : ℝ := e.symm y.toNNReal
  have hb {y : ℝ} (hy : 0 ≤ y) : a (b y) = y := by
    exact (congrArg NNReal.toReal (e.apply_symm_apply y.toNNReal)).trans
      (Real.coe_toNNReal _ hy)
  refine ⟨b, ⟨?_, ?_, ?_, fun y _ => (e.symm y.toNNReal).2⟩, fun _ hy => hb hy⟩
  · exact (NNReal.continuous_coe.comp
      (e.symm.continuous.comp continuous_real_toNNReal)).continuousOn
  · intro x hx y hy hxy
    apply e.symm.strictMono
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg hx).2 hxy
  · exact ha.1.2.1.injOn (e.symm (0 : ℝ).toNNReal).2 (by simp) ((hb le_rfl).trans ha.1.2.2.1.symm)

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
  EuclideanSpace ℝ (Fin n)}

/-- The implication and dissipation estimates are equivalent for a fixed ISS-Lyapunov function. -/
private theorem isISSLyapunov_iff_diss (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : IsISSLyapunov f V ↔ IsISSLyapunovDiss f V := by
  constructor
  · rintro ⟨hV, hpos, a₁, a₂, a, χ, h₁, h₂, ha, hχ, hbounds, hdec⟩
    let g (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      ⟪gradient V z.1, f z⟫_ℝ + a ‖z.1‖
    have hgV : Continuous (gradient V) :=
      (toDual ℝ _).symm.continuous.comp (hV.continuous_fderiv (by simp))
    have hga : Continuous (fun x : EuclideanSpace ℝ (Fin n) => a ‖x‖) :=
      ha.1.1.comp_continuous continuous_norm (fun x => norm_nonneg x)
    have hg : Continuous g := ((hgV.comp continuous_fst).inner hf.continuous).add
      (hga.comp continuous_fst)
    have hg0 : g 0 = 0 := by
      change ⟪gradient V 0, f (0, 0)⟫_ℝ + a ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0
      simp [hf0, ha.1.2.2.1]
    obtain ⟨k, hk, hkBound⟩ := exists_radial_gain hg hg0
    let R (r : ℝ) := χ r + r
    have hR {r : ℝ} (hr : 0 ≤ r) : 0 ≤ R r := add_nonneg (hχ.2.2.2 _ hr) hr
    have hσ : IsClassK (fun r => k (R r)) := by
      refine ⟨hk.1.comp (hχ.1.add continuous_id.continuousOn) (fun _ hr => hR hr), ?_, ?_, ?_⟩
      · intro r hr s hs hrs
        exact hk.2.1 (hR hr) (hR hs) (add_lt_add (hχ.2.1 hr hs hrs) hrs)
      · simp [R, hχ.2.2.1, hk.2.2.1]
      · exact fun _ hr => hk.2.2.2 _ (hR hr)
    refine ⟨hV, hpos, a₁, a₂, a, _, h₁, h₂, ha, hσ, hbounds, ?_⟩
    intro x d
    by_cases h : χ ‖d‖ ≤ ‖x‖
    · exact (hdec x d h).trans (le_add_of_nonneg_right (hσ.2.2.2 _ (norm_nonneg d)))
    · have hxd : ‖(x, d)‖ ≤ R ‖d‖ := max_le
          ((le_of_not_ge h).trans (le_add_of_nonneg_right (norm_nonneg d)))
          (le_add_of_nonneg_left (hχ.2.2.2 _ (norm_nonneg d)))
      have hgBound := (hkBound (x, d)).trans
        (hk.2.1.monotoneOn (norm_nonneg _) (hR (norm_nonneg d)) hxd)
      dsimp [g] at hgBound
      linarith
  · rintro ⟨hV, hpos, a₁, a₂, a, σ, h₁, h₂, ha, hσ, hbounds, hdis⟩
    obtain ⟨b, hb, hab⟩ := classKInf_inverse ha
    have hhalf : IsClassKInf (fun r => a r / 2) :=
      ⟨⟨ha.1.1.div_const 2, fun _ hx _ hy hxy => by
          simpa using div_lt_div_of_pos_right (ha.1.2.1 hx hy hxy) zero_lt_two,
        by simp [ha.1.2.2.1], fun _ hr => div_nonneg (ha.1.2.2.2 _ hr) zero_le_two⟩,
        ha.2.atTop_div_const zero_lt_two⟩
    have h2σ {r : ℝ} (hr : 0 ≤ r) : 0 ≤ 2 * σ r := mul_nonneg zero_le_two (hσ.2.2.2 _ hr)
    have hχ : IsClassK (fun r => b (2 * σ r)) := by
      refine ⟨hb.1.comp (continuousOn_const.mul hσ.1) (fun _ hr => h2σ hr), ?_, ?_, ?_⟩
      · intro r hr s hs hrs
        exact hb.2.1 (h2σ hr) (h2σ hs) (mul_lt_mul_of_pos_left (hσ.2.1 hr hs hrs) zero_lt_two)
      · simp [hσ.2.2.1, hb.2.2.1]
      · exact fun _ hr => hb.2.2.2 _ (h2σ hr)
    refine ⟨hV, hpos, a₁, a₂, _, _, h₁, h₂, hhalf, hχ, hbounds, ?_⟩
    intro x d hx
    have h := ha.1.2.1.monotoneOn (hχ.2.2.2 _ (norm_nonneg d)) (norm_nonneg x) hx
    dsimp only at h ⊢
    rw [hab _ (h2σ (norm_nonneg d))] at h
    linarith [hdis x d]

private theorem classK_comp {a b : ℝ → ℝ} (ha : IsClassK a) (hb : IsClassK b) :
    IsClassK (fun r => a (b r)) :=
  ⟨ha.1.comp hb.1 hb.2.2.2,
    fun _ hr _ hs hrs => ha.2.1 (hb.2.2.2 _ hr) (hb.2.2.2 _ hs) (hb.2.1 hr hs hrs),
    by simp [ha.2.2.1, hb.2.2.1], fun _ hr => ha.2.2.2 _ (hb.2.2.2 _ hr)⟩

private theorem classKL_comp_left {a : ℝ → ℝ} {B : ℝ → ℝ → ℝ} (ha : IsClassK a)
    (hB : IsClassKL B) : IsClassKL (fun r t => a (B r t)) := by
  refine ⟨fun t ht => classK_comp ha (hB.1 t ht), ?_, ?_⟩
  · intro r hr
    rw [← ha.2.2.1]
    apply (ha.1 (x := 0) le_rfl).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hB.2.1 r hr, (eventually_ge_atTop 0).mono fun t ht => (hB.1 t ht).2.2.2 r hr⟩
  · intro r hr s hs t ht hst
    exact ha.2.1.monotoneOn ((hB.1 t ht).2.2.2 r hr) ((hB.1 s hs).2.2.2 r hr)
      (hB.2.2 r hr hs ht hst)

private def scaledRadius (r t : ℝ) := r / max 1 t

private theorem scaledRadius_classKL : IsClassKL scaledRadius := by
  have hpos (t : ℝ) : 0 < max 1 t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    exact ⟨continuous_id.continuousOn.div_const _, fun _ _ _ _ h => div_lt_div_of_pos_right h
      (hpos t), zero_div _, fun r hr => div_nonneg hr (hpos t).le⟩
  · intro r _
    exact (tendsto_atTop_mono (fun t => le_max_right 1 t) tendsto_id).const_div_atTop r
  · intro r hr s _ t _ hst
    exact div_le_div_of_nonneg_left hr (hpos s) (max_le_max_left 1 hst)

private theorem comparisonRadius_classKL {b a : ℝ → ℝ} (hb : IsClassK b) (ha : IsClassK a) :
    IsClassKL (fun r t => scaledRadius r t + b (scaledRadius (a r) t)) := by
  have h : IsClassKL (fun r t => scaledRadius (a r) t) :=
    ⟨fun t ht => classK_comp (scaledRadius_classKL.1 t ht) ha,
      fun r hr => scaledRadius_classKL.2.1 _ (ha.2.2.2 _ hr),
      fun r hr => scaledRadius_classKL.2.2 _ (ha.2.2.2 _ hr)⟩
  have h' := classKL_comp_left hb h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hc, hm, hz, hp⟩ := scaledRadius_classKL.1 t ht
    obtain ⟨hc', hm', hz', hp'⟩ := h'.1 t ht
    exact ⟨hc.add hc', fun x hx y hy hxy => add_lt_add (hm hx hy hxy) (hm' hx hy hxy),
      by dsimp only at hz hz' ⊢; rw [hz, hz', add_zero],
      fun r hr => add_nonneg (hp r hr) (hp' r hr)⟩
  · intro r hr
    simpa only [add_zero] using (scaledRadius_classKL.2.1 r hr).add (h'.2.1 r hr)
  · intro r hr s hs t ht hst
    exact add_le_add (scaledRadius_classKL.2.2 r hr hs ht hst) (h'.2.2 r hr hs ht hst)

private theorem energy_le_of_decay {y : ℝ → ℝ} {t q c : ℝ} (ht : 0 ≤ t)
    (hy : AbsolutelyContinuousOnInterval y 0 t) (hc : 0 ≤ c) (hinit : y 0 - t * c ≤ q)
    (hdec : ∀ᵐ s ∂volume, s ∈ Ioo 0 t → q < y s → deriv y s ≤ -c) : y t ≤ q := by
  have drop (u : ℝ) (hu : u ∈ Icc 0 t) (h : ∀ s ∈ Ioo u t, q < y s) :
      y t - y u ≤ -((t - u) * c) := by
    have hac := hy.mono (c := u) (d := t) (by
      rw [uIcc_of_le hu.2, uIcc_of_le ht]
      exact Icc_subset_Icc_left hu.1)
    rw [← hac.integral_deriv_eq_sub]
    have hm := intervalIntegral.integral_mono_ae_restrict hu.2 hac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := -c)) (by
        rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hdec] with s hs hsu
        exact hs ⟨hu.1.trans_lt hsu.1, hsu.2⟩ (h s hsu))
    simpa [intervalIntegral.integral_const] using hm
  let S := Icc 0 t ∩ y ⁻¹' Iic q
  by_cases hS : S.Nonempty
  · have hcompact : IsCompact S := by
      apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
      exact (hy.continuousOn.mono (by rw [uIcc_of_le ht])).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    obtain ⟨u, ⟨hu, huq⟩, hlast⟩ := hcompact.exists_isGreatest hS
    have hd := drop u hu fun s hs => lt_of_not_ge fun h => hs.1.not_ge
      (hlast (show s ∈ S from ⟨⟨hu.1.trans hs.1.le, hs.2.le⟩, h⟩))
    have hv : y u ≤ q := huq
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) hc]
  · have hd := drop 0 ⟨le_rfl, ht⟩ fun s hs => lt_of_not_ge fun h =>
      hS ⟨s, ⟨hs.1.le, hs.2.le⟩, h⟩
    linarith

private theorem solution_energy_ac {V : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hV : ContDiff ℝ ∞ V) {x₀ d x} (hx : IsCaratheodorySolution f x₀ d x)
    (hd : MemLp d ⊤ (volume.restrict (Ici 0))) {t : ℝ} (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval (V ∘ x) 0 t := by
  let D := lpNorm d ⊤ (volume.restrict (Ici 0))
  let S := x '' Icc 0 t
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn (hx.2.1.mono Icc_subset_Ici_self)
  obtain ⟨L, hL⟩ := (hV.of_le (show 1 ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hS
  apply hL.comp_absolutelyContinuousOnInterval (by
    rw [uIcc_of_le ht]
    exact mapsTo_image _ _)
  obtain ⟨M, hM⟩ := (hS.prod (isCompact_closedBall 0 D)).bddAbove_image hf.norm.continuousOn
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal M)
  rw [uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  let F := fun s => f (x s, d s)
  have hi (w : ℝ) (hw : 0 ≤ w) : IntervalIntegrable F volume 0 w :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).2 (hx.2.2.1 w hw)
  have hb : ‖∫ s in v..u, F s‖ ≤ M * |u - v| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [ae_restrict_iff' measurableSet_Ici |>.mp (ae_le_lpNorm_exponent_top hd)]
      with s hs hsuv
    have hst := uIcc_subset_Icc hv hu (uIoc_subset_uIcc hsuv)
    exact hM (mem_image_of_mem _ ⟨mem_image_of_mem _ hst, mem_closedBall_zero_iff.mpr (hs hst.1)⟩)
  rw [dist_eq_norm, hx.2.2.2.1 u hu.1, hx.2.2.2.1 v hv.1, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hi u hu.1) (hi v hv.1), Real.dist_eq]
  exact hb.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

/-- An implication-form ISS-Lyapunov function gives a uniform transient bound and an input gain
for every global Carathéodory solution under an essentially bounded disturbance. -/
private theorem issLyapunov_solution_estimate (hf : Continuous f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsISSLyapunov f V) :
    ∃ β γ, IsClassKL β ∧ IsClassK γ ∧ ∀ x₀ d, MemLp d ⊤ (volume.restrict (Ici 0)) →
      ∀ x, IsCaratheodorySolution f x₀ d x → ∀ t ∈ Ici 0,
        ‖x t‖ ≤ β ‖x₀‖ t + γ (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal := by
  obtain ⟨hs, _, a₁, a₂, a, χ, h₁, h₂, ha, hχ, hb, hdec⟩ := hV
  obtain ⟨b₁, hb₁, hinv₁⟩ := classKInf_inverse h₁
  obtain ⟨b, hb', hinv⟩ := classKInf_inverse ha
  let B r t := scaledRadius r t + b (scaledRadius (a₂ r) t)
  have hB : IsClassKL B := comparisonRadius_classKL hb' h₂.1
  have hK := classK_comp hb₁ h₂.1
  refine ⟨fun r t => b₁ (a₂ (B r t)), fun r => b₁ (a₂ (χ r)),
    classKL_comp_left (a := fun v => b₁ (a₂ v)) hK hB,
    classK_comp (a := fun v => b₁ (a₂ v)) hK hχ, ?_⟩
  intro x₀ d hd x hx t ht
  let D := (eLpNorm d ⊤ (volume.restrict (Ici 0))).toReal
  let Q := max (B ‖x₀‖ t) (χ D)
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hχD := hχ.2.2.2 _ hD
  have hBx := (hB.1 t ht).2.2.2 _ (norm_nonneg x₀)
  have hQ : 0 ≤ Q := hBx.trans (le_max_left _ _)
  have hac := solution_energy_ac hf hs hx hd ht
  have hinit : (V ∘ x) 0 - t * a Q ≤ a₂ Q := by
    rw [Function.comp_apply, hx.1]
    by_cases ht1 : t ≤ 1
    · have hB' : ‖x₀‖ ≤ B ‖x₀‖ t := by
        simp only [B, scaledRadius, max_eq_left ht1, div_one]
        exact le_add_of_nonneg_right (hb'.2.2.2 _ (h₂.1.2.2.2 _ (norm_nonneg _)))
      exact (sub_le_self _ (mul_nonneg ht (ha.1.2.2.2 _ hQ))).trans
        ((hb x₀).2.trans (h₂.1.2.1.monotoneOn (norm_nonneg _) hQ (hB'.trans (le_max_left _ _))))
    · have ht' := lt_of_not_ge ht1
      have hdiv : 0 ≤ a₂ ‖x₀‖ / t := div_nonneg (h₂.1.2.2.2 _ (norm_nonneg _)) ht
      have hlow : b (a₂ ‖x₀‖ / t) ≤ Q := by
        apply le_trans _ (le_max_left _ _)
        simp only [B, scaledRadius, max_eq_right ht'.le]
        exact le_add_of_nonneg_left (div_nonneg (norm_nonneg _) ht)
      have h := ha.1.2.1.monotoneOn (hb'.2.2.2 _ hdiv) hQ hlow
      rw [hinv _ hdiv, div_le_iff₀ (zero_lt_one.trans ht')] at h
      nlinarith [(hb x₀).2, h₂.1.2.2.2 _ hQ]
  have hbound : V (x t) ≤ a₂ Q := by
    apply energy_le_of_decay ht hac (ha.1.2.2.2 _ hQ) hinit
    have hder := (ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2.2
    have hnorm := (ae_restrict_iff' measurableSet_Ici).mp (ae_le_lpNorm_exponent_top hd)
    filter_upwards [hder, hnorm] with s hxs hd' hst hgt
    have hQx : Q ≤ ‖x s‖ := by
      apply le_of_not_gt
      intro h
      exact hgt.not_ge ((hb _).2.trans (h₂.1.2.1.monotoneOn (norm_nonneg _) hQ h.le))
    have hch := ((hχ.2.1.monotoneOn (norm_nonneg _) hD (hd' hst.1.le)).trans
      (le_max_right _ _)).trans hQx
    have h := (hdec _ _ hch).trans
      (neg_le_neg (ha.1.2.1.monotoneOn hQ (norm_nonneg _) hQx))
    rw [inner_gradient_left] at h
    rw [((hs.differentiable (by simp) (x s)).hasFDerivAt.comp_hasDerivAt s (hxs hst.1.le)).deriv]
    exact h
  have hxle : ‖x t‖ ≤ b₁ (a₂ Q) := by
    apply (h₁.1.2.1.le_iff_le (norm_nonneg _) (hb₁.2.2.2 _ (h₂.1.2.2.2 _ hQ))).mp
    rw [hinv₁ _ (h₂.1.2.2.2 _ hQ)]
    exact (hb _).1.trans hbound
  apply hxle.trans
  dsimp only
  change b₁ (a₂ Q) ≤ b₁ (a₂ (B ‖x₀‖ t)) + b₁ (a₂ (χ D))
  rcases le_total (B ‖x₀‖ t) (χ D) with h | h
  · rw [show Q = χ D from max_eq_right h]
    exact le_add_of_nonneg_left (hK.2.2.2 _ hBx)
  · rw [show Q = B ‖x₀‖ t from max_eq_left h]
    exact le_add_of_nonneg_right (hK.2.2.2 _ hχD)

private theorem weighted_integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {c t K : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (h : ∀ s ∈ Ioc 0 t, ‖F s‖ ≤ K * Real.exp (c * s)) :
    ‖Real.exp (-(c * t)) • ∫ s in (0 : ℝ)..t, F s‖ ≤ K / c := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht (.of_forall h)
    (g := fun s => K * Real.exp (c * s)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc.ne',
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul] at hi
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
  apply hi.trans
  calc K * (c⁻¹ * (Real.exp (c * t) - 1)) ≤ K * (c⁻¹ * Real.exp (c * t)) := by gcongr; linarith
       _ = Real.exp (c * t) * (K / c) := by ring

open scoped BoundedContinuousFunction in
private theorem bounded_field_solution (hf : Continuous f) {L : NNReal} (hL : LipschitzWith L f)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin n))
    {d : ℝ → EuclideanSpace ℝ (Fin m)} (hd : MemLp d ⊤ (volume.restrict (Ici 0))) :
    ∃ x, IsCaratheodorySolution f x₀ d x := by
  let c : ℝ := 2 * (L + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let u := (Ici (0 : ℝ)).indicator d
  have hu : AEStronglyMeasurable u volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hd.aestronglyMeasurable
  let X := ℝ →ᵇ EuclideanSpace ℝ (Fin n)
  let G (v : X) (s : ℝ) := f (x₀ + Real.exp (c * s) • v s, u s)
  have hG (v : X) (a b : ℝ) : IntervalIntegrable (G v) volume a b := by
    apply (intervalIntegrable_const (c := M)).mono_fun' _ (.of_forall fun _ => hM _)
    have hv : Continuous (fun s => x₀ + Real.exp (c * s) • v s) := by fun_prop
    exact (hf.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk hu)).restrict
  let I (v : X) (s : ℝ) := ∫ r in (0 : ℝ)..s, G v r
  let p (s : ℝ) := max 0 s
  have hp : Continuous p := continuous_const.max continuous_id
  let P (v : X) : X := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => Real.exp (-(c * p s)) • I v (p s))
    ((Real.continuous_exp.comp (continuous_const.mul hp).neg).smul
      ((intervalIntegral.continuous_primitive (hG v) 0).comp hp))
    (M / c) (by
      intro s
      have hM0 := (norm_nonneg _).trans (hM 0)
      apply weighted_integral_bound hc (le_max_left _ _) hM0
      intro r hr
      exact (hM _).trans (le_mul_of_one_le_right hM0
        (Real.one_le_exp (mul_nonneg hc.le hr.1.le))))
  have hP : ContractingWith (1/2) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro s
    change dist (Real.exp _ • I v (p s)) (Real.exp _ • I w (p s)) ≤ _
    rw [dist_eq_norm, ← smul_sub, show I v (p s) - I w (p s) =
      ∫ r in (0 : ℝ)..p s, G v r - G w r from
        (intervalIntegral.integral_sub (hG v _ _) (hG w _ _)).symm]
    apply (weighted_integral_bound hc (le_max_left _ _)
      (mul_nonneg L.coe_nonneg (dist_nonneg (x := v) (y := w))) ?_).trans
    · simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      rw [div_le_iff₀ hc]
      dsimp [c]
      nlinarith [dist_nonneg (x := v) (y := w)]
    · intro r _
      rw [← dist_eq_norm]
      apply (hL.dist_le_mul _ _).trans
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_add_left, dist_smul₀,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hdist : dist (v r) (w r) ≤ dist v w := BoundedContinuousFunction.dist_coe_le_dist r
      calc _ ≤ L * (Real.exp (c * r) * dist v w) := by gcongr
           _ = _ := by ring
  let v := hP.fixedPoint P
  let x (s : ℝ) := x₀ + I v s
  have hx (s : ℝ) (hs : 0 ≤ s) : x s = x₀ + Real.exp (c * s) • v s := by
    have he : Real.exp (-(c * p s)) • I v (p s) = v s :=
      congrArg (fun w : X => w s) hP.fixedPoint_isFixedPt.eq
    rw [show p s = s from max_eq_right hs] at he
    rw [← he, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hF (s : ℝ) (hs : 0 ≤ s) : G v s = f (x s, d s) := by
    simp only [G, hx s hs, u, indicator_of_mem (show s ∈ Ici 0 from hs)]
  have hloc : LocallyIntegrable (G v) volume := by
    intro r
    exact ⟨Ioc (r - 1) (r + 1), Ioc_mem_nhds (by linarith) (by linarith), (hG v _ _).1⟩
  refine ⟨x, by simp [x, I], (continuous_const.add
    (intervalIntegral.continuous_primitive (hG v) 0)).continuousOn, ?_, ?_, ?_⟩
  · intro T _
    exact (hG v 0 T).1.congr_fun (fun s hs => hF s hs.1.le) measurableSet_Ioc
  · intro t ht
    apply congrArg (x₀ + ·)
    exact intervalIntegral.integral_congr fun s hs => hF s ((uIcc_of_le ht) ▸ hs).1
  · rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with s hs hs0
    rw [← hF s hs0]
    exact (hs 0).const_add x₀

private theorem issLyapunov_solution_exists (hf : ContDiff ℝ 1 f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsISSLyapunov f V)
    (x₀ : EuclideanSpace ℝ (Fin n)) {d : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd : MemLp d ⊤ (volume.restrict (Ici 0))) : ∃ x, IsCaratheodorySolution f x₀ d x := by
  obtain ⟨hs, hpos, a₁, a₂, a, χ, h₁, h₂, ha, hχ, hb, hdec⟩ := hV
  let D := lpNorm d ⊤ (volume.restrict (Ici 0))
  have hD : 0 ≤ D := lpNorm_nonneg
  let q := max (V x₀) (a₂ (χ D))
  have hq : 0 ≤ q := (hpos _).trans (le_max_left _ _)
  obtain ⟨b₁, hb₁, hinv⟩ := classKInf_inverse h₁
  let R := max (b₁ q) D + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right (b₁ q) D]
  let cut : ContDiffBump (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⟨R, R + 1, hR, by linarith⟩
  let g := (⇑cut) • f
  have hg : ContDiff ℝ 1 g := cut.contDiff.smul hf
  have hc : HasCompactSupport g := cut.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg one_ne_zero
  obtain ⟨x, hx⟩ := bounded_field_solution hg.continuous hL hM x₀ hd
  have hbound (t : ℝ) (ht : 0 ≤ t) : V (x t) ≤ q := by
    apply energy_le_of_decay (y := V ∘ x) ht (solution_energy_ac hg.continuous hs hx hd ht)
      (c := 0) le_rfl
    · simpa only [Function.comp_apply, hx.1, mul_zero, sub_zero] using
        (show V x₀ ≤ q from le_max_left _ _)
    · filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2.2,
        (ae_restrict_iff' measurableSet_Ici).mp (ae_le_lpNorm_exponent_top hd)]
        with s hxs hds hst hgt
      have hχD : χ D ≤ ‖x s‖ := by
        apply le_of_not_gt
        intro h
        exact hgt.not_ge (((hb _).2.trans (h₂.1.2.1.monotoneOn (norm_nonneg _)
          (hχ.2.2.2 _ hD) h.le)).trans (le_max_right _ _))
      have h := hdec _ _ ((hχ.2.1.monotoneOn (norm_nonneg _) hD (hds hst.1.le)).trans hχD)
      have hneg := mul_nonpos_of_nonneg_of_nonpos (cut.nonneg' (x s, d s))
        (h.trans (neg_nonpos.mpr (ha.1.2.2.2 _ (norm_nonneg _))))
      rw [((hs.differentiable (by simp) (x s)).hasFDerivAt.comp_hasDerivAt s (hxs hst.1.le)).deriv,
        ← inner_gradient_left]
      simpa only [g, Pi.smul_apply', inner_smul_right, neg_zero] using hneg
  have hsame : (fun s => g (x s, d s)) =ᵐ[volume.restrict (Ici 0)] fun s => f (x s, d s) := by
    filter_upwards [ae_le_lpNorm_exponent_top hd, ae_restrict_mem measurableSet_Ici] with s hd' hs0
    have hx' : ‖x s‖ ≤ b₁ q := by
      apply (h₁.1.2.1.le_iff_le (norm_nonneg _) (hb₁.2.2.2 _ hq)).mp
      rw [hinv _ hq]
      exact (hb _).1.trans (hbound s hs0)
    have hz : cut (x s, d s) = 1 := cut.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      ((max_le_max hx' hd').trans (le_add_of_nonneg_right zero_le_one)))
    simp only [g, Pi.smul_apply', hz, one_smul]
  refine ⟨x, hx.1, hx.2.1, ?_, ?_, ?_⟩
  · intro t ht
    exact (hx.2.2.1 t ht).congr_fun_ae (hsame.filter_mono (ae_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl)))
  · intro t ht
    rw [hx.2.2.2.1 t ht]
    apply congrArg (x₀ + ·)
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht]
    exact hsame.filter_mono (ae_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) le_rfl))
  · filter_upwards [hx.2.2.2.2, hsame] with s h e
    rwa [← e]

/-- A smooth implication-form ISS-Lyapunov function gives global Carathéodory solutions and
the input-to-state stability estimate for a continuously differentiable field. -/
private theorem isInputToStateStable_of_issLyapunov (hf : ContDiff ℝ 1 f)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : IsISSLyapunov f V) : IsInputToStateStable f := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := issLyapunov_solution_estimate hf.continuous hV
  exact ⟨β, γ, hβ, hγ, fun x₀ d hd => ⟨issLyapunov_solution_exists hf hV x₀ hd, hbound x₀ d hd⟩⟩

private abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)

private def splice {E : Type*} (T : ℝ) (u v : ℝ → E) (t : ℝ) : E :=
  if t ≤ T then u t else v (t - T)

private theorem solution_splice {q : Space n} {u v : ℝ → Space m} {x y : ℝ → Space n}
    {T : ℝ} (hT : 0 ≤ T) (hx : IsCaratheodorySolution f q u x)
    (hy : IsCaratheodorySolution f (x T) v y) :
    IsCaratheodorySolution f q (splice T u v) (splice T x y) := by
  let F := fun t => f (x t, u t)
  let G := fun t => f (y t, v t)
  let H := fun t => f (splice T x y t, splice T u v t)
  have hleft {t} (ht : t ≤ T) : H t = F t := by simp [H, F, splice, ht]
  have hright {t} (ht : T < t) : H t = G (t - T) := by simp [H, G, splice, ht.not_ge]
  have hfirst {t} (ht : 0 ≤ t) (htT : t ≤ T) : IntervalIntegrable H volume 0 t := by
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hx.2.2.1 t ht)).congr
    rw [uIoc_of_le ht]
    exact fun s hs => (hleft (hs.2.trans htT)).symm
  have hlast {t} (ht : T ≤ t) : IntervalIntegrable H volume T t := by
    have hyi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr ht)).2
      (hy.2.2.1 (t - T) (sub_nonneg.mpr ht))
    have hshift : IntervalIntegrable (fun s => G (s - T)) volume T t := by
      simpa only [zero_add, sub_add_cancel] using hyi.comp_sub_right T
    apply hshift.congr
    rw [uIoc_of_le ht]
    exact fun s hs => (hright hs.1).symm
  refine ⟨by simpa [splice, hT] using hx.1, ?_, ?_, ?_, ?_⟩
  · have hc₁ : ContinuousOn (splice T x y) (Icc 0 T) :=
      (hx.2.1.mono Icc_subset_Ici_self).congr fun s hs => ite_eq_left hs.2
    have hc₂ : ContinuousOn (splice T x y) (Ici T) := by
      apply (hy.2.1.comp (continuous_id.sub continuous_const).continuousOn
        (fun s (hs : s ∈ Ici T) => sub_nonneg.mpr hs)).congr
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | h
      · simp [splice, hy.1]
      · exact ite_eq_right h.not_ge
    apply (hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Ici).mono
    exact fun s hs => (le_total s T).elim (fun h => Or.inl ⟨hs, h⟩) Or.inr
  · intro t ht
    rcases le_total t T with h | h
    · exact (hfirst ht h).1
    · exact ((hfirst hT le_rfl).trans (hlast h)).1
  · have hpre (t) (ht : 0 ≤ t) (h : t ≤ T) : (∫ s in (0 : ℝ)..t, H s) = ∫ s in (0 : ℝ)..t, F s :=
      intervalIntegral.integral_congr_Ioo_of_le ht fun s hs => hleft (hs.2.le.trans h)
    intro t ht
    change splice T x y t = q + ∫ s in (0 : ℝ)..t, H s
    by_cases h : t ≤ T
    · rw [hpre t ht h]
      simpa [splice, h, F] using hx.2.2.2.1 t ht
    · have htT := le_of_not_ge h
      have hpost : (∫ s in T..t, H s) = ∫ s in (0 : ℝ)..(t - T), G s := by
        rw [← sub_self T, ← intervalIntegral.integral_comp_sub_right]
        exact intervalIntegral.integral_congr_Ioo_of_le htT fun s hs => hright hs.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfirst hT le_rfl) (hlast htT),
        hpre T hT le_rfl, hpost, ← add_assoc, ← hx.2.2.2.1 T hT]
      simpa only [splice, ite_eq_right h] using hy.2.2.2.1 (t - T) (sub_nonneg.mpr htT)
  · rw [ae_restrict_iff' measurableSet_Ici]
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-T)).quasiMeasurePreserving
      |>.tendsto_ae.eventually ((ae_restrict_iff' measurableSet_Ici).mp hy.2.2.2.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2.2.2, hshift, volume.ae_ne T]
      with t hx' hy' ht ht0
    rcases lt_or_gt_of_ne ht with h | h
    · have heq : splice T x y =ᶠ[𝓝 t] x :=
        (gt_mem_nhds h).mono fun s hs => ite_eq_left (le_of_lt hs)
      simpa only [splice, ite_eq_left h.le] using (hx' ht0).congr_of_eventuallyEq heq
    · have hy'' : HasDerivAt y (f (y (t - T), v (t - T))) (t - T) := by
        simpa only [← sub_eq_add_neg] using hy' (by change 0 ≤ t + -T; linarith)
      have heq : splice T x y =ᶠ[𝓝 t] fun s => y (s - T) :=
        (lt_mem_nhds h).mono fun s hs => ite_eq_right (not_le_of_gt hs)
      simpa only [splice, ite_eq_right h.not_ge] using
        (hy''.comp_sub_const t T).congr_of_eventuallyEq heq

private def inputs (m : ℕ) (D : ℝ) : Set (ℝ → Space m) :=
  {u | Measurable u ∧ ∀ t, ‖u t‖ ≤ D}

private theorem inputs_zero {D : ℝ} (hD : 0 ≤ D) : (0 : ℝ → Space m) ∈ inputs m D :=
  ⟨measurable_const, fun _ => by simpa using hD⟩

private theorem inputs_splice {D : ℝ} {u v : ℝ → Space m}
    (hu : u ∈ inputs m D) (hv : v ∈ inputs m D) (T : ℝ) : splice T u v ∈ inputs m D := by
  refine ⟨hu.1.ite measurableSet_Iic (hv.1.comp (measurable_id.sub measurable_const)), ?_⟩
  intro t
  by_cases h : t ≤ T
  · simpa only [splice, ite_eq_left h] using hu.2 t
  · simpa only [splice, ite_eq_right h] using hv.2 (t - T)

private structure Bounds (f : Space n × Space m → Space n) where
  beta : ℝ → ℝ → ℝ
  gamma : ℝ → ℝ
  hbeta : IsClassKL beta
  hgamma : IsClassK gamma
  exists_solution : ∀ {D u}, u ∈ inputs m D → ∀ q, ∃ x, IsCaratheodorySolution f q u x
  estimate : ∀ {D u}, u ∈ inputs m D → ∀ {q x}, IsCaratheodorySolution f q u x →
    ∀ t ≥ 0, ‖x t‖ ≤ beta ‖q‖ t + gamma D

private theorem bounds_of_iss (hiss : IsInputToStateStable f) : Nonempty (Bounds f) := by
  obtain ⟨β, γ, hβ, hγ, h⟩ := hiss
  have hm {D} {u : ℝ → Space m} (hu : u ∈ inputs m D) :
      MemLp u ⊤ (volume.restrict (Ici 0)) :=
    memLp_top_of_bound hu.1.aestronglyMeasurable D (.of_forall hu.2)
  refine ⟨β, γ, hβ, hγ, fun {_ _} hu q => (h q _ (hm hu)).1, ?_⟩
  intro D u hu q x hx t ht
  apply ((h q _ (hm hu)).2 x hx t ht).trans
  apply add_le_add_right
  have hD := (norm_nonneg _).trans (hu.2 0)
  apply hγ.2.1.monotoneOn ENNReal.toReal_nonneg hD
  rw [eLpNorm_exponent_top hu.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (.of_forall hu.2))).trans_eq (ENNReal.toReal_ofReal hD)

/-- The supremum of these values measures how far a trajectory can travel beyond radius `r`.
The exponential weight converts concatenation of trajectories into decay of the supremum. -/
private def rewards (f : Space n × Space m → Space n) (D r c : ℝ) (q : Space n) : Set ℝ :=
  {w | ∃ u ∈ inputs m D, ∃ x, IsCaratheodorySolution f q u x ∧
    ∃ t ≥ 0, w = Real.exp (c * t) * max (‖x t‖ - r) 0}

private theorem initial_reward (B : Bounds f) {D : ℝ} (hD : 0 ≤ D) (r c : ℝ) (q : Space n) :
    max (‖q‖ - r) 0 ∈ rewards f D r c q := by
  obtain ⟨x, hx⟩ := B.exists_solution (inputs_zero hD) q
  exact ⟨0, inputs_zero hD, x, hx, 0, le_rfl, by simp [hx.1]⟩

private theorem reward_horizon (B : Bounds f) {D r R : ℝ} (hr : B.gamma D < r) (hR : 0 ≤ R) :
    ∃ T ≥ 0, ∀ {q : Space n}, ‖q‖ ≤ R → ∀ {u}, u ∈ inputs m D → ∀ {x},
      IsCaratheodorySolution f q u x → ∀ t ≥ T, ‖x t‖ ≤ r := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((B.hbeta.2.1 R hR).eventually (gt_mem_nhds (sub_pos.mpr hr)))
  refine ⟨max 0 T, le_max_left _ _, ?_⟩
  intro q hq u hu x hx t ht
  have ht0 := (le_max_left 0 T).trans ht
  have hb := (B.hbeta.1 t ht0).2.1.monotoneOn (norm_nonneg q) hR hq
  linarith [B.estimate hu hx t ht0, hT t ((le_max_right 0 T).trans ht)]

private theorem rewards_bdd (B : Bounds f) {D r c : ℝ} (hr : B.gamma D < r) (hc : 0 ≤ c)
    (q : Space n) : BddAbove (rewards f D r c q) := by
  obtain ⟨T, hT, hstop⟩ := reward_horizon B hr (norm_nonneg q)
  refine ⟨Real.exp (c * T) * max (B.beta ‖q‖ 0 + B.gamma D - r) 0, ?_⟩
  rintro _ ⟨u, hu, x, hx, t, ht, rfl⟩
  rcases le_total T t with htT | htT
  · rw [max_eq_right (sub_nonpos.mpr (hstop le_rfl hu hx t htT)), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  · apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hc)) _
        (le_max_right _ _) (Real.exp_pos _).le
    apply max_le_max_right
    linarith [B.estimate hu hx t ht, B.hbeta.2.2 ‖q‖ (norm_nonneg _) le_rfl ht ht]

private theorem reward_decay (B : Bounds f) {D r c : ℝ} (hr : B.gamma D < r) (hc : 0 ≤ c)
    {q x u} (hu : u ∈ inputs m D) (hx : IsCaratheodorySolution f q u x) {T : ℝ} (hT : 0 ≤ T) :
    sSup (rewards f D r c (x T)) ≤ Real.exp (-(c * T)) * sSup (rewards f D r c q) := by
  have hD := (norm_nonneg _).trans (hu.2 0)
  apply csSup_le ⟨_, initial_reward B hD r c _⟩
  rintro _ ⟨v, hv, y, hy, s, hs, rfl⟩
  have hj := solution_splice hT hx hy
  have heq : splice T x y (s + T) = y s := by
    rcases hs.eq_or_lt with rfl | h
    · simp [splice, hy.1]
    · simp [splice, h.not_ge]
  have hmem : Real.exp (c * (s + T)) * max (‖y s‖ - r) 0 ∈ rewards f D r c q :=
    ⟨_, inputs_splice hu hv T, _, hj, s + T, add_nonneg hs hT, by rw [heq]⟩
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  calc _ = Real.exp (c * (s + T)) * max (‖y s‖ - r) 0 := by rw [mul_add, Real.exp_add]; ring
       _ ≤ _ := le_csSup (rewards_bdd B hr hc q) hmem

private theorem solution_separation (B : Bounds f) (hf : ContDiff ℝ 1 f) (R D : ℝ)
    (hR : 0 ≤ R) :
    ∃ L : NNReal, ∀ {q p : Space n}, ‖q‖ ≤ R → ‖p‖ ≤ R →
      ∀ {u}, u ∈ inputs m D → ∀ {x y}, IsCaratheodorySolution f q u x →
        IsCaratheodorySolution f p u y → ∀ t ≥ 0,
          dist (x t) (y t) ≤ dist q p * Real.exp (L * t) := by
  let S := Metric.closedBall (0 : Space n) (B.beta R 0 + B.gamma D) ×ˢ
    Metric.closedBall (0 : Space m) D
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨L, hL⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  have hmem {q : Space n} (hq : ‖q‖ ≤ R) {u} (hu : u ∈ inputs m D) {x}
      (hx : IsCaratheodorySolution f q u x) {s : ℝ} (hs : 0 ≤ s) : (x s, u s) ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr ((B.estimate hu hx s hs).trans ?_),
      mem_closedBall_zero_iff.mpr (hu.2 s)⟩
    exact add_le_add ((B.hbeta.2.2 ‖q‖ (norm_nonneg q) le_rfl hs hs).trans
      ((B.hbeta.1 0 le_rfl).2.1.monotoneOn (norm_nonneg q) hR hq)) le_rfl
  refine ⟨L, ?_⟩
  intro q p hq hp u hu x y hx hy t ht
  have hcont : ContinuousOn (fun s => dist (x s) (y s)) (Ici 0) :=
    continuous_dist.comp_continuousOn (hx.2.1.prodMk hy.2.1)
  apply MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral L.coe_nonneg
    ((hcont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
    (fun _ _ => dist_nonneg) _ t ⟨ht, le_rfl⟩
  intro v hv
  have hix := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).2 (hx.2.2.1 v hv.1)
  have hiy := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).2 (hy.2.2.1 v hv.1)
  let F := fun s => f (x s, u s) - f (y s, u s)
  have hint : ‖∫ s in (0 : ℝ)..v, F s‖ ≤ ∫ s in (0 : ℝ)..v, (L : ℝ) * dist (x s) (y s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hv.1 (.of_forall fun s hs => ?_) ?_
    · have h := hL.dist_le_mul _ (hmem hq hu hx hs.1.le) _ (hmem hp hu hy hs.1.le)
      simpa only [F, ← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hv.1]
      exact continuousOn_const.mul (hcont.mono Icc_subset_Ici_self)
  rw [intervalIntegral.integral_const_mul] at hint
  have heq : x v - y v = (q - p) + ∫ s in (0 : ℝ)..v, F s := by
    rw [hx.2.2.2.1 v hv.1, hy.2.2.2.1 v hv.1, intervalIntegral.integral_sub hix hiy]
    abel
  rw [dist_eq_norm, heq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hint)

/-- On a fixed ball, all rewards vanish after a common time. Until then Grönwall's inequality
bounds the separation of trajectories starting at two points and driven by the same input. -/
private theorem reward_lipschitz (B : Bounds f) (hf : ContDiff ℝ 1 f) {D r c R : ℝ}
    (hD : 0 ≤ D) (hr : B.gamma D < r) (hc : 0 ≤ c) (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (fun q => sSup (rewards f D r c q)) (Metric.closedBall 0 R) := by
  obtain ⟨T, hT, hstop⟩ := reward_horizon B hr hR
  obtain ⟨L, hL⟩ := solution_separation B hf R D hR
  let K : ℝ := Real.exp (c * T) * Real.exp (L * T)
  have hK : 0 ≤ K := by positivity
  have hub {q p : Space n} (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) :
      sSup (rewards f D r c q) ≤ sSup (rewards f D r c p) + K * dist q p := by
    apply csSup_le ⟨_, initial_reward B hD r c q⟩
    rintro _ ⟨u, hu, x, hx, t, ht, rfl⟩
    obtain ⟨y, hy⟩ := B.exists_solution hu p
    have hre : Real.exp (c * t) * max (‖y t‖ - r) 0 ≤ sSup (rewards f D r c p) :=
      le_csSup (rewards_bdd B hr hc p) ⟨u, hu, y, hy, t, ht, rfl⟩
    rcases le_total T t with htT | htT
    · rw [max_eq_right (sub_nonpos.mpr (hstop hq hu hx t htT)), mul_zero]
      exact add_nonneg ((mul_nonneg (Real.exp_pos _).le (le_max_right _ _)).trans hre)
        (mul_nonneg hK dist_nonneg)
    · have hdiff := hL hq hp hu hx hy t ht
      have hnorm : ‖x t‖ ≤ ‖y t‖ + dist (x t) (y t) := by
        linarith [norm_sub_norm_le (x t) (y t), dist_eq_norm (x t) (y t)]
      have hmax : max (‖x t‖ - r) 0 ≤ max (‖y t‖ - r) 0 + dist (x t) (y t) :=
        max_le (by linarith [le_max_left (‖y t‖ - r) 0])
          (add_nonneg (le_max_right _ _) dist_nonneg)
      have hdist : Real.exp (c * t) * dist (x t) (y t) ≤ K * dist q p := by
        calc _ ≤ Real.exp (c * T) * (dist q p * Real.exp (L * T)) := by
               gcongr
               exact hdiff.trans (by gcongr)
             _ = _ := by dsimp [K]; ring
      linarith [mul_le_mul_of_nonneg_left hmax (Real.exp_pos (c * t)).le]
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun q hq p hp => ?_⟩
  rw [Real.dist_eq, abs_le]
  have hq' := mem_closedBall_zero_iff.mp hq
  have hp' := mem_closedBall_zero_iff.mp hp
  change _ ∧ _
  simp only [Real.coe_toNNReal _ hK]
  constructor
  · linarith [show sSup (rewards f D r c p) ≤ sSup (rewards f D r c q) + K * dist q p by
      simpa only [dist_comm p q] using hub hp' hq']
  · linarith [hub hq' hp']

private theorem solution_initial_deriv {q : Space n} {d : Space m} {x}
    (hf : Continuous f) (hx : IsCaratheodorySolution f q (fun _ => d) x) :
    HasDerivWithinAt x (f (q, d)) (Ici 0) 0 := by
  let F (s : ℝ) := f (x (max 0 s), d)
  have hF : Continuous F := hf.comp ((hx.2.1.comp_continuous (continuous_const.max continuous_id)
    (fun _ => le_max_left _ _)).prodMk continuous_const)
  have hder := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 0)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have h0 : F 0 = f (q, d) := by simp [F, hx.1]
  rw [← h0]
  apply (hder.const_add q).hasDerivWithinAt.congr
  · intro t ht
    rw [hx.2.2.2.1 t ht]
    apply congrArg (q + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => by simp only [F, max_eq_right hs.1]
  · simp [hx.1]

private theorem reward_deriv_le (B : Bounds f) (hf : Continuous f) {D r c : ℝ}
    (hr : B.gamma D < r) (hc : 0 ≤ c) {q : Space n} {d : Space m} (hd : ‖d‖ ≤ D)
    (hW : DifferentiableAt ℝ (fun p => sSup (rewards f D r c p)) q) :
    fderiv ℝ (fun p => sSup (rewards f D r c p)) q (f (q, d)) ≤
      -c * sSup (rewards f D r c q) := by
  let W (p : Space n) := sSup (rewards f D r c p)
  have hu : (fun _ => d) ∈ inputs m D := ⟨measurable_const, fun _ => hd⟩
  obtain ⟨x, hx⟩ := B.exists_solution hu q
  have hdx := solution_initial_deriv hf hx
  have hW' : HasFDerivAt W (fderiv ℝ W q) (x 0) := hx.1.symm ▸ hW.hasFDerivAt
  have hg := hW'.comp_hasDerivWithinAt 0 hdx
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(c * t)) * W q) (-c * W q) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul c).neg.exp).mul_const (W q))
  have hdiff := (hg.sub he.hasDerivWithinAt).mono (Ioi_subset_Ici_self : Ioi 0 ⊆ Ici (0 : ℝ))
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hdiff
  apply sub_nonpos.mp
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply (slope_nonpos_iff_of_le (le_of_lt ht)).mpr
  simpa [W, Function.comp_apply, hx.1] using sub_nonpos.mpr (reward_decay B hr hc hu hx ht.le)

private theorem averaged_fderiv {g : Space n → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    (φ : ContDiffBump (0 : Space n)) (q v : Space n) :
    fderiv ℝ (fun x => ∫ z, φ.normed volume z * g (x - z)) q v =
      ∫ z, φ.normed volume z * (fderiv ℝ g (q - z) v) := by
  let k := φ.normed volume
  have H (x : Space n) : Continuous (fun z => k z * g (x - z)) :=
    φ.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id))
  have hdiff := ((volume : Measure (Space n)).measurePreserving_sub_left q).quasiMeasurePreserving
    |>.tendsto_ae.eventually (hg.ae_differentiableAt (μ := volume))
  let A (z : Space n) := k z • fderiv ℝ g (q - z)
  have hA : AEStronglyMeasurable A volume :=
    (φ.continuous_normed.measurable.smul
      ((measurable_fderiv ℝ g).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  obtain ⟨hAi, hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (x₀ := q)
    (F := fun x z => k z * g (x - z)) (F' := A) (bound := fun z => k z * (K : ℝ))
    (s := univ) univ_mem (fun x _ => (H x).aestronglyMeasurable)
    ((H q).integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right))
    hA (.of_forall fun z x _ => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
      simpa only [← Real.dist_eq, ← dist_eq_norm, dist_sub_right] using
        hg.dist_le_mul (x - z) (q - z))
    (φ.integrable_normed.mul_const (K : ℝ)) (hdiff.mono fun z hz => by
      have hsub := (hasFDerivAt_id q (𝕜 := ℝ)).sub_const z
      change HasFDerivAt (k z • fun x => g (x - z)) (A z) q
      simpa [A, Function.comp_def, id_def] using
        (hz.hasFDerivAt.comp q hsub).const_smul (k z))
  rw [hder.fderiv, ContinuousLinearMap.integral_apply hAi]
  rfl

/-- Convolution with a small bump preserves the decay inequality up to `ε`. Replacing the
vector field at a nearby point by its value at the center costs at most the product of the
two Lipschitz constants and the radius of the bump. -/
private theorem smooth_reward_on_ball (B : Bounds f) (hf : ContDiff ℝ 1 f) {D r c : ℝ}
    (hD : 0 ≤ D) (hr : B.gamma D < r) (hc : 0 ≤ c) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ U : Space n → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x, ‖x‖ ≤ R → |U x - sSup (rewards f D r c x)| ≤ ε) ∧
      ∀ x, ‖x‖ ≤ R → ∀ d, ‖d‖ ≤ D → fderiv ℝ U x (f (x, d)) ≤ -c * U x + ε := by
  let W (q : Space n) := sSup (rewards f D r c q)
  obtain ⟨K, hK⟩ := reward_lipschitz B hf hD hr hc (R := R + 2) (by linarith)
  obtain ⟨g, hg, heq⟩ := hK.extend_real
  let S := Metric.closedBall (0 : Space n) (R + 2) ×ˢ Metric.closedBall (0 : Space m) D
  obtain ⟨L, hL⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact S from (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let a := min 1 (ε / (((K : ℝ) + 1) * ((L : ℝ) + 1)))
  have hKL : 0 < ((K : ℝ) + 1) * ((L : ℝ) + 1) := by positivity
  have ha : 0 < a := lt_min zero_lt_one (div_pos hε hKL)
  have hε' : ((K : ℝ) + 1) * ((L : ℝ) + 1) * a ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hKL).mp (min_le_right _ _)
  have hKa : (K : ℝ) * a ≤ ε := by
    apply le_trans _ hε'
    gcongr
    nlinarith [K.coe_nonneg, L.coe_nonneg, mul_nonneg K.coe_nonneg L.coe_nonneg]
  have hKLa : (K : ℝ) * ((L : ℝ) * a) ≤ ε := by
    rw [← mul_assoc]
    apply le_trans _ hε'
    gcongr <;> linarith
  let φ : ContDiffBump (0 : Space n) := ⟨a / 2, a, by linarith, by linarith⟩
  let k := φ.normed volume
  let U (x : Space n) := ∫ z, k z * g (x - z)
  have hUc : ContDiff ℝ ∞ U :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hg.continuous.locallyIntegrable
  refine ⟨U, hUc, ?_, ?_⟩
  · intro x hx
    change dist (U x) (W x) ≤ ε
    rw [show W x = g x from heq (mem_closedBall_zero_iff.mpr (by linarith))]
    apply φ.dist_normed_convolution_le hg.continuous.aestronglyMeasurable
    intro p hp
    exact (hg.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left hp.le K.coe_nonneg).trans hKa)
  · intro x hx d hd
    have hdiff := ((volume : Measure (Space n)).measurePreserving_sub_left x).quasiMeasurePreserving
      |>.tendsto_ae.eventually (hg.ae_differentiableAt (μ := volume))
    have hgint : Integrable (fun z => k z * g (x - z)) :=
      (φ.continuous_normed.mul (hg.continuous.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
    let J (z : Space n) := k z * (fderiv ℝ g (x - z) (f (x, d)))
    have hJ : Integrable J := by
      apply (φ.integrable_normed.mul_const ((K : ℝ) * ‖f (x, d)‖)).mono'
      · exact (φ.continuous_normed.measurable.mul ((measurable_fderiv_apply_const ℝ g _).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
      · refine .of_forall fun z => ?_
        dsimp only [J]
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
        exact ((fderiv ℝ g (x - z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _))
    rw [show fderiv ℝ U x (f (x, d)) = ∫ z, J z from averaged_fderiv hg φ x _]
    have hi := integral_mono_ae hJ ((hgint.const_mul (-c)).add (φ.integrable_normed.mul_const ε))
    simp only [Pi.add_apply] at hi
    rw [integral_add (hgint.const_mul (-c)) (φ.integrable_normed.mul_const ε),
      integral_const_mul, integral_mul_const, φ.integral_normed, one_mul] at hi
    apply hi
    filter_upwards [hdiff] with z hz
    by_cases hzero : k z = 0
    · simpa [J, hzero] using mul_nonneg (φ.nonneg_normed z) hε.le
    have hz' : ‖z‖ < a := by
      have hzmem : z ∈ Function.support k := hzero
      rw [φ.support_normed_eq] at hzmem
      simpa only [Metric.mem_ball, dist_zero_right] using hzmem
    have hxz : ‖x - z‖ < R + 2 := by
      linarith [norm_sub_le x z, min_le_left 1 (ε / (((K : ℝ) + 1) * ((L : ℝ) + 1)))]
    have he : W =ᶠ[𝓝 (x - z)] g := by
      apply heq.eventuallyEq_of_mem
      exact Metric.closedBall_mem_nhds_of_mem (by simpa using hxz)
    have hderiv := reward_deriv_le B hf.continuous hr hc hd (hz.congr_of_eventuallyEq he)
    change fderiv ℝ W (x - z) _ ≤ -c * W (x - z) at hderiv
    rw [he.fderiv_eq, he.self_of_nhds] at hderiv
    let A := fderiv ℝ g (x - z)
    have hdist : ‖f (x, d) - f (x - z, d)‖ ≤ (L : ℝ) * a := by
      have h := hL.dist_le_mul (x, d)
        ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr hd⟩
        (x - z, d) ⟨mem_closedBall_zero_iff.mpr hxz.le, mem_closedBall_zero_iff.mpr hd⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm x, sub_sub_cancel] at h
      exact h.trans (mul_le_mul_of_nonneg_left hz'.le L.coe_nonneg)
    have herr : A (f (x, d)) - A (f (x - z, d)) ≤ ε := by
      rw [← map_sub]
      apply (le_abs_self _).trans ((A.le_opNorm _).trans ?_)
      exact (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hg) hdist (norm_nonneg _) K.coe_nonneg)
        |>.trans hKLa
    have hfinal : A (f (x, d)) ≤ -c * g (x - z) + ε := by
      change A (f (x - z, d)) ≤ _ at hderiv
      linarith
    dsimp only [J, Pi.add_apply, Pi.mul_apply]
    change k z * A (f (x, d)) ≤ -c * (k z * g (x - z)) + k z * ε
    linarith [mul_le_mul_of_nonneg_left hfinal (φ.nonneg_normed (μ := volume) z)]

private theorem scalar_cutoff {a b : ℝ} (ha : 0 < a) (hab : 4 * a ≤ b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ s, 0 ≤ F s) ∧ (∀ s ≤ a, F s = 0) ∧
      (∀ s ≥ b + a, F s = F (b + a)) ∧ (∀ s ≥ 3 * a, a ≤ F s) ∧
      (∀ s, 0 ≤ deriv F s) ∧ (∀ s ≤ a, deriv F s = 0) ∧
      ∀ s ∈ Icc (2 * a) b, deriv F s = 1 := by
  let p (s : ℝ) := Real.smoothTransition ((s - a) / a) * Real.smoothTransition ((b + a - s) / a)
  have hp : ContDiff ℝ ∞ p := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const a)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a))
  have hpos (s : ℝ) : 0 ≤ p s := mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)
  have hzero {s : ℝ} (hs : s ≤ a) : p s = 0 := by
    simp [p, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs) ha.le)]
  have hone {s : ℝ} (hs : s ∈ Icc (2 * a) b) : p s = 1 := by
    have h₁ : 1 ≤ (s - a) / a := (le_div_iff₀ ha).mpr (by linarith [hs.1])
    have h₂ : 1 ≤ (b + a - s) / a := (le_div_iff₀ ha).mpr (by linarith [hs.2])
    simp [p, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂]
  let F (s : ℝ) := ∫ t in a..s, p t
  have hd (s : ℝ) : HasDerivAt F (p s) s := intervalIntegral.integral_hasDerivAt_right
    (hp.continuous.intervalIntegrable _ _)
    hp.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hp.continuous.continuousAt
  have hdp : deriv F = p := funext fun s => (hd s).deriv
  have hF₀ (s : ℝ) (hs : s ≤ a) : F s = 0 := by
    change (∫ t in a..s, p t) = 0
    rw [← intervalIntegral.integral_zero (a := a) (b := s) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hs]
    exact fun _ ht => hzero ht.2
  have hm : Monotone F := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    (fun s => hdp ▸ hpos s)
  refine ⟨F, contDiff_infty_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt, hdp ▸ hp⟩,
    fun s => ?_, hF₀, ?_, ?_, hdp ▸ hpos, fun s hs => hdp ▸ hzero hs, fun _ hs => hdp ▸ hone hs⟩
  · rcases le_total s a with h | h
    · exact (hF₀ s h).ge
    · simpa [F] using hm h
  · intro s hs
    apply sub_eq_zero.mp
    change (∫ t in a..s, p t) - (∫ t in a..(b + a), p t) = 0
    rw [intervalIntegral.integral_interval_sub_left (hp.continuous.intervalIntegrable _ _)
      (hp.continuous.intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_zero (a := b + a) (b := s) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro t ht
    simp [p, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht.1) ha.le)]
  · intro s hs
    have hseg : (∫ t in (2 * a)..(3 * a), p t) = a := by
      rw [show (∫ t in (2 * a)..(3 * a), p t) = ∫ _ in (2 * a)..(3 * a), (1 : ℝ) from
        intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht =>
          hone ⟨ht.1.le, by linarith [ht.2]⟩]
      simp
      ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hp.continuous.intervalIntegrable a (2 * a))
      (hp.continuous.intervalIntegrable (2 * a) (3 * a))
    have hnon := intervalIntegral.integral_nonneg_of_forall (μ := volume)
      (show a ≤ 2 * a by linarith) hpos
    apply le_trans _ (hm hs)
    change a ≤ ∫ t in a..(3 * a), p t
    linarith

private def Bounds.outerRadius (B : Bounds f) (R : ℝ) :=
  Real.exp 1 * (B.beta (2 * R) 0 + R) + 5 * R

private theorem outerRadius_classK (B : Bounds f) : IsClassK B.outerRadius := by
  have hβ := B.hbeta.1 0 le_rfl
  have htwo : IsClassK (fun r : ℝ => 2 * r) :=
    ⟨continuousOn_const.mul continuous_id.continuousOn, fun _ _ _ _ h => by linarith,
      mul_zero _, fun _ h => mul_nonneg zero_le_two h⟩
  have h := classK_comp hβ htwo
  refine ⟨(continuousOn_const.mul (h.1.add continuous_id.continuousOn)).add
    (continuousOn_const.mul continuous_id.continuousOn), ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    exact add_lt_add (mul_lt_mul_of_pos_left (add_lt_add (h.2.1 hr hs hrs) hrs) (Real.exp_pos _))
      (by exact mul_lt_mul_of_pos_left hrs (by norm_num))
  · simp [Bounds.outerRadius, hβ.2.2.1]
  · intro r hr
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (h.2.2.2 _ hr) hr))
      (mul_nonneg (by norm_num) hr)

private structure Layer (f : Space n × Space m → Space n) (χ : ℝ → ℝ) (R : ℝ) where
  V : Space n → ℝ
  smooth : ContDiff ℝ ∞ V
  nonneg : ∀ x, 0 ≤ V x
  level : ℝ
  flat : HasCompactSupport (fun x => V x - level)
  nonincreasing : ∀ x d, χ ‖d‖ ≤ ‖x‖ → fderiv ℝ V x (f (x, d)) ≤ 0
  margin : ℝ
  positive : 0 < margin
  shell : ∀ x, R ≤ ‖x‖ → ‖x‖ ≤ 2 * R → margin ≤ V x ∧
    ∀ d, χ ‖d‖ ≤ ‖x‖ → fderiv ℝ V x (f (x, d)) ≤ -margin

/-- For each annulus, flatten the smoothed reward at low and high values. If an input exceeds
the bound used to construct this reward, the gain condition puts the state in its outer
constant region. -/
private theorem exists_layers (B : Bounds f) (hf : ContDiff ℝ 1 f) :
    ∃ χ, IsClassK χ ∧ ∀ R > 0, ∃ l : Layer f χ R,
      ∀ x, 16 * B.beta ‖x‖ 0 ≤ R → l.V x = 0 := by
  let G (s : ℝ) := 16 * (B.gamma s + s)
  have hG : IsClassKInf G := by
    refine ⟨⟨continuousOn_const.mul (B.hgamma.1.add continuous_id.continuousOn), ?_,
      by simp [G, B.hgamma.2.2.1], ?_⟩, ?_⟩
    · intro a ha b hb h
      exact mul_lt_mul_of_pos_left (add_lt_add (B.hgamma.2.1 ha hb h) h) (by norm_num)
    · intro s hs
      exact mul_nonneg (by norm_num) (add_nonneg (B.hgamma.2.2.2 _ hs) hs)
    · apply tendsto_atTop_mono' atTop _ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      change s ≤ 16 * (B.gamma s + s)
      linarith [B.hgamma.2.2.2 s hs]
  obtain ⟨H, hH, hinv⟩ := classKInf_inverse hG
  let χ (s : ℝ) := B.outerRadius (G s)
  refine ⟨χ, classK_comp (outerRadius_classK B) hG.1, ?_⟩
  intro R hR
  let D := H R
  have hD : 0 ≤ D := hH.2.2.2 _ hR.le
  have hGD : G D = R := hinv _ hR.le
  have hg : 16 * B.gamma D ≤ R := by dsimp [G] at hGD; linarith
  let r := R / 8
  have hr : B.gamma D < r := by dsimp [r]; linarith
  obtain ⟨T, hT, hstop⟩ := reward_horizon B hr (show 0 ≤ 2 * R by linarith)
  let c := 1 / (T + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcT : c * T ≤ 1 := by
    dsimp [c]
    rw [one_div, inv_mul_le_iff₀ (by linarith : 0 < T + 1)]
    linarith
  let W (q : Space n) := sSup (rewards f D r c q)
  have hlow (x : Space n) : ‖x‖ - r ≤ W x := (le_max_left _ _).trans
    (le_csSup (rewards_bdd B hr hc.le x) (initial_reward B hD r c x))
  let M := Real.exp 1 * (B.beta (2 * R) 0 + R)
  have hβR : 0 ≤ B.beta (2 * R) 0 := (B.hbeta.1 0 le_rfl).2.2.2 _ (mul_nonneg zero_le_two hR.le)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hhigh {x : Space n} (hx : ‖x‖ ≤ 2 * R) : W x ≤ M := by
    apply csSup_le ⟨_, initial_reward B hD r c x⟩
    rintro _ ⟨u, hu, y, hy, t, ht, rfl⟩
    rcases le_total T t with h | h
    · simpa [max_eq_right (sub_nonpos.mpr (hstop hx hu hy t h))] using hM
    · have hβ₀ := B.hbeta.2.2 ‖x‖ (norm_nonneg x) le_rfl ht ht
      have hβx := (B.hbeta.1 0 le_rfl).2.1.monotoneOn (norm_nonneg x)
        (show 0 ≤ 2 * R by linarith) hx
      apply mul_le_mul (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h hc.le).trans hcT))
        (max_le _ (by linarith)) (le_max_right _ _) (Real.exp_pos _).le
      dsimp [r]
      linarith [B.estimate hu hy t ht]
  have hsmall {x : Space n} (hx : 16 * B.beta ‖x‖ 0 ≤ R) : W x ≤ 0 := by
    apply csSup_le ⟨_, initial_reward B hD r c x⟩
    rintro _ ⟨u, hu, y, hy, t, ht, rfl⟩
    have h : ‖y t‖ ≤ r := by
      dsimp [r]
      linarith [B.estimate hu hy t ht, B.hbeta.2.2 ‖x‖ (norm_nonneg x) le_rfl ht ht]
    simp [max_eq_right (sub_nonpos.mpr h)]
  let a := R / 16
  let b := M + R
  let O := B.outerRadius R
  have ha : 0 < a := by dsimp [a]; positivity
  have hO : O = M + 5 * R := rfl
  let ε := min a (c * a / 2)
  have hε : 0 < ε := lt_min ha (by positivity)
  have hεa : ε ≤ a := min_le_left _ _
  have hεc : ε ≤ c * a / 2 := min_le_right _ _
  obtain ⟨U, hU, happ, hUd⟩ := smooth_reward_on_ball B hf hD hr hc.le
    (R := O) (by linarith) hε
  obtain ⟨F, hF, hFpos, hFzero, hFend, hFlo, hFp, hFpzero, hFone⟩ :=
    scalar_cutoff ha (show 4 * a ≤ b by dsimp [a, b]; linarith)
  let V (x : Space n) := if ‖x‖ < O then F (U x) else F (b + a)
  have hfront {x : Space n} (hx : ‖x‖ < O) : V =ᶠ[𝓝 x] F ∘ U :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h => ite_eq_left h
  have hback {x : Space n} (hx : O - R < ‖x‖) : V =ᶠ[𝓝 x] fun _ => F (b + a) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    by_cases h : ‖y‖ < O
    · apply (ite_eq_left h).trans (hFend _ ?_)
      have hy' := (abs_le.mp (happ y h.le)).1
      change -ε ≤ U y - W y at hy'
      change O - R < ‖y‖ at hy
      dsimp [a, b, r] at *
      linarith [hlow y]
    · exact ite_eq_right h
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : ‖x‖ < O
    · exact (hF.comp hU).contDiffAt.congr_of_eventuallyEq (hfront h)
    · exact contDiffAt_const.congr_of_eventuallyEq (hback (by linarith))
  have hflat : HasCompactSupport (fun x => V x - F (b + a)) := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 O)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    simp [V, not_lt.mpr (le_of_not_ge hx)]
  have hgate {x : Space n} {d : Space m} (hx : ‖x‖ < O) (hd : χ ‖d‖ ≤ ‖x‖) : ‖d‖ ≤ D := by
    by_contra! h
    have hg' := hG.1.2.1 hD (norm_nonneg d) h
    rw [hGD] at hg'
    have ho := (outerRadius_classK B).2.1 hR.le (hG.1.2.2.2 _ (norm_nonneg _)) hg'
    exact (lt_trans (lt_of_lt_of_le ho hd) hx).false
  have hchain {x : Space n} (hx : ‖x‖ < O) (v : Space n) :
      fderiv ℝ V x v = deriv F (U x) * fderiv ℝ U x v := by
    rw [(hfront hx).fderiv_eq, ((hF.differentiable (by simp) (U x)).hasDerivAt.comp_hasFDerivAt
      x (hU.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp
  have hshell {x : Space n} (hx : R ≤ ‖x‖) (hx' : ‖x‖ ≤ 2 * R) :
      ‖x‖ < O ∧ 3 * a ≤ U x ∧ U x ≤ b := by
    have ho : ‖x‖ < O := by linarith
    obtain ⟨h₁, h₂⟩ := abs_le.mp (happ x ho.le)
    change -ε ≤ U x - W x at h₁
    change U x - W x ≤ ε at h₂
    exact ⟨ho, by dsimp [a, r] at *; linarith [hlow x],
      by dsimp [a, b] at *; linarith [hhigh hx']⟩
  refine ⟨⟨V, hV, fun x => by dsimp [V]; split <;> apply hFpos,
    F (b + a), hflat, ?_, ε, hε, ?_⟩, ?_⟩
  · intro x d hd
    by_cases hx : ‖x‖ < O
    · rw [hchain hx]
      by_cases hlu : U x ≤ a
      · simp [hFpzero _ hlu]
      · apply mul_nonpos_of_nonneg_of_nonpos (hFp _)
        linarith [hUd x hx.le d (hgate hx hd), mul_le_mul_of_nonneg_left (le_of_not_ge hlu) hc.le]
    · rw [(hback (x := x) (by linarith)).fderiv_eq]
      simp
  · intro x hx hx'
    obtain ⟨ho, h₁, h₂⟩ := hshell hx hx'
    refine ⟨hεa.trans ((hFlo _ h₁).trans_eq (hfront ho).self_of_nhds.symm), ?_⟩
    intro d hd
    rw [hchain ho, hFone _ ⟨by linarith, h₂⟩, one_mul]
    linarith [hUd x ho.le d (hgate ho hd),
      mul_le_mul_of_nonneg_left (show a ≤ U x by linarith) hc.le]
  · intro x hx
    have hs := hsmall hx
    have ho : ‖x‖ < O := by dsimp [r] at *; linarith [hlow x]
    have hu := (abs_le.mp (happ x ho.le)).2
    change U x - W x ≤ ε at hu
    exact (hfront ho).self_of_nhds.trans (hFzero _ (by linarith))

private theorem bounded_derivatives {χ R} (l : Layer f χ R) (k : ℕ) :
    ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k l.V x‖ ≤ M := by
  let S := tsupport fun x => l.V x - l.level
  have hS : IsCompact S := l.flat
  have h : Continuous (iteratedFDeriv ℝ k l.V) :=
    l.smooth.continuous_iteratedFDeriv (by simp)
  obtain ⟨C, hC⟩ := hS.bddAbove_image h.norm.continuousOn
  refine ⟨max C ‖l.level‖, fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have he : l.V =ᶠ[𝓝 x] fun _ => l.level := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun z => l.V z - l.level) hy)
    rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
    cases k with
    | zero => simp
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

private structure SmoothSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → E → ℝ) (V : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  values : ∀ x, HasSum (fun j => g j x) (V x)
  slopes : ∀ x v, HasSum (fun j => fderiv ℝ (g j) x v) (fderiv ℝ V x v)

/-- Choose a positive weight for each layer so the terms and all derivatives through order
`j + 1` of the `j`-th term are bounded by `2⁻ʲ`. This gives smoothness even at the origin. -/
private theorem small_layer_sum {χ : ℝ → ℝ} {R : ℕ → ℝ} (l : ∀ j, Layer f χ (R j)) :
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j) ∧ ∃ V, SmoothSum (fun j => w j • (l j).V) V := by
  classical
  let δ (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j
  have hδ : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hδpos (j) : 0 < δ j := by dsimp [δ]; positivity
  choose M hM using fun (j k : ℕ) => bounded_derivatives (l j) k
  let C (j : ℕ) := 1 + ∑ k ∈ Finset.range (j + 2), |M j k|
  have hC (j : ℕ) : 0 < C j := by dsimp [C]; positivity
  let w (j : ℕ) := δ j / C j
  have hw (j : ℕ) : 0 < w j := div_pos (hδpos _) (hC _)
  let g (j : ℕ) := w j • (l j).V
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := (l j).smooth.const_smul (w j)
  have hb (j k : ℕ) (hk : k ≤ j + 1) (x : Space n) : ‖iteratedFDeriv ℝ k (g j) x‖ ≤ δ j := by
    have hbound : M j k ≤ C j := by
      have ht := Finset.single_le_sum (f := fun i => |M j i|) (fun i _ => abs_nonneg (M j i))
        (Finset.mem_range.mpr (show k < j + 2 by omega))
      dsimp [C]
      linarith [le_abs_self (M j k)]
    change ‖iteratedFDeriv ℝ k (w j • (l j).V) x‖ ≤ δ j
    rw [iteratedFDeriv_const_smul_apply ((l j).smooth.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (hw j).le]
    exact (mul_le_mul_of_nonneg_left ((hM j k x).trans hbound) (hw j).le).trans_eq
      (div_mul_cancel₀ _ (hC j).ne')
  have hsum (x : Space n) : Summable (fun j => g j x) :=
    hδ.of_norm_bounded fun j => by simpa using hb j 0 (by omega) x
  have hder (j : ℕ) (x : Space n) : ‖fderiv ℝ (g j) x‖ ≤ δ j := by
    simpa using hb j 1 (by omega) x
  refine ⟨w, hw, _, ?_, fun x => (hsum x).hasSum, ?_⟩
  · apply contDiff_tsum_of_eventually hg (fun _ _ => hδ)
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun j hj x => hb j k (by omega) x
  · intro x v
    have hs := hδ.of_norm_bounded (fun j => hder j x)
    rw [fderiv_tsum_apply hδ (fun j => (hg j).differentiable (by simp)) hder (hsum x) x]
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasSum hs.hasSum

private theorem locally_finite_layer_sum {g : ℕ → Space n → ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hfin : ∀ x, ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j ≥ N, g j y = 0) :
    SmoothSum g (fun x => ∑' j, g j x) := by
  classical
  have hlocal (x : Space n) : ∃ s : Finset ℕ,
      (fun y => ∑' j, g j y) =ᶠ[𝓝 x] (fun y => ∑ j ∈ s, g j y) ∧
      ∀ j ∉ s, g j =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨N, hN⟩ := hfin x
    refine ⟨Finset.range N, hN.mono (fun y hy => ?_), fun j hj => hN.mono (fun y hy => ?_)⟩
    · exact (hasSum_sum_of_ne_finset_zero fun j hj => hy j (by simpa using hj)).tsum_eq
    · exact hy j (by simpa using hj)
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨s, he, _⟩ := hlocal x
    exact (ContDiff.sum fun i (_ : i ∈ s) => hg i).contDiffAt.congr_of_eventuallyEq he
  · intro x
    obtain ⟨s, he, h⟩ := hlocal x
    exact (hasSum_sum_of_ne_finset_zero fun j hj => (h j hj).self_of_nhds).summable.hasSum
  · intro x v
    obtain ⟨s, he, h⟩ := hlocal x
    rw [he.fderiv_eq, fderiv_fun_sum (fun j (_ : j ∈ s) => (hg j).differentiable (by simp) x)]
    simp only [sum_apply]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [(h j hj).fderiv_eq]
    simp

private theorem shell_bounds_of_sum {χ : ℝ → ℝ} {R w : ℕ → ℝ} (l : ∀ j, Layer f χ (R j))
    (hw : ∀ j, 0 < w j) {V : Space n → ℝ} (hs : SmoothSum (fun j => w j • (l j).V) V)
    (x : Space n) (j : ℕ) : w j * (l j).V x ≤ V x ∧
    ∀ d, χ ‖d‖ ≤ ‖x‖ → fderiv ℝ V x (f (x, d)) ≤ w j * fderiv ℝ (l j).V x (f (x, d)) := by
  constructor
  · exact le_hasSum (hs.values x) j fun i _ => mul_nonneg (hw i).le ((l i).nonneg _)
  · intro d hd
    have hsum := (hs.slopes x (f (x, d))).neg
    have heq (i : ℕ) : fderiv ℝ (w i • (l i).V) x (f (x, d)) =
        w i * fderiv ℝ (l i).V x (f (x, d)) := by
      rw [((l i).smooth.differentiable (by simp) x |>.hasFDerivAt.const_smul (w i)).fderiv]
      rfl
    have hle := le_hasSum hsum j (fun i _ => neg_nonneg.mpr ((heq i).trans_le
      (mul_nonpos_of_nonneg_of_nonpos (hw i).le ((l i).nonincreasing x d hd))))
    simpa only [Pi.neg_apply, neg_le_neg_iff, heq] using hle

/-- Integrating the running lower bound for the shell margins produces a strictly increasing
comparison function. Above radius two its derivative is one. -/
private theorem radial_minorant {z m : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hz' : ∀ j, z j ≤ 1) (hm : ∀ j, 0 < m j) :
    ∃ α, IsClassKInf α ∧ (∀ r ≥ 0, α r ≤ r) ∧ ∀ j, ∀ r ≥ 0, r ≤ z j → α r ≤ m j := by
  let S (t : ℝ) := insert 1 (m '' {j | t ≤ z j})
  let g (t : ℝ) := sInf (S t)
  have hn (t) : (S t).Nonempty := ⟨1, mem_insert _ _⟩
  have hpos (t y : ℝ) (hy : y ∈ S t) : 0 < y := by
    rcases hy with h | ⟨j, _, rfl⟩
    · simp [h]
    · exact hm _
  have hb (t) : BddBelow (S t) := ⟨0, fun y hy => (hpos t y hy).le⟩
  have hg : Monotone g := fun a b hab => csInf_le_csInf (hb a) (hn b)
    (insert_subset_insert (image_mono (fun _ h => hab.trans h)))
  have hg₀ (t) : 0 ≤ g t := le_csInf (hn t) fun y hy => (hpos t y hy).le
  have hg₁ (t) : g t ≤ 1 := csInf_le (hb t) (mem_insert _ _)
  have hgpos (t : ℝ) (ht : 0 < t) : 0 < g t := by
    have hfinite : {j | t ≤ z j}.Finite := by
      have he := hz.eventually (gt_mem_nhds ht)
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at he
      simpa only [not_lt] using he
    exact hpos t _ (((hfinite.image m).insert 1).isClosed.csInf_mem (hn t) (hb t))
  let α (t : ℝ) := ∫ s in (0 : ℝ)..t, g s
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable
  have hsub (a b : ℝ) : α b - α a = ∫ s in a..b, g s :=
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have hα₀ : α 0 = 0 := by simp [α]
  have hαpos {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := intervalIntegral.integral_nonneg_of_forall hr hg₀
  have hconst {a b c : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, g s ≤ c) :
      (∫ s in a..b, g s) ≤ (b - a) * c := by
    simpa using intervalIntegral.integral_mono_on hab (hi a b) (intervalIntegrable_const (c := c)) h
  refine ⟨α, ⟨⟨(intervalIntegral.continuous_primitive hi 0).continuousOn, ?_, hα₀,
    fun _ hr => hαpos hr⟩, ?_⟩, ?_, ?_⟩
  · intro a ha b _ hab
    let c := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hgc := hgpos c (lt_of_le_of_lt ha hac)
    have hfirst := intervalIntegral.integral_nonneg_of_forall (μ := volume) hac.le hg₀
    have hlast := intervalIntegral.integral_mono_on hcb.le (intervalIntegrable_const (c := g c))
      (hi c b) (fun s hs => hg hs.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlast
    linarith [hsub a c, hsub c b, mul_pos (sub_pos.mpr hcb) hgc]
  · have heq {s : ℝ} (hs : 2 ≤ s) : g s = 1 := by
      have he : {j | s ≤ z j} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun j hj => by change s ≤ z j at hj; linarith [hz' j])
      simp [g, S, he]
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨max 2 (b + 2), fun t ht => ?_⟩
    have h₂ := (le_max_left 2 (b + 2)).trans ht
    have hI : (∫ s in (2 : ℝ)..t, g s) = t - 2 := by
      rw [show (∫ s in (2 : ℝ)..t, g s) = ∫ _ in (2 : ℝ)..t, (1 : ℝ) from
        intervalIntegral.integral_congr_Ioo_of_le h₂ fun s hs => heq hs.1.le]
      simp
    linarith [hsub 2 t, hαpos (r := 2) (by norm_num), le_max_right 2 (b + 2)]
  · intro r hr
    simpa only [sub_zero, mul_one] using hconst hr (fun t _ => hg₁ t)
  · intro j r hr hrj
    have h := hconst hr (c := m j) (fun s hs =>
      csInf_le (hb s) (mem_insert_of_mem _ ⟨j, hs.2.trans hrj, rfl⟩))
    change (∫ s in (0 : ℝ)..r, g s) ≤ m j
    rw [sub_zero] at h
    exact h.trans (mul_le_of_le_one_left (hm j).le (hrj.trans (hz' j)))

private theorem issLyapunov_of_stable (hf : ContDiff ℝ 1 f) (hi : IsInputToStateStable f) :
    ∃ V, IsISSLyapunov f V := by
  classical
  obtain ⟨B⟩ := bounds_of_iss hi
  obtain ⟨χ, hχ, hex⟩ := exists_layers B hf
  choose l hl using hex
  let z (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j
  let r (j : ℕ) := z j / 2
  let R (j : ℕ) := (j : ℝ) + 1
  have hr (j) : 0 < r j := by dsimp [r, z]; positivity
  have hR (j) : 0 < R j := by dsimp [R]; positivity
  let s (j : ℕ) := l (r j) (hr j)
  let b (j : ℕ) := l (R j) (hR j)
  obtain ⟨w, hw, S, hS⟩ := small_layer_sum s
  let u (j : ℕ) := 2 * R j / (b j).margin
  have hu (j) : 0 < u j := div_pos (mul_pos zero_lt_two (hR j)) (b j).positive
  let P (x : Space n) := ∑' j, (u j • (b j).V) x
  have hP : SmoothSum (fun j => u j • (b j).V) P := by
    apply locally_finite_layer_sum (fun j => (b j).smooth.const_smul (u j))
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge (16 * B.beta (‖x‖ + 1) 0)
    refine ⟨N, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < ‖x‖ + 1 by linarith))] with y hy j hj
    have hm := (B.hbeta.1 0 le_rfl).2.1.monotoneOn (norm_nonneg y) (by positivity : 0 ≤ ‖x‖ + 1)
      (le_of_lt hy)
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hv := hl (R j) (hR j) y (by dsimp [R]; linarith)
    change u j * (b j).V y = 0
    rw [show (b j).V y = 0 from hv, mul_zero]
  let V := S + P
  have hV : ContDiff ℝ ∞ V := hS.smooth.add hP.smooth
  have hV0 : V 0 = 0 := by
    have hzero (t : ℝ) (ht : 0 < t) : (l t ht).V 0 = 0 := by
      apply hl
      simp [((B.hbeta.1 0 le_rfl).2.2.1 : B.beta 0 0 = 0), ht.le]
    change S 0 + P 0 = 0
    rw [← (hS.values 0).tsum_eq, ← (hP.values 0).tsum_eq]
    simp [Pi.smul_apply, s, b, hzero]
  have hsb := shell_bounds_of_sum s hw hS
  have hpb := shell_bounds_of_sum b hu hP
  have hSpos (x : Space n) : 0 ≤ S x :=
    (mul_nonneg (hw 0).le ((s 0).nonneg x)).trans (hsb x 0).1
  have hPpos (x : Space n) : 0 ≤ P x :=
    (mul_nonneg (hu 0).le ((b 0).nonneg x)).trans (hpb x 0).1
  have hSd (x : Space n) (d : Space m) (hd : χ ‖d‖ ≤ ‖x‖) : fderiv ℝ S x (f (x, d)) ≤ 0 :=
    ((hsb x 0).2 d hd).trans (mul_nonpos_of_nonneg_of_nonpos (hw 0).le ((s 0).nonincreasing x d hd))
  have hPd (x : Space n) (d : Space m) (hd : χ ‖d‖ ≤ ‖x‖) : fderiv ℝ P x (f (x, d)) ≤ 0 :=
    ((hpb x 0).2 d hd).trans (mul_nonpos_of_nonneg_of_nonpos (hu 0).le ((b 0).nonincreasing x d hd))
  have hder (x v : Space n) : fderiv ℝ V x v = fderiv ℝ S x v + fderiv ℝ P x v := by
    rw [show fderiv ℝ V x = _ from ((hS.smooth.differentiable (by simp) x).hasFDerivAt.add
      (hP.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  obtain ⟨α, hα, hαle, hαj⟩ := radial_minorant (z := z)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun j => pow_le_one₀ (by norm_num) (by norm_num))
    (fun j => mul_pos (hw j) (s j).positive)
  have hbounds (x : Space n) : α ‖x‖ ≤ V x ∧
      ∀ d, χ ‖d‖ ≤ ‖x‖ → fderiv ℝ V x (f (x, d)) ≤ -α ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with hzero | hpos
    · rw [← hzero, hα.1.2.2.1, neg_zero]
      refine ⟨add_nonneg (hSpos x) (hPpos x), fun d hd => ?_⟩
      rw [hzero] at hd
      rw [hder]
      exact add_nonpos (hSd x d hd) (hPd x d hd)
    rcases le_total ‖x‖ 1 with hx | hx
    · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hpos hx
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hlo : r j ≤ ‖x‖ := by simpa [r, z, pow_succ, div_eq_mul_inv] using hj.le
      have hhi : ‖x‖ ≤ 2 * r j := by
        change ‖x‖ ≤ 2 * (z j / 2)
        linarith [show ‖x‖ ≤ z j from hj']
      obtain ⟨hval, hsl⟩ := (s j).shell x hlo hhi
      have hmin := hαj j ‖x‖ hpos.le hj'
      refine ⟨hmin.trans ((mul_le_mul_of_nonneg_left hval (hw j).le).trans
        ((hsb x j).1.trans (le_add_of_nonneg_right (hPpos x)))), ?_⟩
      intro d hd
      rw [hder]
      linarith [(hsb x j).2 d hd, hPd x d hd, mul_le_mul_of_nonneg_left (hsl d hd) (hw j).le]
    · let j := ⌊‖x‖ - 1⌋₊
      have hlo : R j ≤ ‖x‖ := by
        dsimp [R, j]
        linarith [Nat.floor_le (sub_nonneg.mpr hx)]
      have hhi : ‖x‖ ≤ 2 * R j := by
        have hfloor : ‖x‖ - 1 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        change ‖x‖ ≤ 2 * ((j : ℝ) + 1)
        linarith [show (0 : ℝ) ≤ j by positivity]
      obtain ⟨hval, hsl⟩ := (b j).shell x hlo hhi
      have hmul : u j * (b j).margin = 2 * R j := div_mul_cancel₀ _ (b j).positive.ne'
      have hmin := (hαle ‖x‖ hpos.le).trans hhi
      refine ⟨?_, fun d hd => ?_⟩
      · change α ‖x‖ ≤ S x + P x
        linarith [(hpb x j).1, hSpos x, mul_le_mul_of_nonneg_left hval (hu j).le]
      · rw [hder]
        linarith [(hpb x j).2 d hd, hSd x d hd, mul_le_mul_of_nonneg_left (hsl d hd) (hu j).le]
  obtain ⟨k, hk, hub⟩ := exists_radial_gain hV.continuous hV0
  have hk' : IsClassKInf (fun t => k t + t) := by
    refine ⟨⟨hk.1.add continuous_id.continuousOn, fun _ ha _ hb hab => add_lt_add
      (hk.2.1 ha hb hab) hab, by simp [hk.2.2.1], fun _ ht => add_nonneg (hk.2.2.2 _ ht) ht⟩, ?_⟩
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => le_add_of_nonneg_left (hk.2.2.2 t ht)
  refine ⟨V, hV, fun x => add_nonneg (hSpos x) (hPpos x), α, _, α, χ, hα, hk', hα, hχ,
    fun x => ⟨(hbounds x).1, (hub x).trans (le_add_of_nonneg_right (norm_nonneg x))⟩, ?_⟩
  intro x d hd
  rw [inner_gradient_left]
  exact (hbounds x).2 d hd

/-- A `C¹` system `ẋ = f (x, d)` with `f (0, 0) = 0` is input-to-state stable if and only if
it admits a smooth (`C^∞`) ISS-Lyapunov function in implication form; moreover the
implication and dissipation forms are equivalent for the same `V`. The `L∞` norm is the
essential supremum on `[0, ∞)`.

Source: E. D. Sontag and Y. Wang, On Characterizations of the Input-to-State Stability
Property, Systems & Control Letters 24(5) (1995), 351–359,
doi:10.1016/0167-6911(94)00050-6. -/
public theorem input_to_state_stable_iff_iss_lyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 1 f) (hf0 : f (0, 0) = 0) :
    (IsInputToStateStable f ↔ ∃ V, IsISSLyapunov f V) ∧
    ∀ V, IsISSLyapunov f V ↔ IsISSLyapunovDiss f V := by
  refine ⟨⟨issLyapunov_of_stable hf, ?_⟩, isISSLyapunov_iff_diss hf hf0⟩
  rintro ⟨V, hV⟩
  exact isInputToStateStable_of_issLyapunov hf hV

end

end WantedExt.Physics
