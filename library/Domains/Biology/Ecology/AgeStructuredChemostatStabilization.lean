/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Feedback stabilization of the age-structured chemostat

`global_feedback_stabilization` derives the feed and birth activity equations from the age
profiles and proves global asymptotic stability under the dilution feedback. The proof uses
the birth-to-feed ratio to establish attraction and a weighted quadratic Lyapunov function
to establish local exponential decay.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace WantedExt.Biology.AgeStructuredChemostatStabilizationWanted

/-- Feed activity and birth activity are positive and substrate lies strictly between zero and
the feed concentration: `(0, ∞)² × (0, Sin)`. -/
def stateSpace (Sin : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < Sin}

/-- The dilution feedback at a state with feed activity `X = x 0` and substrate `S = x 2`:
`D(X, S) = Dstar μ(S) X / (μ(Sstar) Xstar)`, plus
`δ μ(Sstar)^(-(1 + α)) |μ(S) - μ(Sstar)|^(1 + α)` when `S ≤ Sstar`. Karafyllis, Loko, Krstić
and Chaillet give this law in their Theorem 3, for `δ > 0`, `α ∈ [0, 1)` and an equilibrium
with `Dstar > 0`; unlike the non-age-structured law it has no factor of `b` in the correction
term, and it does not use the birth activity `Y = x 1`. -/
noncomputable def feedback (μ : ℝ → ℝ) (Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  Dstar * μ (x 2) * x 0 / (μ Sstar * Xstar) +
    δ / Real.rpow (μ Sstar) (1 + α) *
      Real.rpow |μ (x 2) - μ Sstar| (1 + α) * (if x 2 ≤ Sstar then 1 else 0)

/-- The closed lumped age-structured chemostat field with growth `μ`, parameters `p₀, q₀, b, γ`
and feedback dilution: `X' = q₀ μ(S) Y - (b + D) X`,
`Y' = p₀ μ(S) Y + γ X - (b + D) Y`, `S' = D (Sin - S) - μ(S) X`, where `D` is the dilution given by
`feedback μ Dstar Xstar Sstar δ α`. -/
noncomputable def closedLoopField (μ : ℝ → ℝ) (p₀ q₀ b γ Sin Dstar Xstar Sstar δ α : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let D := feedback μ Dstar Xstar Sstar δ α x
  ![q₀ * μ (x 2) * x 1 - (b + D) * x 0,
    p₀ * μ (x 2) * x 1 + γ * x 0 - (b + D) * x 1,
    D * (Sin - x 2) - μ (x 2) * x 0]

/-- Feed activity moment `X(t) = ∫₀^∞ q(a) f(t, a) da` of a cell density `f` with weight `q`. -/
noncomputable def feedActivity (q : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0:ℝ), q a * f t a

/-- Birth activity moment `Y(t) = ∫₀^∞ k(a) f(t, a) da` of a cell density `f` with weight `k`. -/
noncomputable def birthActivity (k : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0:ℝ), k a * f t a

open MeasureTheory

private lemma hasDerivAt_ageIntegral {β : ℝ → ℝ} (hc : ContinuousOn β (Ici 0))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, β s) (β a) a := by
  have hca := hc.continuousAt (Ici_mem_nhds ha)
  have hmeas : StronglyMeasurableAtFilter β (𝓝 a) volume :=
    (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi a ha
  apply intervalIntegral.integral_hasDerivAt_right _ hmeas hca
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha.le]
  exact hc.mono fun _ hs ↦ hs.1

private lemma ageMoment {β w q g v : ℝ → ℝ} {b d c : ℝ}
    (hwc : ContinuousOn w (Ici 0)) (hq : IntegrableOn (fun a ↦ q a * g a) (Ici 0))
    (hw : IntegrableOn (fun a ↦ w a * g a) (Ici 0))
    (ht : IntegrableOn (fun a ↦ w a * v a) (Ici 0))
    (hg : ∀ a ∈ Ici 0, DifferentiableAt ℝ g a)
    (hode : ∀ a ∈ Ici 0, v a + deriv g a = -(β a + d) * g a)
    (hwd : ∀ a ∈ Ioi 0, HasDerivAt w ((β a - b) * w a + c * q a) a)
    (hlim : Tendsto (fun a ↦ w a * g a) atTop (𝓝 0)) :
    (∫ a in Ici (0 : ℝ), w a * v a) =
      w 0 * g 0 + c * (∫ a in Ici (0 : ℝ), q a * g a) -
        (b + d) * (∫ a in Ici (0 : ℝ), w a * g a) := by
  let u := fun a ↦ c * (q a * g a) - (b + d) * (w a * g a) - w a * v a
  have hu : IntegrableOn u (Ici 0) := ((hq.const_mul _).sub (hw.const_mul _)).sub ht
  have hderiv (a) (ha : a ∈ Ioi (0 : ℝ)) : HasDerivAt (fun a ↦ w a * g a) (u a) a := by
    apply ((hwd a ha).mul (hg a ha.out.le).hasDerivAt).congr_deriv
    dsimp [u]
    linear_combination w a * hode a ha.out.le
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hwc 0 self_mem_Ici).mul (hg 0 self_mem_Ici).continuousAt.continuousWithinAt)
    hderiv (hu.mono_set Ioi_subset_Ici_self) hlim
  rw [← integral_Ici_eq_integral_Ioi] at heq
  let gq := fun a ↦ c * (q a * g a)
  let gw := fun a ↦ (b + d) * (w a * g a)
  have hiq : IntegrableOn gq (Ici 0) := hq.const_mul _
  have hiw : IntegrableOn gw (Ici 0) := hw.const_mul _
  change (∫ a in Ici 0, ((gq - gw) - (fun y ↦ w y * v y)) a) = _ at heq
  rw [integral_sub' (hiq.sub hiw) ht, integral_sub' hiq hiw] at heq
  dsimp only [gq, gw] at heq
  rw [integral_const_mul, integral_const_mul] at heq
  simp only [Pi.mul_apply] at heq
  linarith only [heq]

private lemma profileDerivs {β k q : ℝ → ℝ} {p₀ q₀ b γ : ℝ}
    (hβ : ContinuousOn β (Ici 0))
    (hq : ∀ a ∈ Ici 0, q a = q₀ * Real.exp ((∫ s in (0 : ℝ)..a, β s) - b * a))
    (hk : ∀ a ∈ Ici 0,
      k a = (p₀ + γ * q₀ * a) * Real.exp ((∫ s in (0 : ℝ)..a, β s) - b * a))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt q ((β a - b) * q a) a ∧
      HasDerivAt k ((β a - b) * k a + γ * q a) a := by
  have he := ((hasDerivAt_ageIntegral hβ ha).sub ((hasDerivAt_id a).const_mul b)).exp
  simp only [mul_one, Pi.sub_apply, id_eq] at he
  constructor
  · rw [hq a ha.le]
    refine ((he.const_mul q₀).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ha] with y hy
    exact hq y hy
  · rw [hk a ha.le, hq a ha.le]
    have hlin := (((hasDerivAt_id a).const_mul (γ * q₀)).const_add p₀)
    refine ((hlin.mul he).congr_deriv (by simp [id]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ha] with y hy
    exact hk y hy

private noncomputable def correction (μ : ℝ → ℝ) (Sstar δ α S : ℝ) : ℝ :=
  δ / Real.rpow (μ Sstar) (1 + α) * Real.rpow |μ (min S Sstar) - μ Sstar| (1 + α)

private lemma feedback_eq_add {μ : ℝ → ℝ} {Dstar Xstar Sstar δ α : ℝ}
    (hα : 0 ≤ α) (x : Fin 3 → ℝ) :
    feedback μ Dstar Xstar Sstar δ α x =
      Dstar * μ (x 2) * x 0 / (μ Sstar * Xstar) + correction μ Sstar δ α (x 2) := by
  by_cases hs : x 2 ≤ Sstar
  · simp [feedback, correction, hs]
  · have hp : 1 + α ≠ 0 := by linarith
    simp [feedback, correction, hs, min_eq_right (le_of_not_ge hs), Real.zero_rpow hp]

private lemma correction_nonneg {μ : ℝ → ℝ} {Sstar δ α S : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 ≤ μ Sstar) : 0 ≤ correction μ Sstar δ α S :=
  mul_nonneg (div_nonneg hδ (Real.rpow_nonneg hm _)) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma locallyLipschitz_mul {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x ↦ f x * g x) :=
  (by fun_prop : ContDiff ℝ 1 (fun y : ℝ × ℝ ↦ y.1 * y.2)).locallyLipschitz.comp
    (hf.prodMk hg)

private lemma locallyLipschitz_growth {μ : ℝ → ℝ} (hμ : ContDiffOn ℝ 1 μ (Ici 0)) :
    LocallyLipschitz (fun s ↦ μ (max 0 s)) := by
  have hm := (ContDiffOn.locallyLipschitzOn (convex_Ici (0 : ℝ)) hμ).restrict
  have hclamp : LipschitzWith 1 (fun x : ℝ ↦ (⟨max 0 x, le_max_left _ _⟩ : Ici (0 : ℝ))) := by
    have h := (LipschitzWith.const (α := ℝ) (0 : ℝ)).max LipschitzWith.id
    intro x y
    simpa only [Subtype.edist_eq, max_eq_right (show (0 : ℝ≥0) ≤ 1 from zero_le), id_eq] using h x y
  exact hm.comp hclamp.locallyLipschitz

private lemma locallyLipschitz_correction {μ : ℝ → ℝ} {Sstar δ α : ℝ}
    (hμ : LocallyLipschitz μ) (hα : 0 ≤ α) :
    LocallyLipschitz (correction μ Sstar δ α) := by
  have hp : LocallyLipschitz (fun x : ℝ ↦ Real.rpow |x| (1 + α)) := by
    rcases eq_or_lt_of_le hα with h | h
    · simpa [← h, Real.rpow_one, ← Real.norm_eq_abs] using
        (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)).locallyLipschitz
    · simpa [Real.norm_eq_abs] using
        (contDiff_norm_rpow (E := ℝ) (p := 1 + α) (by linarith)).locallyLipschitz
  exact locallyLipschitz_mul (LocallyLipschitz.const _)
    (hp.comp ((hμ.comp (LocallyLipschitz.id.min_const Sstar)).sub (LocallyLipschitz.const _)))

private lemma locallyLipschitz_feedback {μ : ℝ → ℝ} {Dstar Xstar Sstar δ α : ℝ}
    (hμ : LocallyLipschitz μ) (hα : 0 ≤ α) :
    LocallyLipschitz (feedback μ Dstar Xstar Sstar δ α) := by
  have he (i : Fin 3) : LocallyLipschitz (fun x : Fin 3 → ℝ ↦ x i) :=
    (LipschitzWith.eval (i := i)).locallyLipschitz
  have hbase : LocallyLipschitz
      (fun x : Fin 3 → ℝ ↦ Dstar * μ (x 2) * x 0 / (μ Sstar * Xstar)) := by
    simp only [div_eq_mul_inv]
    exact locallyLipschitz_mul
      (locallyLipschitz_mul (locallyLipschitz_mul (LocallyLipschitz.const _) (hμ.comp (he 2)))
        (he 0)) (LocallyLipschitz.const _)
  have heq : feedback μ Dstar Xstar Sstar δ α =
      fun x ↦ Dstar * μ (x 2) * x 0 / (μ Sstar * Xstar) + correction μ Sstar δ α (x 2) :=
    funext (feedback_eq_add hα)
  rw [heq]
  exact hbase.add ((locallyLipschitz_correction hμ hα).comp (he 2))

private lemma locallyLipschitz_vec {E : Type*} [PseudoMetricSpace E] {f g h : E → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hh : LocallyLipschitz h) :
    LocallyLipschitz (fun x ↦ ![f x, g x, h x]) := by
  have hv : ContDiff ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ ![y.1, y.2.1, y.2.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.1)
      fun_prop
    · change ContDiff ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.1)
      fun_prop
    · change ContDiff ℝ 1 (fun y : ℝ × ℝ × ℝ ↦ y.2.2)
      fun_prop
  exact hv.locallyLipschitz.comp (hf.prodMk (hg.prodMk hh))

private lemma locallyLipschitz_field {μ : ℝ → ℝ}
    {p₀ q₀ b γ Sin Dstar Xstar Sstar δ α : ℝ} (hμ : LocallyLipschitz μ) (hα : 0 ≤ α) :
    LocallyLipschitz (closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α) := by
  have he (i : Fin 3) : LocallyLipschitz (fun x : Fin 3 → ℝ ↦ x i) :=
    (LipschitzWith.eval (i := i)).locallyLipschitz
  have hm := hμ.comp (he 2)
  have hd : LocallyLipschitz (feedback μ Dstar Xstar Sstar δ α) :=
    locallyLipschitz_feedback hμ hα
  have hb := (LocallyLipschitz.const b).add hd
  exact locallyLipschitz_vec
    ((locallyLipschitz_mul (locallyLipschitz_mul (LocallyLipschitz.const q₀) hm) (he 1)).sub
      (locallyLipschitz_mul hb (he 0)))
    (((locallyLipschitz_mul (locallyLipschitz_mul (LocallyLipschitz.const p₀) hm) (he 1)).add
      (locallyLipschitz_mul (LocallyLipschitz.const γ) (he 0))).sub
      (locallyLipschitz_mul hb (he 1)))
    ((locallyLipschitz_mul hd ((LocallyLipschitz.const Sin).sub (he 2))).sub
      (locallyLipschitz_mul hm (he 0)))

-- The coordinates are normalized feed activity, the normalized birth-to-feed ratio, and substrate.
private noncomputable def normalizedField (m R : ℝ → ℝ) (B D l Sstar Sin : ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let u := x 0
  let r := x 1
  let s := x 2
  ![u * (B * m s * r - (B - D) - D * m s * u - R s),
    B * (m s * r * (1 - l - r) + l),
    D * m s * u * (Sstar - s) + R s * (Sin - s)]

set_option maxHeartbeats 1000000 in
-- Elaboration of the polynomial field expands the three coordinate maps.
private lemma locallyLipschitz_normalizedField {m R : ℝ → ℝ} {B D l Sstar Sin : ℝ}
    (hm : LocallyLipschitz m) (hR : LocallyLipschitz R) :
    LocallyLipschitz (normalizedField m R B D l Sstar Sin) := by
  let P := fun y : (Fin 3 → ℝ) × ℝ × ℝ ↦
    ![y.1 0 * (B * y.2.1 * y.1 1 - (B - D) - D * y.2.1 * y.1 0 - y.2.2),
      B * (y.2.1 * y.1 1 * (1 - l - y.1 1) + l),
      D * y.2.1 * y.1 0 * (Sstar - y.1 2) + y.2.2 * (Sin - y.1 2)]
  have hp : ContDiff ℝ 1 P := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun y : (Fin 3 → ℝ) × ℝ × ℝ ↦
        y.1 0 * (B * y.2.1 * y.1 1 - (B - D) - D * y.2.1 * y.1 0 - y.2.2))
      fun_prop
    · change ContDiff ℝ 1 (fun y : (Fin 3 → ℝ) × ℝ × ℝ ↦
        B * (y.2.1 * y.1 1 * (1 - l - y.1 1) + l))
      fun_prop
    · change ContDiff ℝ 1 (fun y : (Fin 3 → ℝ) × ℝ × ℝ ↦
        D * y.2.1 * y.1 0 * (Sstar - y.1 2) + y.2.2 * (Sin - y.1 2))
      fun_prop
  have he : LocallyLipschitz (fun x : Fin 3 → ℝ ↦ x 2) :=
    (LipschitzWith.eval (i := (2 : Fin 3))).locallyLipschitz
  exact hp.locallyLipschitz.comp (LocallyLipschitz.id.prodMk ((hm.comp he).prodMk (hR.comp he)))

set_option maxHeartbeats 1000000 in
-- The inward-face inequalities use real arithmetic with the box constants.
private lemma exists_normalized {m R : ℝ → ℝ} {B D l Sstar Sin : ℝ}
    (hml : LocallyLipschitz m) (hRl : LocallyLipschitz R) (hB : 0 < B) (hD : 0 < D)
    (hBD : D ≤ B) (hl : 0 ≤ l) (hl1 : l < 1) (hS : 0 < Sstar) (hSin : Sstar < Sin)
    (hm : ∀ s > 0, 0 < m s) (hR : ∀ s, 0 ≤ R s) (hR0 : ∀ s ≥ Sstar, R s = 0)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ stateSpace Sin) :
    ∃ (x : ℝ → Fin 3 → ℝ) (rlo rhi : ℝ),
      x 0 = x₀ ∧ 0 < rlo ∧
      (∀ t ≥ 0, HasDerivAt x (normalizedField m R B D l Sstar Sin (x t)) t) ∧
      ∀ t ≥ 0, 0 < x t 0 ∧ x t 1 ∈ Icc rlo rhi ∧
        x t 2 ∈ Icc (min (x₀ 2) Sstar) (max (x₀ 2) Sstar) := by
  let lo := min (x₀ 2) Sstar
  let hi := max (x₀ 2) Sstar
  have hlo : 0 < lo := lt_min hx₀.2.2.1 hS
  have hhi : hi < Sin := max_lt hx₀.2.2.2 hSin
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hlohi) hml.continuous.continuousOn
  have hms := hm s (hlo.trans_le hs.1)
  let rlo := min (x₀ 1) (1 - l)
  let rhi := max (x₀ 1) (1 + l / m s)
  let U := max (x₀ 0) (B * rhi / D)
  let lower : Fin 3 → ℝ := ![0, rlo, lo]
  let upper : Fin 3 → ℝ := ![U, rhi, hi]
  have hrlo : 0 < rlo := lt_min hx₀.2.1 (by linarith)
  have hrhi : 1 ≤ rhi := (le_add_of_nonneg_right (div_nonneg hl hms.le)).trans (le_max_right _ _)
  have hxbox : x₀ ∈ Icc lower upper := by
    constructor
    · intro i
      fin_cases i
      · exact hx₀.1.le
      · exact min_le_left _ _
      · exact min_le_left _ _
    · intro i
      fin_cases i <;> exact le_max_left _ _
  have hbox : lower ≤ upper := hxbox.1.trans hxbox.2
  have hf := locallyLipschitz_normalizedField (B := B) (D := D) (l := l) (Sstar := Sstar)
    (Sin := Sin) hml hRl
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc lower upper)) hf.locallyLipschitzOn
  have hin (y : Fin 3 → ℝ) (hy : y ∈ Icc lower upper) (i : Fin 3) :
      (y i = lower i → 0 ≤ normalizedField m R B D l Sstar Sin y i) ∧
      (y i = upper i → normalizedField m R B D l Sstar Sin y i ≤ 0) := by
    have hu : 0 ≤ y 0 := hy.1 0
    have hru : y 1 ≤ rhi := hy.2 1
    have hys : y 2 ∈ Icc lo hi := ⟨hy.1 2, hy.2 2⟩
    have hym : m s ≤ m (y 2) := hmin hys
    have hym0 := hms.trans_le hym
    fin_cases i
    · change (y 0 = 0 → 0 ≤ _) ∧ (y 0 = U → _ ≤ 0)
      constructor
      · intro h
        simp [normalizedField, h]
      · intro h
        change y 0 * (B * m (y 2) * y 1 - (B - D) -
          D * m (y 2) * y 0 - R (y 2)) ≤ 0
        apply mul_nonpos_of_nonneg_of_nonpos hu
        have hU := (div_le_iff₀ hD).1 (le_max_right (x₀ 0) (B * rhi / D))
        have h1 : B * y 1 ≤ D * y 0 := by
          rw [h]
          linarith [mul_le_mul_of_nonneg_left hru hB.le]
        nlinarith [mul_nonneg hym0.le (sub_nonneg.2 h1), hR (y 2)]
    · change (y 1 = rlo → 0 ≤ _) ∧ (y 1 = rhi → _ ≤ 0)
      constructor
      · intro h
        change 0 ≤ B * (m (y 2) * y 1 * (1 - l - y 1) + l)
        rw [h]
        exact mul_nonneg hB.le (add_nonneg
          (mul_nonneg (mul_nonneg hym0.le hrlo.le) (sub_nonneg.2 (min_le_right _ _))) hl)
      · intro h
        change B * (m (y 2) * y 1 * (1 - l - y 1) + l) ≤ 0
        rw [h]
        apply mul_nonpos_of_nonneg_of_nonpos hB.le
        have hh := (div_le_iff₀ hms).1
          (show l / m s ≤ rhi - 1 by linarith [le_max_right (x₀ 1) (1 + l / m s)])
        have h1 : l ≤ m (y 2) * (rhi - 1) := by
          calc
            l ≤ m s * (rhi - 1) := by linarith
            _ ≤ m (y 2) * (rhi - 1) :=
              mul_le_mul_of_nonneg_right hym (sub_nonneg.2 hrhi)
        have h2 : m (y 2) ≤ m (y 2) * rhi := by
          simpa using mul_le_mul_of_nonneg_left hrhi hym0.le
        nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hrhi),
          mul_nonneg (mul_nonneg hym0.le (zero_le_one.trans hrhi)) hl]
    · change (y 2 = lo → 0 ≤ _) ∧ (y 2 = hi → _ ≤ 0)
      constructor
      · intro h
        change 0 ≤ D * m (y 2) * y 0 * (Sstar - y 2) + R (y 2) * (Sin - y 2)
        rw [h]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hD.le (hm lo hlo).le) hu)
            (sub_nonneg.2 (min_le_right _ _)))
          (mul_nonneg (hR lo) (sub_nonneg.2 (hlohi.trans hhi.le)))
      · intro h
        change D * m (y 2) * y 0 * (Sstar - y 2) + R (y 2) * (Sin - y 2) ≤ 0
        rw [h, hR0 hi (le_max_right _ _), zero_mul, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hD.le (hm hi (hlo.trans_le hlohi)).le) hu)
          (sub_nonpos.2 (le_max_right _ _))
  obtain ⟨x, hx, hb, hd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    hbox hK hin 0 hxbox
  have hc : ContinuousOn (fun t ↦ B * m (x t 2) * x t 1 - (B - D) -
      D * m (x t 2) * x t 0 - R (x t 2)) (Ici 0) := by
    have hxc : ContinuousOn x (Ici 0) := fun t ht ↦
      (hd t ht).continuousAt.continuousWithinAt
    have hco (i : Fin 3) : ContinuousOn (fun t ↦ x t i) (Ici 0) :=
      (continuous_apply i).comp_continuousOn hxc
    exact ((((continuousOn_const.mul (hml.continuous.comp_continuousOn (hco 2))).mul
      (hco 1)).sub continuousOn_const).sub
      ((continuousOn_const.mul (hml.continuous.comp_continuousOn (hco 2))).mul (hco 0))).sub
      (hRl.continuous.comp_continuousOn (hco 2))
  refine ⟨x, rlo, rhi, hx, hrlo, hd, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · apply MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul hc _ _ ht
    · intro j hj
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
        |>.hasFDerivAt.comp_hasDerivAt j (hd j hj)
      exact (h.congr_deriv (by simp [normalizedField]; ring)).hasDerivWithinAt
    · rw [hx]
      exact hx₀.1
  · exact ⟨(hb t ht).1 1, (hb t ht).2 1⟩
  · exact ⟨(hb t ht).1 2, (hb t ht).2 2⟩

private lemma tendsto_relaxation {u a g : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hu : ∀ t ≥ 0, HasDerivAt u (-a t * (u t - L) + g t) t)
    (ha : ∀ᶠ t in atTop, c ≤ a t) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (Metric.tendsto_nhds.1 hg (c * (ε / 4)) (by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ha.and hsmall)
  let t₀ := max T 0
  have hcε : 0 < c * (ε / 4) := by positivity
  have hb (t : ℝ) (ht : t₀ < t) :
      0 ≤ t ∧ c ≤ a t ∧ |g t| < c * (ε / 4) := by
    obtain ⟨ha', hg'⟩ := hT t ((le_max_left T 0).trans ht.le)
    exact ⟨(le_max_right T 0).trans ht.le, ha', by simpa [Real.dist_eq] using hg'⟩
  have hup := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le
    (L := L + ε / 2) hcε (fun t ht ↦ hu t (hb t ht).1) (by
      intro t ht hut
      obtain ⟨-, hat, hgt⟩ := hb t ht
      have h1 := mul_le_mul_of_nonneg_right hat (show 0 ≤ u t - L by linarith)
      have h2 := mul_le_mul_of_nonneg_left (show ε / 2 ≤ u t - L by linarith) hc.le
      nlinarith [(abs_lt.1 hgt).2])
  have hlo := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
    (L := L - ε / 2) hcε (fun t ht ↦ hu t (hb t ht).1) (by
      intro t ht hut
      obtain ⟨-, hat, hgt⟩ := hb t ht
      have h1 := mul_le_mul_of_nonneg_right hat (show 0 ≤ L - u t by linarith)
      have h2 := mul_le_mul_of_nonneg_left (show ε / 2 ≤ L - u t by linarith) hc.le
      nlinarith [(abs_lt.1 hgt).1])
  filter_upwards [hup, hlo] with t h₁ h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma derivative_limit_zero {u v : ℝ → ℝ} {a b L : ℝ}
    (hu : ∀ t ≥ 0, HasDerivAt u (v t) t) (hb : ∀ t ≥ 0, u t ∈ Icc a b)
    (hlim : Tendsto v atTop (𝓝 L)) : L = 0 := by
  rcases lt_trichotomy L 0 with hn | h | hp
  · obtain ⟨T, hT⟩ := eventually_atTop.1
      (hlim.eventually (Iio_mem_nhds (show L < L / 2 by linarith)))
    have hh := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le
      (t₀ := max T 0) (L := a - 1) (c := -(L / 2)) (by linarith)
      (fun t ht ↦ hu t ((le_max_right T 0).trans ht.le))
      (fun t ht _ ↦ by simpa only [neg_neg] using (hT t ((le_max_left T 0).trans ht.le)).le)
    obtain ⟨t, h, ht⟩ := (hh.and (eventually_ge_atTop (0 : ℝ))).exists
    linarith [(hb t ht).1]
  · exact h
  · obtain ⟨T, hT⟩ := eventually_atTop.1
      (hlim.eventually (Ioi_mem_nhds (show L / 2 < L by linarith)))
    have hh := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
      (t₀ := max T 0) (L := b + 1) (c := L / 2) (by positivity)
      (fun t ht ↦ hu t ((le_max_right T 0).trans ht.le))
      (fun t ht _ ↦ (hT t ((le_max_left T 0).trans ht.le)).le)
    obtain ⟨t, h, ht⟩ := (hh.and (eventually_ge_atTop (0 : ℝ))).exists
    linarith [(hb t ht).2]

private lemma root_ratio {m l : ℝ} (hm : 0 < m) (hl : 0 ≤ l) (hl1 : l < 1) :
    ∃ ρ : ℝ, 1 - l ≤ ρ ∧
      (∀ r : ℝ, m * r * (1 - l - r) + l = m * (ρ - r) * (r + ρ - (1 - l))) ∧
      min m 1 ≤ m * ρ := by
  let d := (1 - l) ^ 2 + 4 * l / m
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let ρ := (1 - l + Real.sqrt d) / 2
  have hr : 1 - l ≤ ρ := by
    have hs : (1 - l) ^ 2 ≤ d := le_add_of_nonneg_right (by positivity)
    have h := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by linarith : 0 ≤ 1 - l)] at h
    dsimp [ρ]
    linarith
  have heq : ρ * (ρ - (1 - l)) = l / m := by
    have hs := Real.sq_sqrt hd
    dsimp only [ρ]
    change Real.sqrt d ^ 2 = (1 - l) ^ 2 + 4 * l / m at hs
    linear_combination hs / 4
  have hf (r : ℝ) : m * r * (1 - l - r) + l =
      m * (ρ - r) * (r + ρ - (1 - l)) := by
    linear_combination -m * heq + (div_mul_cancel₀ l hm.ne').symm
  refine ⟨ρ, hr, hf, ?_⟩
  have hroot (r : ℝ) (hpos : 0 < r) (h : 0 ≤ m * r * (1 - l - r) + l) : r ≤ ρ := by
    rw [hf, mul_assoc] at h
    have h1 : 0 ≤ (ρ - r) * (r + ρ - (1 - l)) := nonneg_of_mul_nonneg_right h hm
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 (by linarith))
  by_cases h : m ≤ 1
  · rw [min_eq_left h]
    have h1 := hroot 1 zero_lt_one (by nlinarith [mul_nonneg hl (sub_nonneg.2 h)])
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  · have h1m : 1 ≤ m := le_of_not_ge h
    have hpos : 0 < 1 / m := by positivity
    have hmul : m * (1 / m) = 1 := by field_simp
    have h1 := hroot (1 / m) hpos (by
      rw [hmul, one_mul]
      have := (div_le_iff₀ hm).2 (by simpa using h1m : (1 : ℝ) ≤ 1 * m)
      linarith)
    rw [min_eq_right h1m, ← hmul]
    exact mul_le_mul_of_nonneg_left h1 hm.le

private lemma C_implies_growth {b D l φ z : ℝ} (hD : 0 < D)
    (hl : 0 ≤ l) (hφ : 1 < φ)
    (h : (b - l * (b + D) / 2) * z + (1 + l) * l ^ 2 * φ * (b + D) ^ 2 /
      (4 * D) * z ^ 2 < D * (1 - 1 / (4 * (1 + l) * φ))) : b * z < D := by
  let K := (1 + l) * φ
  let w := l * (b + D) * z
  have hK : 0 < K := by dsimp [K]; positivity
  have heq : (b - l * (b + D) / 2) * z +
      (1 + l) * l ^ 2 * φ * (b + D) ^ 2 / (4 * D) * z ^ 2 -
      D * (1 - 1 / (4 * (1 + l) * φ)) =
      b * z - D + (K * w - D) ^ 2 / (4 * D * K) := by
    dsimp [K, w]
    field_simp
    ring
  have hn := div_nonneg (sq_nonneg (K * w - D)) (by positivity : 0 ≤ 4 * D * K)
  linarith

set_option maxHeartbeats 1000000 in
-- The limit argument combines the substrate, ratio and reciprocal equations.
private lemma normalized_attracts {m R : ℝ → ℝ} {B D l Sstar Sin : ℝ}
    (hm : Continuous m) (hR : Continuous R) (hB : 0 < B) (hD : 0 < D)
    (hl : 0 ≤ l) (hl1 : l < 1) (hS : 0 < Sstar) (hSin : Sstar < Sin)
    (hmp : ∀ s > 0, 0 < m s) (hm1 : m Sstar = 1) (hRp : ∀ s, 0 ≤ R s)
    (hR0 : ∀ s ≥ Sstar, R s = 0) (hRe : ∀ s < Sstar, R s = 0 → m s = 1)
    (hC : ∀ s ∈ Icc Sstar Sin, (B - D) * (1 / m s - 1) < D)
    {x : ℝ → Fin 3 → ℝ} {rlo rhi : ℝ} (hrlo : 0 < rlo)
    (hd : ∀ t ≥ 0, HasDerivAt x (normalizedField m R B D l Sstar Sin (x t)) t)
    (hb : ∀ t ≥ 0, 0 < x t 0 ∧ x t 1 ∈ Icc rlo rhi ∧
      x t 2 ∈ Icc (min (x 0 2) Sstar) (max (x 0 2) Sstar))
    (hinit : 0 < x 0 2 ∧ x 0 2 < Sin) :
    Tendsto x atTop (𝓝 ![(1 : ℝ), 1, Sstar]) := by
  let u := fun t ↦ x t 0
  let r := fun t ↦ x t 1
  let s := fun t ↦ x t 2
  let lo := min (s 0) Sstar
  let hi := max (s 0) Sstar
  have hlo : 0 < lo := lt_min hinit.1 hS
  have hhi : hi < Sin := max_lt hinit.2 hSin
  have hu (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt u (u t * (B * m (s t) * r t - (B - D) - D * m (s t) * u t - R (s t))) t :=
    hasDerivAt_pi.1 (hd t ht) 0
  have hr (t : ℝ) (ht : 0 ≤ t) : HasDerivAt r
      (B * (m (s t) * r t * (1 - l - r t) + l)) t := hasDerivAt_pi.1 (hd t ht) 1
  have hs (t : ℝ) (ht : 0 ≤ t) : HasDerivAt s
      (D * m (s t) * u t * (Sstar - s t) + R (s t) * (Sin - s t)) t :=
    hasDerivAt_pi.1 (hd t ht) 2
  have hsB : ∀ t ≥ 0, s t ∈ Icc lo hi := fun t ht ↦ (hb t ht).2.2
  have hsp (t : ℝ) (ht : 0 ≤ t) : 0 < s t := hlo.trans_le (hsB t ht).1
  have hsf (t : ℝ) (ht : 0 ≤ t) : s t < Sin := (hsB t ht).2.trans_lt hhi
  have hsc : ContinuousOn s (Ici 0) := fun t ht ↦ (hs t ht).continuousAt.continuousWithinAt
  obtain ⟨z, hz⟩ : ∃ z, Tendsto s atTop (𝓝 z) := by
    let sclip := fun t : ℝ ↦ s (max 0 t)
    have hsclip : ∀ t, sclip t ∈ Icc lo hi := fun t ↦ hsB _ (le_max_left _ _)
    have he : sclip =ᶠ[atTop] s := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [sclip, max_eq_right ht]
    rcases le_total (s 0) Sstar with h | h
    · have hmono : MonotoneOn s (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) hsc
          (fun t ht ↦ (hs t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hs t ht0).deriv]
        have hh := (hsB t ht0).2
        change s t ≤ max (s 0) Sstar at hh
        rw [max_eq_right h] at hh
        exact add_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg hD.le (hmp _ (hsp t ht0)).le) (hb t ht0).1.le)
          (sub_nonneg.2 hh)) (mul_nonneg (hRp _) (sub_nonneg.2 (hsf t ht0).le))
      exact ⟨_, (tendsto_atTop_ciSup (f := sclip)
        (fun a b hab ↦ hmono (le_max_left _ _) (le_max_left _ _) (max_le_max_left 0 hab))
        ⟨hi, fun _ ⟨t, ht⟩ ↦ ht ▸ (hsclip t).2⟩).congr' he⟩
    · have hmono : AntitoneOn s (Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici _) hsc
          (fun t ht ↦ (hs t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        have hh := (hsB t ht0).1
        change min (s 0) Sstar ≤ s t at hh
        rw [min_eq_right h] at hh
        rw [(hs t ht0).deriv, hR0 _ hh, zero_mul, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hD.le (hmp _ (hsp t ht0)).le) (hb t ht0).1.le)
          (sub_nonpos.2 hh)
      exact ⟨_, (tendsto_atTop_ciInf (f := sclip)
        (fun a b hab ↦ hmono (le_max_left _ _) (le_max_left _ _) (max_le_max_left 0 hab))
        ⟨lo, fun _ ⟨t, ht⟩ ↦ ht ▸ (hsclip t).1⟩).congr' he⟩
  have hzB : z ∈ Icc lo hi := isClosed_Icc.mem_of_tendsto hz
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsB t ht)
  have hmz := hmp z (hlo.trans_le hzB.1)
  have hzm := hm.continuousAt.tendsto.comp hz
  have hzR := hR.continuousAt.tendsto.comp hz
  have hzR0 : R z = 0 := by
    by_cases h : Sstar ≤ z
    · exact hR0 _ h
    · have hzlt : z < Sstar := lt_of_not_ge h
      have hsz : ∀ᶠ t in atTop, s t < Sstar := hz.eventually (Iio_mem_nhds hzlt)
      by_contra hn
      have hlim := hzR.mul (tendsto_const_nhds (x := Sin) |>.sub hz)
      have hp : 0 < R z * (Sin - z) :=
        mul_pos (lt_of_le_of_ne (hRp _) (Ne.symm hn)) (sub_pos.2 (hzB.2.trans_lt hhi))
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hsz.and
        (hlim.eventually (Ioi_mem_nhds (half_lt_self hp))))
      have hh := MathlibExt.Analysis.ODE.BarrierDissipation.eventually_ge_of_deriv_ge
        (t₀ := max T 0) (L := hi + 1) (c := R z * (Sin - z) / 2) (by positivity)
        (fun t ht ↦ hs t ((le_max_right T 0).trans ht.le)) (by
          intro t ht _
          have ht0 := (le_max_right T 0).trans ht.le
          obtain ⟨hts, htR⟩ := hT t ((le_max_left T 0).trans ht.le)
          exact htR.le.trans (le_add_of_nonneg_left (mul_nonneg
            (mul_nonneg (mul_nonneg hD.le (hmp _ (hsp t ht0)).le) (hb t ht0).1.le)
            (sub_nonneg.2 hts.le))))
      obtain ⟨t, ht', ht⟩ := (hh.and (eventually_ge_atTop (0 : ℝ))).exists
      linarith [(hsB t ht).2]
  obtain ⟨ρ, hρ, hroot, hρmin⟩ := root_ratio hmz hl hl1
  let a := fun t ↦ B * m (s t) * (r t + ρ - (1 - l))
  have har : ∀ᶠ t in atTop, B * (m z / 2) * rlo ≤ a t := by
    filter_upwards [hzm.eventually (Ioi_mem_nhds (half_lt_self hmz)),
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left ht.le hB.le
    · linarith [(hb t ht0).2.1.1]
    · exact hrlo.le
    · exact mul_nonneg hB.le (hmp _ (hsp t ht0)).le
  have hgr : Tendsto (fun t ↦ B * l * (1 - m (s t) / m z)) atTop (𝓝 0) := by
    simpa [hmz.ne'] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hzm.div_const (m z))).const_mul (B * l)
  have hrρ : Tendsto r atTop (𝓝 ρ) :=
    tendsto_relaxation (by positivity : 0 < B * (m z / 2) * rlo) (fun t ht ↦
      (hr t ht).congr_deriv (by
        dsimp [a]
        have hm' : (m (s t) / m z) * m z = m (s t) := div_mul_cancel₀ _ hmz.ne'
        linear_combination B * (m (s t) / m z) * hroot (r t) +
          (B * (r t * (1 - l - r t) - (ρ - r t) * (r t + ρ - (1 - l)))) * hm'.symm)) har hgr
  let A := fun t ↦ B * m (s t) * r t - (B - D) - R (s t)
  let A₀ := B * m z * ρ - (B - D)
  have hA : Tendsto A atTop (𝓝 A₀) := by
    simpa [A, A₀, hzR0] using ((hzm.const_mul B).mul hrρ).sub_const (B - D) |>.sub hzR
  have hA₀ : 0 < A₀ := by
    have hmin : B - D < B * min (m z) 1 := by
      rw [mul_min_of_nonneg _ _ hB.le, lt_min_iff]
      refine ⟨?_, by linarith⟩
      by_cases h : Sstar ≤ z
      · have hh := hC z ⟨h, hzB.2.trans hhi.le⟩
        have hh' := mul_lt_mul_of_pos_right hh hmz
        have he : (1 / m z - 1) * m z = 1 - m z := by
          rw [sub_mul, div_mul_cancel₀ _ hmz.ne', one_mul]
        rw [mul_assoc, he] at hh'
        nlinarith
      · rw [hRe _ (lt_of_not_ge h) hzR0, mul_one]
        linarith
    have hh := mul_le_mul_of_nonneg_left hρmin hB.le
    dsimp [A₀]
    linarith
  -- The reciprocal of the feed activity satisfies a linear relaxation equation.
  let w := fun t ↦ (u t)⁻¹
  let w₀ := D * m z / A₀
  have hw₀ : 0 < w₀ := by dsimp [w₀]; positivity
  have hw : Tendsto w atTop (𝓝 w₀) := by
    apply tendsto_relaxation (c := A₀ / 2) (half_pos hA₀)
      (a := A) (g := fun t ↦ D * m (s t) - A t * w₀)
    · intro t ht
      refine ((hu t ht).inv (hb t ht).1.ne').congr_deriv ?_
      dsimp [w, A]
      have hn : u t ≠ 0 := (hb t ht).1.ne'
      field_simp
      ring
    · exact (hA.eventually (Ioi_mem_nhds (half_lt_self hA₀))).mono fun _ h ↦ h.le
    · have he : D * m z - A₀ * w₀ = 0 := by
        dsimp [w₀]
        field_simp
        ring
      simpa only [he, Function.comp_apply] using (hzm.const_mul D).sub (hA.mul_const w₀)
  have hu₀ : Tendsto u atTop (𝓝 w₀⁻¹) := by
    simpa [w, inv_inv] using hw.inv₀ hw₀.ne'
  have hs0 := derivative_limit_zero hs hsB
    ((((hzm.const_mul D).mul hu₀).mul (tendsto_const_nhds.sub hz)).add
      (hzR.mul (tendsto_const_nhds.sub hz)))
  have hzstar : z = Sstar := by
    have hp : 0 < D * m z * w₀⁻¹ := by positivity
    rw [hzR0, zero_mul, add_zero, mul_eq_zero] at hs0
    exact (sub_eq_zero.1 (hs0.resolve_left hp.ne')).symm
  have hρ1 : ρ = 1 := by
    have he := hroot 1
    rw [hzstar, hm1] at he
    have hp : 0 < 1 + ρ - (1 - l) := by linarith
    have he' : (1 - ρ) * (1 + ρ - (1 - l)) = 0 := by linarith
    exact (sub_eq_zero.1 ((mul_eq_zero.mp he').resolve_right hp.ne')).symm
  have hw1 : w₀ = 1 := by
    dsimp [w₀, A₀]
    rw [hzstar, hm1, hρ1]
    have he : B * 1 * 1 - (B - D) = D := by ring
    rw [he, mul_one, div_self hD.ne']
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · change Tendsto u atTop (𝓝 1)
    simpa [hw1] using hu₀
  · change Tendsto r atTop (𝓝 1)
    simpa [hρ1] using hrρ
  · change Tendsto s atTop (𝓝 Sstar)
    simpa [hzstar] using hz

private noncomputable def physical (Xstar Ystar : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Xstar * z 0, Ystar * z 0 * z 1, z 2]

private noncomputable def coordinates (Xstar Ystar : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / Xstar, (x 1 / Ystar) / (x 0 / Xstar), x 2]

private lemma physical_coordinates {Xstar Ystar : ℝ} (hX : Xstar ≠ 0) (hY : Ystar ≠ 0)
    {x : Fin 3 → ℝ} (hx : x 0 ≠ 0) : physical Xstar Ystar (coordinates Xstar Ystar x) = x := by
  ext i
  fin_cases i
  · change Xstar * (x 0 / Xstar) = x 0
    field_simp
  · change Ystar * (x 0 / Xstar) * (x 1 / Ystar / (x 0 / Xstar)) = x 1
    field_simp
  · rfl

set_option maxHeartbeats 1000000 in
-- The coordinate change requires expanding and comparing the three derivatives.
private lemma hasDerivAt_physical {μ m R : ℝ → ℝ}
    {p₀ q₀ b γ Sin Dstar Xstar Ystar Sstar δ α l : ℝ}
    (hα : 0 ≤ α) (hμ : μ Sstar ≠ 0) (hX : Xstar ≠ 0)
    (h₁ : q₀ * μ Sstar * Ystar = (b + Dstar) * Xstar)
    (h₂ : p₀ * μ Sstar = (1 - l) * (b + Dstar))
    (h₃ : γ * Xstar = l * (b + Dstar) * Ystar)
    (h₄ : μ Sstar * Xstar = Dstar * (Sin - Sstar))
    {z : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hm : μ Sstar * m (z t 2) = μ (z t 2))
    (hR : R (z t 2) = correction μ Sstar δ α (z t 2))
    (hd : HasDerivAt z (normalizedField m R (b + Dstar) Dstar l Sstar Sin (z t)) t) :
    HasDerivAt (fun t ↦ physical Xstar Ystar (z t))
      (closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α (physical Xstar Ystar (z t))) t := by
  let u := z t 0
  let r := z t 1
  let s := z t 2
  let d := Dstar * m s * u + R s
  have hdil : feedback μ Dstar Xstar Sstar δ α (physical Xstar Ystar (z t)) = d := by
    rw [feedback_eq_add hα]
    change Dstar * μ s * (Xstar * u) / (μ Sstar * Xstar) +
      correction μ Sstar δ α s = d
    rw [← hR, ← hm]
    dsimp [d, u, s]
    field_simp
  have hdu : HasDerivAt (fun t ↦ z t 0) (u * ((b + Dstar) * m s * r - (b + d))) t := by
    apply (hasDerivAt_pi.1 hd 0).congr_deriv
    change u * ((b + Dstar) * m s * r - (b + Dstar - Dstar) -
      Dstar * m s * u - R s) = _
    dsimp only [d]
    ring
  have hdr : HasDerivAt (fun t ↦ z t 1) ((b + Dstar) * (m s * r * (1 - l - r) + l)) t :=
    hasDerivAt_pi.1 hd 1
  have hds : HasDerivAt (fun t ↦ z t 2)
      (Dstar * m s * u * (Sstar - s) + R s * (Sin - s)) t := hasDerivAt_pi.1 hd 2
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · change HasDerivAt (fun t ↦ Xstar * z t 0)
      (q₀ * μ s * (Ystar * u * r) - (b + _) * (Xstar * u)) t
    rw [hdil, ← hm]
    apply (hdu.const_mul Xstar).congr_deriv
    linear_combination -(m s * u * r) * h₁
  · change HasDerivAt (fun t ↦ Ystar * z t 0 * z t 1)
      (p₀ * μ s * (Ystar * u * r) + γ * (Xstar * u) -
        (b + _) * (Ystar * u * r)) t
    rw [hdil, ← hm]
    apply ((hdu.const_mul Ystar).mul hdr).congr_deriv
    linear_combination -(Ystar * u * r * m s) * h₂ - u * h₃
  · change HasDerivAt (fun t ↦ z t 2) (_ * (Sin - s) - μ s * (Xstar * u)) t
    rw [hdil, ← hm]
    apply hds.congr_deriv
    dsimp only [d]
    linear_combination (m s * u) * h₄

private lemma extended_field_agrees {μ : ℝ → ℝ} {p₀ q₀ b γ Sin Dstar Xstar Sstar δ α : ℝ}
    (hS : 0 ≤ Sstar) {x : Fin 3 → ℝ} (hx : 0 ≤ x 2) :
    closedLoopField (fun s ↦ μ (max 0 s)) p₀ q₀ b γ Sin Dstar Xstar Sstar δ α x =
      closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α x := by
  simp only [closedLoopField, feedback, max_eq_right hx, max_eq_right hS]

set_option maxHeartbeats 1000000 in
-- The compact trajectory images require elaborating the interval uniqueness theorem.
private lemma finite_unique {F G : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hG : LocallyLipschitz G) (hF : ∀ z : Fin 3 → ℝ, 0 ≤ z 2 → G z = F z)
    {x y : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hx : IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T))
    (hy : ∀ t ≥ 0, HasDerivAt y (G (y t)) t) (hpos : ∀ t ≥ 0, 0 < y t 2)
    (he : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  have heq (τ : ℝ) (hτ : τ ∈ Icc 0 T) (hp : ∀ t ∈ Ico 0 τ, 0 ≤ x t 2) :
      x τ = y τ := by
    have hs : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hxc := hx.continuousOn.mono hs
    have hyc : ContinuousOn y (Icc 0 τ) := fun t ht ↦
      (hy t ht.1).continuousAt.continuousWithinAt
    obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      ((isCompact_Icc.image_of_continuousOn hxc).union
        (isCompact_Icc.image_of_continuousOn hyc)) hG.locallyLipschitzOn
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ G)
      (s := fun _ ↦ x '' Icc 0 τ ∪ y '' Icc 0 τ) (fun _ _ ↦ hL) hxc _ _ hyc _ _ he
      (right_mem_Icc.2 hτ.1)
    · intro t ht
      rw [hF _ (hp t ht)]
      exact (hx t (hs (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hτ.2))
          (Icc_subset_Icc_left ht.1))
    · exact fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩
    · exact fun t ht ↦ (hy t ht.1).hasDerivWithinAt
    · exact fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩
  have hp : ∀ t ∈ Icc 0 T, 0 < x t 2 := by
    let S := {t ∈ Icc 0 T | x t 2 ≤ 0}
    have hS : IsClosed S := by
      exact ContinuousOn.preimage_isClosed_of_isClosed
        ((continuous_apply (2 : Fin 3)).comp_continuousOn hx.continuousOn)
        isClosed_Icc isClosed_Iic
    by_contra! h
    obtain ⟨t, ht, h0⟩ := h
    have hne : S.Nonempty := ⟨t, ht, h0⟩
    have hbd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hs : sInf S ∈ S := hS.csInf_mem hne hbd
    have hi := heq (sInf S) hs.1 (by
      intro t ht
      by_contra! hneg
      have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, hneg.le⟩
      exact (not_lt_of_ge (csInf_le hbd hmem)) ht.2)
    exact hs.2.not_gt (hi ▸ hpos (sInf S) hs.1.1)
  intro t ht
  exact heq t ht (fun s hs ↦ (hp s ⟨hs.1, hs.2.le.trans ht.2⟩).le)


private lemma localLipschitz_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {x : E} {K : ℝ≥0} {U : Set E} (hU : U ∈ 𝓝 x) (hK : LipschitzOnWith K f U) :
    ∃ L ρ : ℝ, 1 ≤ L ∧ 0 < ρ ∧ ∀ y, ‖y - x‖ ≤ ρ → ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨max 1 (K : ℝ), ρ / 2, le_max_left _ _, half_pos hρ, fun y hy ↦ ?_⟩
  have hmem : y ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have h := hK.dist_le_mul y (hsub hmem) x (mem_of_mem_nhds hU)
  simp only [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma young_bound {c K x y : ℝ} (hc : 0 < c) :
    2 * K * |x| * |y| ≤ c / 2 * x ^ 2 + c / 2 * (1 + (2 * K / c) ^ 2) * y ^ 2 := by
  have hh : c * (2 * K / c) = 2 * K := by field_simp
  have h := mul_nonneg (half_pos hc).le (sq_nonneg (|x| - (2 * K / c) * |y|))
  rw [sub_sq, sq_abs, mul_pow, sq_abs] at h
  nlinarith [mul_nonneg (half_pos hc).le (sq_nonneg y),
    congrArg (fun t ↦ t * |x| * |y|) hh]

private lemma quadratic_decay {c K H x y z dx dy dz : ℝ} (hc : 0 < c)
    (hH : H = 1 + (2 * K / c) ^ 2)
    (hx : x * dx ≤ -c * x ^ 2 + K * |x| * (|y| + |z|))
    (hy : y * dy ≤ -c * y ^ 2 + K * |y| * |z|)
    (hz : z * dz ≤ -c * z ^ 2) :
    2 * x * dx + H * (2 * y * dy) + H ^ 2 * (2 * z * dz) ≤
      -(c / 2) * (x ^ 2 + H * y ^ 2 + H ^ 2 * z ^ 2) := by
  have hH₁ : 1 ≤ H := by rw [hH]; linarith [sq_nonneg (2 * K / c)]
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have h₁ := young_bound (K := K) (x := x) (y := y) hc
  have h₂ := young_bound (K := K) (x := x) (y := z) hc
  have h₃ := young_bound (K := K) (x := y) (y := z) hc
  rw [← hH] at h₁ h₂ h₃
  nlinarith only [hx, h₁, h₂, mul_le_mul_of_nonneg_left hy hH₀,
    mul_le_mul_of_nonneg_left hz (sq_nonneg H), mul_le_mul_of_nonneg_left h₃ hH₀,
    mul_nonneg (half_pos hc).le (sq_nonneg x),
    mul_nonneg (half_pos hc).le (mul_nonneg hH₀ (sq_nonneg y)),
    mul_nonneg (half_pos hc).le (mul_nonneg (sq_nonneg H) (sq_nonneg z)),
    mul_nonneg (half_pos hc).le (mul_nonneg (mul_nonneg hH₀ (sub_nonneg.2 hH₁)) (sq_nonneg z))]

set_option maxHeartbeats 500000 in
-- The comparison expands the derivative of the weighted quadratic function.
private lemma normalized_decay_of_bounds {m R : ℝ → ℝ}
    {B D l Sstar Sin L r c K H : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hBD : D ≤ B) (hl : 0 ≤ l) (hLp : 0 < L)
    (hr : 0 < r) (hrmax : r ≤ 1 / 2) (hrL : L * r ≤ 1 / 2)
    (hmR : ∀ s, |s - Sstar| ≤ r → |m s - 1| ≤ L * |s - Sstar| ∧
      |R s| ≤ L * |s - Sstar|)
    (hRp : ∀ s, 0 ≤ R s) (hR0 : ∀ s ≥ Sstar, R s = 0)
    (hc : 0 < c) (hcD : c ≤ D / 4) (hcB : c ≤ B / 4)
    (hK₁ : 4 * B ≤ K) (hK₂ : 2 * ((B - D) + 1) * L ≤ K) (hK₃ : B * l * L ≤ K)
    (hHdef : H = 1 + (2 * K / c) ^ 2) :
    ∃ C a ρ : ℝ, 0 < C ∧ 0 < a ∧ 0 < ρ ∧ ∀ z : ℝ → Fin 3 → ℝ,
      (∀ t ≥ 0, HasDerivAt z (normalizedField m R B D l Sstar Sin (z t)) t) →
      (∀ t ≥ 0, z t 2 < Sin) → ‖z 0 - ![1, 1, Sstar]‖ < ρ →
      ∀ t ≥ 0, ‖z t - ![1, 1, Sstar]‖ ≤ C * Real.exp (-a * t) * ‖z 0 - ![1, 1, Sstar]‖ := by
  let C := 1 + H + H ^ 2
  have hH : 1 ≤ H := by rw [hHdef]; linarith only [sq_nonneg (2 * K / c)]
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hH2 : 1 ≤ H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 1)]
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hH, sq_nonneg H]
  have hCp : 0 < C := zero_lt_one.trans_le hC
  let E : Fin 3 → ℝ := ![1, 1, Sstar]
  let V (w : Fin 3 → ℝ) := (w 0 - 1) ^ 2 + H * (w 1 - 1) ^ 2 + H ^ 2 * (w 2 - Sstar) ^ 2
  have hVcoord (w : Fin 3 → ℝ) (i : Fin 3) : ((w - E) i) ^ 2 ≤ V w := by
    fin_cases i
    · change (w 0 - 1) ^ 2 ≤ V w
      dsimp only [V]
      linarith only [mul_nonneg hH0 (sq_nonneg (w 1 - 1)),
        mul_nonneg (sq_nonneg H) (sq_nonneg (w 2 - Sstar))]
    · change (w 1 - 1) ^ 2 ≤ V w
      dsimp only [V]
      linarith only [sq_nonneg (w 0 - 1), mul_nonneg (sub_nonneg.2 hH) (sq_nonneg (w 1 - 1)),
        mul_nonneg (sq_nonneg H) (sq_nonneg (w 2 - Sstar))]
    · change (w 2 - Sstar) ^ 2 ≤ V w
      dsimp only [V]
      linarith only [sq_nonneg (w 0 - 1), mul_nonneg (sub_nonneg.2 hH2) (sq_nonneg (w 2 - Sstar)),
        mul_nonneg hH0 (sq_nonneg (w 1 - 1))]
  have hVnorm (w : Fin 3 → ℝ) : V w ≤ C * ‖w - E‖ ^ 2 := by
    have hsq (i : Fin 3) : ((w - E) i) ^ 2 ≤ ‖w - E‖ ^ 2 := by
      have h := norm_le_pi_norm (w - E) i
      rw [Real.norm_eq_abs] at h
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have h₁ : (w 0 - 1) ^ 2 ≤ ‖w - E‖ ^ 2 := hsq 0
    have h₂ : (w 1 - 1) ^ 2 ≤ ‖w - E‖ ^ 2 := hsq 1
    have h₃ : (w 2 - Sstar) ^ 2 ≤ ‖w - E‖ ^ 2 := hsq 2
    dsimp only [V, C]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hH0,
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg H)]
  refine ⟨C, c / 4, r / C, hCp, by positivity, div_pos hr hCp, ?_⟩
  intro z hd hzS hz₀ t ht
  let f := fun t ↦ V (z t)
  let d := fun t ↦ normalizedField m R B D l Sstar Sin (z t)
  let f' := fun t ↦ 2 * (z t 0 - 1) * d t 0 + H * (2 * (z t 1 - 1) * d t 1) +
    H ^ 2 * (2 * (z t 2 - Sstar) * d t 2)
  have hf (s : ℝ) (hs : 0 ≤ s) : HasDerivAt f (f' s) s := by
    have h := hasDerivAt_pi.1 (hd s hs)
    apply ((((h 0).sub_const 1).pow 2).add
      ((((h 1).sub_const 1).pow 2).const_mul H) |>.add
      ((((h 2).sub_const Sstar).pow 2).const_mul (H ^ 2))).congr_deriv
    simp only [f', d, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hsmall (s : ℝ) (hs : 0 ≤ s) (hfsmall : f s ≤ r ^ 2) : f' s ≤ -(c / 2) * f s := by
    let u := z s 0
    let v := z s 1
    let w := z s 2
    let a := u - 1
    let b := v - 1
    let e := w - Sstar
    have hcoord (i : Fin 3) : |(z s - E) i| ≤ r := by
      have hh := (hVcoord (z s) i).trans hfsmall
      rw [← sq_abs] at hh
      exact le_of_pow_le_pow_left₀ two_ne_zero hr.le hh
    have ha : |a| ≤ r := hcoord 0
    have hb : |b| ≤ r := hcoord 1
    have he : |e| ≤ r := hcoord 2
    have hu : 1 / 2 ≤ u ∧ u ≤ 2 := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 ha
      dsimp [a] at h₁ h₂
      constructor <;> linarith only [h₁, h₂, hrmax]
    have hv : 1 / 2 ≤ v := by
      have h := (abs_le.1 hb).1
      dsimp [b] at h
      linarith only [h, hrmax]
    obtain ⟨hm', hR'⟩ := hmR w he
    have hm₂ : |m w - 1| ≤ 1 / 2 := hm'.trans
      ((mul_le_mul_of_nonneg_left he hLp.le).trans hrL)
    have hmw : 1 / 2 ≤ m w ∧ m w ≤ 2 := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hm₂
      constructor <;> linarith only [h₁, h₂]
    have hmwp : 0 ≤ m w := by linarith only [hmw.1]
    have hup : 0 ≤ u := by linarith only [hu.1]
    have hrate₁ : c ≤ D * m w * u := by
      have h₁ := mul_le_mul hmw.1 hu.1 (by norm_num) hmwp
      have h₂ := mul_le_mul_of_nonneg_left h₁ hD.le
      nlinarith only [h₂, hcD]
    have hrate₂ : c ≤ B * m w * (v + l) := by
      have h₁ := mul_le_mul hmw.1 (show 1 / 2 ≤ v + l by linarith only [hv, hl]) (by norm_num) hmwp
      have h₂ := mul_le_mul_of_nonneg_left h₁ hB.le
      nlinarith only [h₂, hcB]
    let g₁ := u * (B * m w * b + (B - D) * (m w - 1) - R w)
    let g₂ := B * l * (1 - m w)
    have hg₁ : |g₁| ≤ K * (|b| + |e|) := by
      have hterms : |B * m w * b + (B - D) * (m w - 1) - R w| ≤
          2 * B * |b| + ((B - D) + 1) * L * |e| := by
        calc
          _ ≤ |B * m w * b| + |(B - D) * (m w - 1)| + |R w| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ = B * m w * |b| + (B - D) * |m w - 1| + |R w| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hB.le, abs_of_nonneg hmwp, abs_mul,
              abs_of_nonneg (sub_nonneg.2 hBD)]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hm' (sub_nonneg.2 hBD)
            nlinarith only [h, hR', mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmw.2 hB.le) (abs_nonneg b)]
      dsimp only [g₁]
      rw [abs_mul, abs_of_nonneg hup]
      calc
        _ ≤ 2 * (2 * B * |b| + ((B - D) + 1) * L * |e|) :=
          mul_le_mul hu.2 hterms (abs_nonneg _) (by norm_num)
        _ ≤ K * (|b| + |e|) := by
          nlinarith only [mul_le_mul_of_nonneg_right hK₁ (abs_nonneg b),
            mul_le_mul_of_nonneg_right hK₂ (abs_nonneg e)]
    have hg₂ : |g₂| ≤ K * |e| := by
      dsimp only [g₂]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hB.le hl), abs_sub_comm]
      apply (mul_le_mul_of_nonneg_left hm' (mul_nonneg hB.le hl)).trans
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK₃ (abs_nonneg e)
    have hd₁ : d s 0 = -(D * m w * u) * a + g₁ := by
      change u * (B * m w * v - (B - D) - D * m w * u - R w) = _
      dsimp only [g₁, a, b]
      ring
    have hd₂ : d s 1 = -(B * m w * (v + l)) * b + g₂ := by
      change B * (m w * v * (1 - l - v) + l) = _
      dsimp only [g₂, b]
      ring
    have hd₃ : d s 2 = -(D * m w * u) * e + R w * (Sin - w) := by
      change D * m w * u * (Sstar - w) + R w * (Sin - w) = _
      dsimp only [e]
      ring
    apply quadratic_decay (K := K) (x := a) (y := b) (z := e) hc hHdef
    · rw [hd₁]
      have hg : a * g₁ ≤ |a| * (K * (|b| + |e|)) := calc
        _ ≤ |a * g₁| := le_abs_self _
        _ = |a| * |g₁| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hg₁ (abs_nonneg a)
      nlinarith only [hg, mul_le_mul_of_nonneg_right hrate₁ (sq_nonneg a)]
    · rw [hd₂]
      have hg : b * g₂ ≤ |b| * (K * |e|) := calc
        _ ≤ |b * g₂| := le_abs_self _
        _ = |b| * |g₂| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hg₂ (abs_nonneg b)
      nlinarith only [hg, mul_le_mul_of_nonneg_right hrate₂ (sq_nonneg b)]
    · rw [hd₃]
      have heR : e * R w ≤ 0 := by
        by_cases h : Sstar ≤ w
        · rw [hR0 _ h, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_not_ge h)) (hRp _)
      have hh := mul_nonpos_of_nonpos_of_nonneg heR (sub_nonneg.2 (hzS s hs).le)
      nlinarith only [hh, mul_le_mul_of_nonneg_right hrate₁ (sq_nonneg e)]
  have hf₀ : 0 ≤ f 0 := by dsimp [f, V]; positivity
  have hnf : C * ‖z 0 - E‖ < r := by
    have h := (lt_div_iff₀ hCp).1 hz₀
    rwa [mul_comm] at h
  have hfst : f 0 < r ^ 2 := by
    have h := hVnorm (z 0)
    have hn := norm_nonneg (z 0 - E)
    have h₁ := mul_le_mul_of_nonneg_right hC hn
    have h₂ := sq_lt_sq' (by linarith only [hr, mul_nonneg hCp.le hn]) hnf
    nlinarith only [h, h₂, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hCp.le hn)]
  have hfexp : f t ≤ f 0 * Real.exp (-(c / 2) * t) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min ε ((r ^ 2 - f 0) / 2)
    have hδ : 0 < δ := lt_min hε (half_pos (sub_pos.2 hfst))
    let G := fun s ↦ f 0 * Real.exp (-(c / 2) * s) + δ
    have hcomp := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
      (f := f) (f' := f') (B := G) (B' := fun s ↦ f 0 * (Real.exp (-(c / 2) * s) * (-(c / 2))))
      (fun s hs ↦ hf s hs.1)
      (fun s _ ↦ by
        have hd := (((hasDerivAt_id' s).const_mul (-(c / 2))).exp.const_mul (f 0)).add_const δ
        simpa only [G, mul_one] using hd)
      (by simpa [G] using hδ.le) (by
        intro s hs heq
        have hexp : Real.exp (-(c / 2) * s) ≤ 1 := Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc]) hs.1)
        have hδle : δ ≤ (r ^ 2 - f 0) / 2 := min_le_right _ _
        have hfs : f s ≤ r ^ 2 := by
          rw [heq]
          dsimp only [G]
          nlinarith only [hfst, hδle, mul_le_mul_of_nonneg_left hexp hf₀]
        have hh := hsmall s hs.1 hfs
        rw [heq] at hh
        dsimp only [G] at hh
        nlinarith only [hh, mul_pos hc hδ]) t ⟨ht, le_rfl⟩
    exact hcomp.trans (add_le_add_right (min_le_left _ _) _)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  have hs := (hVcoord (z t) i).trans hfexp
  have hE : (Real.exp (-(c / 4) * t)) ^ 2 = Real.exp (-(c / 2) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hE, ← sq_abs] at hs
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  calc
    _ ≤ f 0 * Real.exp (-(c / 4) * t) ^ 2 := hs
    _ ≤ (C * Real.exp (-(c / 4) * t) * ‖z 0 - E‖) ^ 2 := by
      have h := hVnorm (z 0)
      have hC₂ : C ≤ C ^ 2 := by nlinarith only [mul_nonneg hCp.le (sub_nonneg.2 hC)]
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.exp (-(c / 4) * t))),
        mul_le_mul_of_nonneg_right hC₂
          (mul_nonneg (sq_nonneg ‖z 0 - E‖) (sq_nonneg (Real.exp (-(c / 4) * t))))]

set_option maxHeartbeats 450000 in
-- The Lyapunov inequality expands the weighted powers and cross terms.
private lemma normalized_decay {m R : ℝ → ℝ} {B D l Sstar Sin : ℝ}
    (hm : LocallyLipschitz m) (hR : LocallyLipschitz R) (hm₁ : m Sstar = 1)
    (hB : 0 < B) (hD : 0 < D) (hBD : D ≤ B) (hl : 0 ≤ l)
    (hRp : ∀ s, 0 ≤ R s) (hR0 : ∀ s ≥ Sstar, R s = 0) :
    ∃ C a ρ : ℝ, 0 < C ∧ 0 < a ∧ 0 < ρ ∧ ∀ z : ℝ → Fin 3 → ℝ,
      (∀ t ≥ 0, HasDerivAt z (normalizedField m R B D l Sstar Sin (z t)) t) →
      (∀ t ≥ 0, z t 2 < Sin) → ‖z 0 - ![1, 1, Sstar]‖ < ρ →
      ∀ t ≥ 0, ‖z t - ![1, 1, Sstar]‖ ≤ C * Real.exp (-a * t) * ‖z 0 - ![1, 1, Sstar]‖ := by
  obtain ⟨Km, Um, hmU, hmK⟩ := hm Sstar
  obtain ⟨KR, UR, hRU, hRK⟩ := hR Sstar
  obtain ⟨Lm, rm, hLm, hrm, hmL⟩ := localLipschitz_bound hmU hmK
  obtain ⟨LR, rr, hLR, hrr, hRL⟩ := localLipschitz_bound hRU hRK
  let L := max Lm LR
  let r := min (min rm rr) (1 / (2 * L))
  have hL : 1 ≤ L := hLm.trans (le_max_left _ _)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := lt_min (lt_min hrm hrr) (by positivity)
  have hrmax : r ≤ 1 / 2 := by
    apply (min_le_right _ _).trans
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hL]
  have hrL : L * r ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * L by positivity)).1
      (min_le_right (min rm rr) (1 / (2 * L)))
    linarith only [h]
  have hmR (s : ℝ) (hs : |s - Sstar| ≤ r) :
      |m s - 1| ≤ L * |s - Sstar| ∧ |R s| ≤ L * |s - Sstar| := by
    have hrm' : r ≤ rm := (min_le_left _ _).trans (min_le_left rm rr)
    have hrr' : r ≤ rr := (min_le_left _ _).trans (min_le_right rm rr)
    have hms := hmL s (by simpa only [Real.norm_eq_abs] using hs.trans hrm')
    have hRs := hRL s (by simpa only [Real.norm_eq_abs] using hs.trans hrr')
    rw [hm₁] at hms
    rw [hR0 Sstar le_rfl, sub_zero] at hRs
    simp only [Real.norm_eq_abs] at hms hRs
    exact ⟨hms.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      hRs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  let c := min B D / 4
  let K := 1 + 4 * B + 2 * ((B - D) + 1) * L + B * l * L
  -- Assign larger weights to the ratio and substrate to absorb their forcing terms.
  let H := 1 + (2 * K / c) ^ 2
  have hKp := mul_nonneg (add_nonneg (sub_nonneg.2 hBD) zero_le_one) hLp.le
  have hlp := mul_nonneg (mul_nonneg hB.le hl) hLp.le
  apply normalized_decay_of_bounds (Sin := Sin) (c := c) (K := K) (H := H)
    hB hD hBD hl hLp hr hrmax hrL hmR hRp hR0 (div_pos (lt_min hB hD) (by norm_num) : 0 < c)
    (by dsimp only [c]; linarith only [min_le_right B D])
    (by dsimp only [c]; linarith only [min_le_left B D])
    (by dsimp only [K]; linarith only [hKp, hlp])
    (by dsimp only [K]; linarith only [hB, hlp])
    (by dsimp only [K]; linarith only [hB, hKp]) rfl

set_option maxHeartbeats 2500000 in
-- The proof combines the moment calculation with the ODE estimates in physical coordinates.
/-- **Global feedback stabilization of the age-structured chemostat.** For `p₀, q₀ > 0`, a
mortality rate `b ≥ 0`, a coupling rate `γ ≥ 0` and bounded `C¹` age profiles `β, k, q` on
`[0, ∞)`, nonnegative with `β ≤ b` and satisfying assumption (B),
`q(a) = q₀ exp(∫₀ᵃ β - b a)` and `k(a) = (p₀ + γ q₀ a) exp(∫₀ᵃ β - b a)`, together with
bounded `C¹` growth `μ` on `[0, ∞)`, zero at zero and positive on `(0, ∞)`, the feed activity
`X` and birth activity `Y` — the integral moments `feedActivity` and `birthActivity` — obey
the closed lumped system above. Fix a target dilution `Dstar > 0` and an equilibrium
`(Xstar, Ystar, Sstar)` at that dilution, with `Xstar > 0`, `Ystar > 0` and
`0 < Sstar < Sin`, satisfying `μ(Sstar) = (b + Dstar)² / (p₀ (b + Dstar) + γ q₀)` and the
substrate and feed-activity steady-state balances. Let
`lam = 1 - p₀ μ(Sstar) / (b + Dstar) ∈ [0, 1)`. Assume (C): for some `φ > 1`, `(b - lam (b + Dstar)
/ 2) (μ(Sstar) / μ(S) - 1) + (1 + lam) lam² φ (b + Dstar)² / (4 Dstar) (μ(Sstar) / μ(S) - 1)² <
Dstar (1 - 1 / (4 (1 + lam) φ))` for every `S ∈ [Sstar, Sin]` (the source's (30)). For every `δ > 0`
and `0 ≤ α < 1`, `feedback` is positive and locally Lipschitz on `stateSpace Sin`, independent of
the birth activity `Y`, and globally asymptotically stabilizes the target.

The moment-reduction clause states that every classical solution `(f, S)` of the
age-structured model with dilution `Dfun` — satisfying the transport equation
`∂t f + ∂a f = -(β + Dfun) f`, the birth boundary condition `f(t, 0) = μ(S) Y`, the substrate
balance with `X` in place of `∫ q f`, positive dilution, integrable moments and their time
and age derivatives, differentiation under the integral sign (as supplied by
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` under domination), and the washout decays
`f`, `q f` and `k f → 0` as `a → ∞` — has moments satisfying the lumped equations
`X' = q₀ μ(S) Y - (b + D) X` and `Y' = p₀ μ(S) Y + γ X - (b + D) Y` together with the
substrate equation, matching `closedLoopField` under the feedback dilution.

Global asymptotic stability includes the equilibrium identities, existence and uniqueness
of forward solutions from every admissible initial state, invariance on every finite forward
interval, Lyapunov stability, and attraction of every forward solution. If `α > 0` and
`lam > 0`, the equilibrium is locally exponentially stable, with uniform constants in the
maximum norm on `Fin 3 → ℝ`. No monotonicity of `μ` is assumed.

Sources: I. Karafyllis, E. Loko, M. Krstić and A. Chaillet,
"Global stabilisation of chemostats with nonzero mortality and substrate dynamics",
International Journal of Control 99 (2026), 3122–3142,
https://doi.org/10.1080/00207179.2026.2713102;
"Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics",
arXiv:2502.09310 (2025), Section 3, assumptions (B) and (C) and Theorem 3, and Section 5.3,
https://doi.org/10.48550/arXiv.2502.09310. -/
public theorem global_feedback_stabilization (μ β k q : ℝ → ℝ)
    (p₀ q₀ b γ Sin Dstar Xstar Ystar Sstar lam φ : ℝ)
    (hp₀ : 0 < p₀) (hq₀ : 0 < q₀) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (hμbounded : Bornology.IsBounded (μ '' Ici 0))
    (hμsmooth : ContDiffOn ℝ 1 μ (Ici 0))
    (hμzero : μ 0 = 0) (hμpos : ∀ S : ℝ, 0 < S → 0 < μ S)
    (hβbounded : Bornology.IsBounded (β '' Ici 0))
    (hβsmooth : ContDiffOn ℝ 1 β (Ici 0))
    (hβnonneg : ∀ a ∈ Ici 0, 0 ≤ β a)
    (hkbounded : Bornology.IsBounded (k '' Ici 0))
    (hksmooth : ContDiffOn ℝ 1 k (Ici 0))
    (hknonneg : ∀ a ∈ Ici 0, 0 ≤ k a)
    (hqbounded : Bornology.IsBounded (q '' Ici 0))
    (hqsmooth : ContDiffOn ℝ 1 q (Ici 0))
    (hqnonneg : ∀ a ∈ Ici 0, 0 ≤ q a)
    (hβle : ∀ a ∈ Ici 0, β a ≤ b)
    (hBq : ∀ a ∈ Ici 0, q a = q₀ * Real.exp ((∫ s in (0:ℝ)..a, β s) - b * a))
    (hBk : ∀ a ∈ Ici 0,
      k a = (p₀ + γ * q₀ * a) * Real.exp ((∫ s in (0:ℝ)..a, β s) - b * a))
    (hDstar : 0 < Dstar) (hXstar : 0 < Xstar) (hYstar : 0 < Ystar)
    (hSstar : 0 < Sstar) (hSstarSin : Sstar < Sin)
    (hμSstar : μ Sstar = (b + Dstar)^2 / (p₀ * (b + Dstar) + γ * q₀))
    (hSbalance : Dstar * (Sin - Sstar) = μ Sstar * Xstar)
    (hXbalance : q₀ * μ Sstar * Ystar = (b + Dstar) * Xstar)
    (hlam : lam = 1 - p₀ * μ Sstar / (b + Dstar))
    (hφ : 1 < φ)
    (hC : ∀ S ∈ Icc Sstar Sin,
      (b - lam * (b + Dstar) / 2) * (μ Sstar / μ S - 1) +
        (1 + lam) * lam^2 * φ * (b + Dstar)^2 / (4 * Dstar) *
          (μ Sstar / μ S - 1)^2 <
        Dstar * (1 - 1 / (4 * (1 + lam) * φ)))
    (δ α : ℝ) (hδ : 0 < δ) (hαnonneg : 0 ≤ α) (hαlt : α < 1) :
    let D := feedback μ Dstar Xstar Sstar δ α
    let F := closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α
    let e : Fin 3 → ℝ := ![Xstar, Ystar, Sstar]
    let Ω := stateSpace Sin
    (∀ x : Fin 3 → ℝ,
      F x 0 = q₀ * μ (x 2) * x 1 - (b + D x) * x 0 ∧
      F x 1 = p₀ * μ (x 2) * x 1 + γ * x 0 - (b + D x) * x 1 ∧
      F x 2 = D x * (Sin - x 2) - μ (x 2) * x 0) ∧
    (∀ f : ℝ → ℝ → ℝ, ∀ S Dfun : ℝ → ℝ,
      (∀ t ∈ Ici (0:ℝ),
        (∀ a ∈ Ici (0:ℝ),
          DifferentiableAt ℝ (fun t' ↦ f t' a) t ∧
          DifferentiableAt ℝ (f t) a ∧
          deriv (fun t' ↦ f t' a) t + deriv (f t) a =
            -(β a + Dfun t) * f t a) ∧
        f t 0 = μ (S t) * birthActivity k f t ∧
        HasDerivAt S (Dfun t * (Sin - S t) - μ (S t) * feedActivity q f t) t ∧
        0 < Dfun t ∧
        MeasureTheory.IntegrableOn (fun a ↦ q a * f t a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ k a * f t a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn
          (fun a ↦ q a * deriv (fun t' ↦ f t' a) t) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn
          (fun a ↦ k a * deriv (fun t' ↦ f t' a) t) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ q a * deriv (f t) a) (Ici (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun a ↦ k a * deriv (f t) a) (Ici (0:ℝ)) ∧
        HasDerivAt (feedActivity q f)
          (∫ a in Ici (0:ℝ), q a * deriv (fun t' ↦ f t' a) t) t ∧
        HasDerivAt (birthActivity k f)
          (∫ a in Ici (0:ℝ), k a * deriv (fun t' ↦ f t' a) t) t ∧
        Tendsto (f t) atTop (𝓝 0) ∧
        Tendsto (fun a ↦ q a * f t a) atTop (𝓝 0) ∧
        Tendsto (fun a ↦ k a * f t a) atTop (𝓝 0)) →
      ∀ t ∈ Ici (0:ℝ),
        HasDerivAt (feedActivity q f)
          (q₀ * μ (S t) * birthActivity k f t -
            (b + Dfun t) * feedActivity q f t) t ∧
        HasDerivAt (birthActivity k f)
          (p₀ * μ (S t) * birthActivity k f t + γ * feedActivity q f t -
            (b + Dfun t) * birthActivity k f t) t ∧
        HasDerivAt S
          (Dfun t * (Sin - S t) - μ (S t) * feedActivity q f t) t) ∧
    (∀ x ∈ Ω, 0 < D x) ∧ LocallyLipschitzOn Ω D ∧
    (0 ≤ lam ∧ lam < 1) ∧
    (e ∈ Ω ∧ D e = Dstar ∧ F e = 0) ∧
    (∀ x₀ ∈ Ω, ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) ∧
      (∀ t ∈ Ici 0, x t ∈ Ω) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ →
        IsIntegralCurveOn y (fun _ ↦ F) (Ici 0) → ∀ t ∈ Ici 0, y t = x t) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ∀ t ∈ Icc 0 T, x t ∈ Ω) ∧
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < η → ∀ t ∈ Icc 0 T, ‖x t - e‖ < ε) ∧
    (∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ ↦ F) (Ici 0) → x 0 ∈ Ω → Tendsto x atTop (𝓝 e)) ∧
    (0 < α → 0 < lam → ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ Ω →
        ‖x 0 - e‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖) ∧
    (∀ x x' : Fin 3 → ℝ, x 0 = x' 0 → x 2 = x' 2 → D x = D x')
    := by
  -- The moment identities and the normalized field give the estimates under weaker assumptions.
  have _ := hμbounded
  have _ := hμzero
  have _ := hβbounded
  have _ := hβnonneg
  have _ := hkbounded
  have _ := hknonneg
  have _ := hqbounded
  have _ := hqnonneg
  have _ := hβle
  have _ := hαlt
  dsimp only
  let μp : ℝ → ℝ := fun s ↦ μ (max 0 s)
  let F := closedLoopField μ p₀ q₀ b γ Sin Dstar Xstar Sstar δ α
  let G := closedLoopField μp p₀ q₀ b γ Sin Dstar Xstar Sstar δ α
  let e : Fin 3 → ℝ := ![Xstar, Ystar, Sstar]
  let m : ℝ → ℝ := fun s ↦ μp s / μ Sstar
  let R := correction μp Sstar δ α
  let B := b + Dstar
  have hB : 0 < B := by dsimp [B]; positivity
  have hμstar := hμpos _ hSstar
  have hden : 0 < p₀ * B + γ * q₀ := by positivity
  have hμbal : μ Sstar * (p₀ * B + γ * q₀) = B ^ 2 := (eq_div_iff hden.ne').1 hμSstar
  have hlB : lam * B = B - p₀ * μ Sstar := by
    rw [hlam]
    change (1 - p₀ * μ Sstar / B) * B = _
    field_simp
  have hγq : γ * q₀ * μ Sstar = lam * B ^ 2 := by
    linear_combination hμbal - B * hlB
  have hlam0 : 0 ≤ lam := by
    have h : 0 ≤ lam * B ^ 2 := hγq ▸ (by positivity : 0 ≤ γ * q₀ * μ Sstar)
    exact nonneg_of_mul_nonneg_left h (sq_pos_of_pos hB)
  have hlam1 : lam < 1 := by
    rw [hlam]
    have : 0 < p₀ * μ Sstar / (b + Dstar) := by positivity
    linarith
  have hpbal : p₀ * μ Sstar = (1 - lam) * B := by linarith
  have hYbal : γ * Xstar = lam * B * Ystar := by
    apply (mul_left_inj' hB.ne').1
    linear_combination -γ * hXbalance + Ystar * hγq
  have hμpl : LocallyLipschitz μp := locallyLipschitz_growth hμsmooth
  have hml : LocallyLipschitz m := by
    change LocallyLipschitz (fun s ↦ μp s / μ Sstar)
    simp only [div_eq_mul_inv]
    exact locallyLipschitz_mul hμpl (LocallyLipschitz.const _)
  have hRl : LocallyLipschitz R := locallyLipschitz_correction hμpl hαnonneg
  have hG : LocallyLipschitz G := locallyLipschitz_field hμpl hαnonneg
  have hGF (x : Fin 3 → ℝ) (hx : 0 ≤ x 2) : G x = F x :=
    extended_field_agrees hSstar.le hx
  have hmp (s : ℝ) (hs : 0 < s) : 0 < m s := by
    change 0 < μ (max 0 s) / μ Sstar
    rw [max_eq_right hs.le]
    exact div_pos (hμpos _ hs) hμstar
  have hm1 : m Sstar = 1 := by
    change μ (max 0 Sstar) / μ Sstar = 1
    rw [max_eq_right hSstar.le, div_self hμstar.ne']
  have hRpos (s : ℝ) : 0 ≤ R s :=
    correction_nonneg hδ.le (by simpa [μp, max_eq_right hSstar.le] using hμstar.le)
  have hpow : 1 + α ≠ 0 := by linarith
  have hRzero (s : ℝ) (hs : Sstar ≤ s) : R s = 0 := by
    simp [R, correction, min_eq_right hs, Real.zero_rpow hpow]
  have hR_eq (s : ℝ) (hs : 0 ≤ s) : R s = correction μ Sstar δ α s := by
    simp only [R, correction, μp, max_eq_right hSstar.le, max_eq_right (le_min hs hSstar.le)]
  have hR_eq₁ (s : ℝ) (hs : s < Sstar) (hz : R s = 0) : m s = 1 := by
    have hcoeff : 0 < δ / Real.rpow (μp Sstar) (1 + α) := by
      have hp : 0 < μp Sstar := by simpa [μp, max_eq_right hSstar.le] using hμstar
      exact div_pos hδ (Real.rpow_pos_of_pos hp _)
    have h₀ : Real.rpow |μp s - μp Sstar| (1 + α) = 0 := by
      change δ / Real.rpow (μp Sstar) (1 + α) *
        Real.rpow |μp (min s Sstar) - μp Sstar| (1 + α) = 0 at hz
      rw [min_eq_left hs.le] at hz
      exact (mul_eq_zero.mp hz).resolve_left hcoeff.ne'
    have he : μp s = μp Sstar := by
      by_contra hn
      have hp : 0 < |μp s - μp Sstar| := abs_pos.mpr (sub_ne_zero.mpr hn)
      exact (Real.rpow_pos_of_pos hp _).ne' h₀
    change μp s / μ Sstar = 1
    rw [he]
    exact hm1
  have hC' (s : ℝ) (hs : s ∈ Icc Sstar Sin) : (B - Dstar) * (1 / m s - 1) < Dstar := by
    have hp := hSstar.trans_le hs.1
    have he : 1 / m s = μ Sstar / μ s := by
      change 1 / (μ (max 0 s) / μ Sstar) = _
      rw [max_eq_right hp.le, one_div_div]
    rw [he]
    have hc := C_implies_growth hDstar hlam0 hφ (hC s hs)
    dsimp [B]
    linarith
  have heΩ : e ∈ stateSpace Sin := ⟨hXstar, hYstar, hSstar, hSstarSin⟩
  have hDe : feedback μ Dstar Xstar Sstar δ α e = Dstar := by
    rw [feedback_eq_add hαnonneg]
    change Dstar * μ Sstar * Xstar / (μ Sstar * Xstar) +
      correction μ Sstar δ α Sstar = Dstar
    rw [← hR_eq _ hSstar.le, hRzero _ le_rfl, add_zero]
    field_simp
  have hFe : F e = 0 := by
    ext i
    fin_cases i
    · change q₀ * μ Sstar * Ystar - (b + feedback μ Dstar Xstar Sstar δ α e) * Xstar = 0
      rw [hDe, hXbalance, sub_self]
    · change p₀ * μ Sstar * Ystar + γ * Xstar -
        (b + feedback μ Dstar Xstar Sstar δ α e) * Ystar = 0
      rw [hDe, hYbal, hpbal]
      dsimp [B]
      ring
    · change feedback μ Dstar Xstar Sstar δ α e * (Sin - Sstar) - μ Sstar * Xstar = 0
      rw [hDe, hSbalance, sub_self]
  have hsolve (x₀ : Fin 3 → ℝ) (hx₀ : x₀ ∈ stateSpace Sin) :
      ∃ z : ℝ → Fin 3 → ℝ, z 0 = coordinates Xstar Ystar x₀ ∧
        (∀ t ≥ 0, HasDerivAt z (normalizedField m R B Dstar lam Sstar Sin (z t)) t) ∧
        (∀ t ≥ 0, physical Xstar Ystar (z t) ∈ stateSpace Sin) ∧
        (∀ t ≥ 0, HasDerivAt (fun t ↦ physical Xstar Ystar (z t))
          (F (physical Xstar Ystar (z t))) t) ∧
        Tendsto z atTop (𝓝 ![(1 : ℝ), 1, Sstar]) := by
    let z₀ := coordinates Xstar Ystar x₀
    have hz₀ : z₀ ∈ stateSpace Sin :=
      ⟨div_pos hx₀.1 hXstar, div_pos (div_pos hx₀.2.1 hYstar) (div_pos hx₀.1 hXstar),
        hx₀.2.2⟩
    obtain ⟨z, rlo, rhi, hz, hrlo, hd, hbox⟩ := exists_normalized hml hRl hB hDstar
      (by dsimp [B]; linarith) hlam0 hlam1 hSstar hSstarSin hmp hRpos hRzero hz₀
    have hzΩ : ∀ t ≥ 0, physical Xstar Ystar (z t) ∈ stateSpace Sin := by
      intro t ht
      obtain ⟨hu, hr, hs⟩ := hbox t ht
      exact ⟨mul_pos hXstar hu, mul_pos (mul_pos hYstar hu) (hrlo.trans_le hr.1),
        (lt_min hz₀.2.2.1 hSstar).trans_le hs.1,
        hs.2.trans_lt (max_lt hz₀.2.2.2 hSstarSin)⟩
    refine ⟨z, hz, hd, hzΩ, ?_, ?_⟩
    · intro t ht
      have hs := (hzΩ t ht).2.2.1
      change 0 < z t 2 at hs
      apply hasDerivAt_physical hαnonneg hμstar.ne' hXstar.ne' hXbalance hpbal hYbal
        hSbalance.symm _ (hR_eq _ hs.le) (hd t ht)
      change μ Sstar * (μ (max 0 (z t 2)) / μ Sstar) = μ (z t 2)
      rw [max_eq_right hs.le, mul_div_cancel₀ _ hμstar.ne']
    · apply normalized_attracts hml.continuous hRl.continuous hB hDstar
        hlam0 hlam1 hSstar hSstarSin hmp hm1 hRpos hRzero hR_eq₁
        hC' hrlo hd
      · simpa only [hz] using hbox
      · rw [hz]
        exact hz₀.2.2
  have hcphys : Continuous (physical Xstar Ystar) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : Fin 3 → ℝ ↦ Xstar * z 0)
      fun_prop
    · change Continuous (fun z : Fin 3 → ℝ ↦ Ystar * z 0 * z 1)
      fun_prop
    · exact continuous_apply _
  have hephys : physical Xstar Ystar ![1, 1, Sstar] = e := by
    ext i
    fin_cases i <;> simp [physical, e]
  have hcompare {T : ℝ} {x y : ℝ → Fin 3 → ℝ}
      (hx : IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T))
      (hy : ∀ t ≥ 0, HasDerivAt y (F (y t)) t)
      (hyΩ : ∀ t ≥ 0, y t ∈ stateSpace Sin) (hxy : x 0 = y 0) :
      EqOn x y (Icc 0 T) :=
    finite_unique hG hGF hx (fun t ht ↦ by rw [hGF _ (hyΩ t ht).2.2.1.le]; exact hy t ht)
      (fun t ht ↦ (hyΩ t ht).2.2.1) hxy
  have hdecay : ∃ C rate r : ℝ, 0 < C ∧ 0 < rate ∧ 0 < r ∧
      ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin 3 → ℝ,
        IsIntegralCurveOn x (fun _ ↦ F) (Icc 0 T) → x 0 ∈ stateSpace Sin →
        ‖x 0 - e‖ < r → ∀ t ∈ Icc 0 T,
          ‖x t - e‖ ≤ C * Real.exp (-rate * t) * ‖x 0 - e‖ := by
    let E : Fin 3 → ℝ := ![1, 1, Sstar]
    have hce : coordinates Xstar Ystar e = E := by
      ext i
      fin_cases i
      · change Xstar / Xstar = 1
        exact div_self hXstar.ne'
      · change (Ystar / Ystar) / (Xstar / Xstar) = 1
        rw [div_self hXstar.ne', div_self hYstar.ne', div_one]
      · rfl
    have hco : ContDiffAt ℝ 1 (coordinates Xstar Ystar) e := by
      rw [contDiffAt_pi]
      intro i
      fin_cases i
      · change ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ ↦ x 0 / Xstar) e
        fun_prop (disch := exact hXstar.ne')
      · change ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ ↦ (x 1 / Ystar) / (x 0 / Xstar)) e
        have hd : e 0 / Xstar ≠ 0 := div_ne_zero hXstar.ne' hXstar.ne'
        fun_prop (disch := assumption)
      · change ContDiffAt ℝ 1 (fun x : Fin 3 → ℝ ↦ x 2) e
        fun_prop
    have hph : ContDiff ℝ 1 (physical Xstar Ystar) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ Xstar * z 0)
        fun_prop
      · change ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ Ystar * z 0 * z 1)
        fun_prop
      · change ContDiff ℝ 1 (fun z : Fin 3 → ℝ ↦ z 2)
        fun_prop
    obtain ⟨Kc, Uc, hUc, hKc⟩ := hco.exists_lipschitzOnWith
    obtain ⟨Kp, Up, hUp, hKp⟩ := (hph.contDiffAt (x := E)).exists_lipschitzOnWith
    obtain ⟨Lc, rc, hLc, hrc, hLcB⟩ := localLipschitz_bound hUc hKc
    obtain ⟨Lp, rp, hLp, hrp, hLpB⟩ := localLipschitz_bound hUp hKp
    have hLcp := zero_lt_one.trans_le hLc
    have hLpp := zero_lt_one.trans_le hLp
    obtain ⟨C, rate, ρ, hC, hrate, hρ, hdec⟩ :=
      normalized_decay hml hRl hm1 hB hDstar (by dsimp [B]; linarith) hlam0 hRpos hRzero
    let d := min ρ (rp / C)
    let r := min rc (d / Lc)
    have hd : 0 < d := lt_min hρ (div_pos hrp hC)
    refine ⟨Lp * C * Lc, rate, r, by positivity, hrate,
      lt_min hrc (div_pos hd hLcp), ?_⟩
    intro T _ x hx hxΩ hxsmall t ht
    obtain ⟨z, hz, hzd, hzΩ, hphys, -⟩ := hsolve (x 0) hxΩ
    have hxy : x 0 = physical Xstar Ystar (z 0) := by
      rw [hz, physical_coordinates hXstar.ne' hYstar.ne' hxΩ.1.ne']
    have hi := hLcB (x 0) (hxsmall.le.trans (min_le_left _ _))
    rw [← hz, hce] at hi
    have h0 : ‖z 0 - E‖ < d := hi.trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hLcp).1 (hxsmall.trans_le (min_le_right _ _)))
    have hzt : ‖z t - E‖ ≤ C * Real.exp (-rate * t) * ‖z 0 - E‖ :=
      hdec z hzd (fun s hs ↦ (hzΩ s hs).2.2.2) (h0.trans_le (min_le_left _ _)) t ht.1
    have hexp : Real.exp (-rate * t) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hrate.le) ht.1)
    have hztp : ‖z t - E‖ ≤ rp := by
      calc
        _ ≤ C * Real.exp (-rate * t) * ‖z 0 - E‖ := hzt
        _ ≤ C * (rp / C) := by
          have h := h0.le.trans (min_le_right ρ (rp / C))
          calc
            _ ≤ C * 1 * (rp / C) := by gcongr
            _ = _ := by rw [mul_one]
        _ = _ := mul_div_cancel₀ _ hC.ne'
    rw [hcompare hx hphys hzΩ hxy ht]
    calc
      _ ≤ Lp * ‖z t - E‖ := by
        rw [← hephys]
        exact hLpB (z t) hztp
      _ ≤ Lp * (C * Real.exp (-rate * t) * (Lc * ‖x 0 - e‖)) := by
        apply mul_le_mul_of_nonneg_left _ hLpp.le
        exact hzt.trans (mul_le_mul_of_nonneg_left hi (by positivity))
      _ = _ := by ring
  refine ⟨fun x ↦ ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ⟨hlam0, hlam1⟩, ⟨heΩ, hDe, hFe⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f S Dfun H t ht
    obtain ⟨hP, hbirth, hSub, -, hqf, hkf, hqt, hkt, -, -, hqdt, hkdt, -, hqlim, hklim⟩ :=
      H t ht
    have hβc := hβsmooth.continuousOn
    have hq0 : q 0 = q₀ := by simpa using hBq 0 self_mem_Ici
    have hk0 : k 0 = p₀ := by simpa using hBk 0 self_mem_Ici
    have hqcalc := ageMoment hqsmooth.continuousOn hqf hqf hqt (fun a ha ↦ (hP a ha).2.1)
      (fun a ha ↦ (hP a ha).2.2) (c := 0)
      (fun a ha ↦ by simpa only [zero_mul, add_zero] using (profileDerivs hβc hBq hBk ha).1)
      hqlim
    have hkcalc := ageMoment hksmooth.continuousOn hqf hkf hkt (fun a ha ↦ (hP a ha).2.1)
      (fun a ha ↦ (hP a ha).2.2) (fun _ ha ↦ (profileDerivs hβc hBq hBk ha).2) hklim
    rw [hq0, hbirth, zero_mul, add_zero] at hqcalc
    rw [hk0, hbirth] at hkcalc
    change _ = q₀ * (μ (S t) * birthActivity k f t) -
      (b + Dfun t) * feedActivity q f t at hqcalc
    change _ = p₀ * (μ (S t) * birthActivity k f t) + γ * feedActivity q f t -
      (b + Dfun t) * birthActivity k f t at hkcalc
    exact ⟨hqdt.congr_deriv (by rw [hqcalc]; ring), hkdt.congr_deriv (by rw [hkcalc]; ring), hSub⟩
  · intro x hx
    rw [feedback_eq_add hαnonneg]
    exact add_pos_of_pos_of_nonneg
      (by have hm := hμpos _ hx.2.2.1; have hx := hx.1; positivity)
      (correction_nonneg hδ.le hμstar.le)
  · have heq : Set.EqOn (feedback μp Dstar Xstar Sstar δ α)
        (feedback μ Dstar Xstar Sstar δ α) (stateSpace Sin) := by
      intro x hx
      simp only [feedback, μp, max_eq_right hSstar.le, max_eq_right hx.2.2.1.le]
    have hlip := (locallyLipschitz_feedback (Dstar := Dstar) (Xstar := Xstar)
      (Sstar := Sstar) (δ := δ) hμpl hαnonneg).locallyLipschitzOn (s := stateSpace Sin)
    intro x hx
    obtain ⟨K, U, hU, hK⟩ := hlip hx
    refine ⟨K, U ∩ stateSpace Sin, inter_mem hU self_mem_nhdsWithin, ?_⟩
    intro y hy z hz
    rw [← heq hy.2, ← heq hz.2]
    exact hK hy.1 hz.1
  · intro x₀ hx₀
    obtain ⟨z, hz, -, hzΩ, hd, -⟩ := hsolve x₀ hx₀
    let y := fun t ↦ physical Xstar Ystar (z t)
    have hy0 : y 0 = x₀ := by
      change physical Xstar Ystar (z 0) = x₀
      rw [hz]
      exact physical_coordinates hXstar.ne' hYstar.ne' hx₀.1.ne'
    refine ⟨y, hy0, fun t ht ↦ (hd t ht).hasDerivWithinAt, hzΩ, ?_⟩
    intro x hx0 hx t ht
    exact hcompare (fun t hs ↦ (hx t hs.1).mono Icc_subset_Ici_self) hd hzΩ
      (hx0.trans hy0.symm) ⟨ht, le_rfl⟩
  · intro T _ x hx hx0 t ht
    obtain ⟨z, hz, -, hzΩ, hd, -⟩ := hsolve (x 0) hx0
    have hxy : x 0 = physical Xstar Ystar (z 0) := by
      rw [hz, physical_coordinates hXstar.ne' hYstar.ne' hx0.1.ne']
    rw [hcompare hx hd hzΩ hxy ht]
    exact hzΩ t ht.1
  · intro ε hε
    obtain ⟨C, rate, r, hC, hrate, hr, hd⟩ := hdecay
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), ?_⟩
    intro T hT x hx hx0 hsmall t ht
    have hh := hd T hT x hx hx0 (hsmall.trans_le (min_le_left _ _)) t ht
    have he := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hrate.le) ht.1)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hC.le) (norm_nonneg (x 0 - e))
    rw [mul_one] at hmul
    exact hh.trans_lt (hmul.trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).1 (hsmall.trans_le (min_le_right _ _))))
  · intro x hx hx0
    obtain ⟨z, hz, -, hzΩ, hd, htend⟩ := hsolve (x 0) hx0
    have hxy : x 0 = physical Xstar Ystar (z 0) := by
      rw [hz, physical_coordinates hXstar.ne' hYstar.ne' hx0.1.ne']
    have ht : Tendsto (fun t ↦ physical Xstar Ystar (z t)) atTop (𝓝 e) := by
      rw [← hephys]
      exact hcphys.continuousAt.tendsto.comp htend
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hcompare (fun t hs ↦ (hx t hs.1).mono Icc_subset_Ici_self) hd hzΩ hxy
      ⟨ht, le_rfl⟩).symm
  · intro _ _
    exact hdecay
  · intro x x' h₀ h₂
    simp only [feedback, h₀, h₂]

end WantedExt.Biology.AgeStructuredChemostatStabilizationWanted
