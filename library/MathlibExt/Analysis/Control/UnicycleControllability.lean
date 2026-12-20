/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.NonlinearControl
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.Control.RashevskiiChow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The kinematic unicycle: Lie algebra rank condition, controllability and the rolling constraint

The kinematic unicycle has configuration `q = (x, y, φ) ∈ ℝ³` and moves by
`q̇ = v g₁(q) + ω g₂(q)` with `g₁(q) = (cos φ, sin φ, 0)` and `g₂(q) = (0, 0, 1)`, where the
forward speed `v` and the turning rate `ω` are the controls. Coordinates and fields are indexed
from `0`: `q 0 = x`, `q 1 = y`, `q 2 = φ`, and `unicycleFields 0 = g₁`, `unicycleFields 1 = g₂`.

## Main results

* `lieBracket_unicycleFields`: `[g₁, g₂](q) = (sin φ, -cos φ, 0)` for the bracket
  `[X, Y] = DY · X - DX · Y` of `VectorField.lieBracket`;
* `det_unicycleFields_lieBracket`: the matrix with columns `g₁(q)`, `g₂(q)`, `[g₁, g₂](q)` has
  determinant `1`;
* `accessibilitySpace_unicycleFields_eq_top`: the Lie algebra rank condition holds at every point;
* `unicycle_controllable`: any two configurations are joined in any time `T > 0` by a trajectory
  with a bounded measurable control;
* `unicycle_rolling_constraint`: at almost every time along every such trajectory,
  `ẋ sin φ - ẏ cos φ = 0`;
* `eventually_eq_of_unicycle_first_integral`: a function constant along all trajectories in an
  open set `U` is locally constant on `U`;
* `not_exists_unicycle_first_integral`: so no function with nowhere-vanishing derivative on a
  nonempty open set `U` is constant along all trajectories in `U`.

## Implementation notes

Trajectories are taken in the sense of Carathéodory, as in
`NonlinearControlWanted.rashevskii_chow`: the control `u = (v, ω)` is measurable, and bounded on
`[0, T]`, the curve `q` is continuous on `[0, T]`, and
`q(t) = q(0) + ∫₀ᵗ (v(s) g₁(q(s)) + ω(s) g₂(q(s))) ds` for `t ∈ [0, T]`. Controllability is the
Rashevskii–Chow theorem on `Ω = ℝ³`. The rolling constraint holds at every time where the
trajectory has the velocity the system prescribes, which is almost every time by the Lebesgue
differentiation theorem. Local constancy of first integrals is the Rashevskii–Chow theorem on a
ball: every point of a ball inside `U` is reached from its centre by a trajectory staying in the
ball.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

@[expose] public section

namespace MathlibExt.Analysis.Control

/-- **Vector fields of the kinematic unicycle.** For a configuration $q = (x, y, \varphi)$ in
$\mathbb{R}^3$ (position $(x, y)$ and heading $\varphi$), $g_1(q) = (\cos\varphi, \sin\varphi, 0)$
and $g_2(q) = (0, 0, 1)$, so that the unicycle with forward speed $v$ and turning rate $\omega$
moves by $\dot q = v\, g_1(q) + \omega\, g_2(q)$. Coordinates and fields are indexed from $0$:
$q_0 = x$, $q_1 = y$, $q_2 = \varphi$, and the fields with indices $0$ and $1$ are $g_1$ and $g_2$.

Source: defined here. -/
noncomputable def unicycleFields : Fin 2 → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  ![fun q => ![Real.cos (q 2), Real.sin (q 2), 0], fun _ => ![0, 0, 1]]

private theorem contDiff_unicycleFields (i : Fin 2) : ContDiff ℝ ∞ (unicycleFields i) := by
  have h2 : ContDiff ℝ ∞ fun q : Fin 3 → ℝ => q 2 :=
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff
  fin_cases i
  · refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · exact Real.contDiff_cos.comp h2
    · exact Real.contDiff_sin.comp h2
    · exact contDiff_const
  · exact contDiff_const

/-- **Lie bracket of the unicycle fields.** With the Lie bracket
$[X, Y](q) = DY(q)\, X(q) - DX(q)\, Y(q)$, that is,
$[g_i, g_j] = \frac{\partial g_j}{\partial q} g_i - \frac{\partial g_i}{\partial q} g_j$, the
fields $g_1(q) = (\cos\varphi, \sin\varphi, 0)$ and $g_2(q) = (0, 0, 1)$ of the kinematic unicycle
satisfy $[g_1, g_2](q) = (\sin\varphi, -\cos\varphi, 0)$ at every
$q = (x, y, \varphi) \in \mathbb{R}^3$.

Source: derived here. -/
theorem lieBracket_unicycleFields (q : Fin 3 → ℝ) :
    VectorField.lieBracket ℝ (unicycleFields 0) (unicycleFields 1) q =
      ![Real.sin (q 2), -Real.cos (q 2), 0] := by
  -- `g₁` depends on `q` only through the heading `q 2`
  have hcurve : HasDerivAt (fun φ : ℝ => ![Real.cos φ, Real.sin φ, 0])
      ![-Real.sin (q 2), Real.cos (q 2), 0] (q 2) := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa using Real.hasDerivAt_cos (q 2)
    · simpa using Real.hasDerivAt_sin (q 2)
    · simpa using hasDerivAt_const (q 2) (0 : ℝ)
  have hD : HasFDerivAt (unicycleFields 0)
      ((ContinuousLinearMap.toSpanSingleton ℝ ![-Real.sin (q 2), Real.cos (q 2), 0]).comp
        (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)) q :=
    HasFDerivAt.comp (g := fun φ : ℝ => ![Real.cos φ, Real.sin φ, 0]) q hcurve.hasFDerivAt
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hC : HasFDerivAt (unicycleFields 1) (0 : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) q :=
    hasFDerivAt_const _ q
  rw [VectorField.lieBracket, hD.fderiv, hC.fderiv]
  funext j
  fin_cases j <;> simp [unicycleFields]

/-- **Determinant of the unicycle fields and their bracket.** For every configuration
$q = (x, y, \varphi) \in \mathbb{R}^3$, the $3 \times 3$ matrix whose columns are
$g_1(q) = (\cos\varphi, \sin\varphi, 0)$, $g_2(q) = (0, 0, 1)$ and the Lie bracket
$[g_1, g_2](q)$ has determinant $1$, with the bracket
$[g_i, g_j] = \frac{\partial g_j}{\partial q} g_i - \frac{\partial g_i}{\partial q} g_j$.

Source: derived here. -/
theorem det_unicycleFields_lieBracket (q : Fin 3 → ℝ) :
    (Matrix.of fun i j => ![unicycleFields 0 q, unicycleFields 1 q,
      VectorField.lieBracket ℝ (unicycleFields 0) (unicycleFields 1) q] j i).det = 1 := by
  rw [lieBracket_unicycleFields, Matrix.det_fin_three]
  simp [unicycleFields]
  nlinarith [Real.cos_sq_add_sin_sq (q 2)]

/-- **The kinematic unicycle satisfies the Lie algebra rank condition.** At every
$q = (x, y, \varphi) \in \mathbb{R}^3$, the values at $q$ of the unicycle fields
$g_1(q) = (\cos\varphi, \sin\varphi, 0)$ and $g_2(q) = (0, 0, 1)$ and of all their iterated Lie
brackets span $\mathbb{R}^3$, with the bracket
$[g_i, g_j] = \frac{\partial g_j}{\partial q} g_i - \frac{\partial g_i}{\partial q} g_j$.

Source: derived here. -/
theorem accessibilitySpace_unicycleFields_eq_top (q : Fin 3 → ℝ) :
    accessibilitySpace unicycleFields q = ⊤ := by
  set M := Matrix.of fun i j => ![unicycleFields 0 q, unicycleFields 1 q,
    VectorField.lieBracket ℝ (unicycleFields 0) (unicycleFields 1) q] j i
  have hind : LinearIndependent ℝ M.col :=
    Matrix.linearIndependent_cols_of_det_ne_zero (by rw [det_unicycleFields_lieBracket]; simp)
  have hspan : Submodule.span ℝ (Set.range M.col) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by simp)
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hbase (i : Fin 2) : unicycleFields i q ∈ accessibilitySpace unicycleFields q :=
    Submodule.subset_span ⟨_, iteratedLieBrackets.base i, rfl⟩
  fin_cases j
  · exact hbase 0
  · exact hbase 1
  · exact Submodule.subset_span ⟨_, iteratedLieBrackets.bracket (iteratedLieBrackets.base 0)
      (iteratedLieBrackets.base 1), rfl⟩

/-- **The kinematic unicycle is controllable.** For all configurations $q_0, q_1 \in \mathbb{R}^3$
and every $T > 0$ there are a measurable control $u = (v, \omega) : \mathbb{R} \to \mathbb{R}^2$,
bounded on $[0, T]$, and a curve $q : \mathbb{R} \to \mathbb{R}^3$, continuous on $[0, T]$,
with $q(0) = q_0$, $q(T) = q_1$ and
$q(t) = q_0 + \int_0^t \big(v(s)\, g_1(q(s)) + \omega(s)\, g_2(q(s))\big)\, ds$ for every
$t \in [0, T]$, where $g_1(x, y, \varphi) = (\cos\varphi, \sin\varphi, 0)$ and
$g_2(x, y, \varphi) = (0, 0, 1)$: a trajectory of $\dot q = v\, g_1(q) + \omega\, g_2(q)$ in the
sense of Carathéodory from $q_0$ at time $0$ to $q_1$ at time $T$.

Source: derived here. -/
theorem unicycle_controllable (q₀ q₁ : Fin 3 → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Fin 2 → ℝ, Measurable u ∧ (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) ∧
      ∃ q : ℝ → Fin 3 → ℝ, ContinuousOn q (Icc 0 T) ∧ q 0 = q₀ ∧ q T = q₁ ∧
        ∀ t ∈ Icc 0 T, q t = q₀ + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s) := by
  obtain ⟨u, hu, hC, q, hq, -, h₀, h₁, hint⟩ := NonlinearControlWanted.rashevskii_chow
    unicycleFields isOpen_univ isConnected_univ (fun i => (contDiff_unicycleFields i).contDiffOn)
    (fun p _ => accessibilitySpace_unicycleFields_eq_top p) (mem_univ q₀) (mem_univ q₁) hT
  exact ⟨u, hu, hC, q, hq, h₀, h₁, hint⟩

/-- **Trajectories of the kinematic unicycle satisfy the rolling constraint.** Let
$T \in \mathbb{R}$, let $u = (v, \omega) : \mathbb{R} \to \mathbb{R}^2$ be a measurable control,
bounded on $[0, T]$, and let $q = (x, y, \varphi) : \mathbb{R} \to \mathbb{R}^3$ be continuous on
$[0, T]$ with
$q(t) = q(0) + \int_0^t \big(v(s)\, g_1(q(s)) + \omega(s)\, g_2(q(s))\big)\, ds$ for every
$t \in [0, T]$, where $g_1(x, y, \varphi) = (\cos\varphi, \sin\varphi, 0)$ and
$g_2(x, y, \varphi) = (0, 0, 1)$. Then for almost every $t \in (0, T)$, for Lebesgue measure,
the curve $q$ is differentiable at $t$ and its velocity
$\dot q(t) = (\dot x(t), \dot y(t), \dot\varphi(t))$ satisfies the no-slip constraint
$\dot x(t) \sin\varphi(t) - \dot y(t) \cos\varphi(t) = 0$. For $T \le 0$ the interval $(0, T)$ is
empty.

Source: derived here. -/
theorem unicycle_rolling_constraint {T : ℝ} {u : ℝ → Fin 2 → ℝ} {q : ℝ → Fin 3 → ℝ}
    (hu : Measurable u) (hC : ∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) (hq : ContinuousOn q (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, q t = q 0 + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s)) :
    ∀ᵐ t, t ∈ Ioo 0 T → DifferentiableAt ℝ q t ∧
      deriv q t 0 * Real.sin (q t 2) - deriv q t 1 * Real.cos (q t 2) = 0 := by
  rcases le_or_gt T 0 with hT | hT
  · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hT)
  obtain ⟨C, hC⟩ := hC
  set g : ℝ → Fin 3 → ℝ := fun s => ∑ i, u s i • unicycleFields i (q s)
  -- the velocity along the trajectory is integrable on `[0, T]`
  have hmeas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) := by
    have hqm := hq.aestronglyMeasurable (μ := volume) measurableSet_Icc
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).comp hu).aestronglyMeasurable.smul
      ((contDiff_unicycleFields i).continuous.comp_aestronglyMeasurable hqm)
  have hfield (i : Fin 2) (p : Fin 3 → ℝ) : ‖unicycleFields i p‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [unicycleFields, Real.abs_cos_le_one, Real.abs_sin_le_one]
  have hbound : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ 2 * C := by
    intro s hs
    calc ‖g s‖ ≤ ∑ i, ‖u s i • unicycleFields i (q s)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, C := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          calc ‖u s i‖ * ‖unicycleFields i (q s)‖ ≤ ‖u s‖ * 1 :=
                mul_le_mul (norm_le_pi_norm (u s) i) (hfield i (q s)) (norm_nonneg _)
                  (norm_nonneg _)
            _ ≤ C := by simpa using hC s hs
      _ = 2 * C := by simp
  have hint' : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine (IntegrableOn.of_bound measure_Icc_lt_top hmeas (2 * C) ?_).mono_set Ioc_subset_Icc_self
    exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hbound)
  -- at almost every time the trajectory has the velocity the system prescribes
  filter_upwards [hint'.ae_hasDerivAt_integral] with t ht htT
  have htI : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT.le]
    exact Ioo_subset_Icc_self htT
  have hd : HasDerivAt q (g t) t := by
    refine ((ht htI 0 left_mem_uIcc).const_add (q 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htT.1 htT.2] with s hs
    exact hint s (Ioo_subset_Icc_self hs)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  simp [g, unicycleFields, Fin.sum_univ_two]
  ring

/-- **First integrals of the kinematic unicycle are locally constant.** Let
$U \subseteq \mathbb{R}^3$ be open and let $F : \mathbb{R}^3 \to \mathbb{R}$ be constant along
every trajectory of the unicycle in $U$. Then every $p \in U$ has a neighbourhood on which $F$ is
constant, equal to $F(p)$. Here a trajectory on $[0, T]$, for some $T > 0$, is given by a
measurable control $u = (v, \omega) : \mathbb{R} \to \mathbb{R}^2$, bounded on $[0, T]$, and a curve
$q : \mathbb{R} \to \mathbb{R}^3$, continuous on $[0, T]$, with
$q(t) = q(0) + \int_0^t \big(v(s)\, g_1(q(s)) + \omega(s)\, g_2(q(s))\big)\, ds$ for every
$t \in [0, T]$, where $g_1(x, y, \varphi) = (\cos\varphi, \sin\varphi, 0)$ and
$g_2(x, y, \varphi) = (0, 0, 1)$; it lies in $U$ when $q(t) \in U$ for every $t \in [0, T]$, and
$F$ is constant along it when $F(q(t)) = F(q(0))$ for every $t \in [0, T]$.

Source: derived here. -/
theorem eventually_eq_of_unicycle_first_integral {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {F : (Fin 3 → ℝ) → ℝ}
    (hF : ∀ (T : ℝ) (u : ℝ → Fin 2 → ℝ) (q : ℝ → Fin 3 → ℝ), 0 < T → Measurable u →
      (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) → ContinuousOn q (Icc 0 T) →
      (∀ t ∈ Icc 0 T, q t = q 0 + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s)) →
      (∀ t ∈ Icc 0 T, q t ∈ U) → ∀ t ∈ Icc 0 T, F (q t) = F (q 0))
    {p : Fin 3 → ℝ} (hp : p ∈ U) : ∀ᶠ z in 𝓝 p, F z = F p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
  -- every point of the ball is reached from its centre by a trajectory inside the ball
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  obtain ⟨u, hu, hC, q, hq, hqB, h₀, h₁, hint⟩ := NonlinearControlWanted.rashevskii_chow
    unicycleFields Metric.isOpen_ball (Metric.isConnected_ball hr)
    (fun i => (contDiff_unicycleFields i).contDiffOn)
    (fun y _ => accessibilitySpace_unicycleFields_eq_top y) (Metric.mem_ball_self hr) hz one_pos
  have h := hF 1 u q one_pos hu hC hq (by rwa [h₀]) (fun t ht => hball (hqB t ht)) 1
    (right_mem_Icc.2 zero_le_one)
  rwa [h₁, h₀] at h

/-- **The rolling constraint of the kinematic unicycle is not integrable.** Let
$U \subseteq \mathbb{R}^3$ be a nonempty open set. There is no function
$F : \mathbb{R}^3 \to \mathbb{R}$, differentiable on $U$ with derivative (equivalently, gradient)
nonzero at every point of $U$, that is constant along every trajectory of the unicycle in $U$.
Here a trajectory on $[0, T]$, for some $T > 0$, is given by a measurable control
$u = (v, \omega) : \mathbb{R} \to \mathbb{R}^2$, bounded on $[0, T]$, and a curve
$q : \mathbb{R} \to \mathbb{R}^3$, continuous on $[0, T]$, with
$q(t) = q(0) + \int_0^t \big(v(s)\, g_1(q(s)) + \omega(s)\, g_2(q(s))\big)\, ds$ for every
$t \in [0, T]$, where $g_1(x, y, \varphi) = (\cos\varphi, \sin\varphi, 0)$ and
$g_2(x, y, \varphi) = (0, 0, 1)$; it lies in $U$ when $q(t) \in U$ for every $t \in [0, T]$, and
$F$ is constant along it when $F(q(t)) = F(q(0))$ for every $t \in [0, T]$. For empty $U$ every
function would qualify vacuously.

Source: derived here. -/
theorem not_exists_unicycle_first_integral {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ¬ ∃ F : (Fin 3 → ℝ) → ℝ, DifferentiableOn ℝ F U ∧ (∀ p ∈ U, fderiv ℝ F p ≠ 0) ∧
      ∀ (T : ℝ) (u : ℝ → Fin 2 → ℝ) (q : ℝ → Fin 3 → ℝ), 0 < T → Measurable u →
        (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) → ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T, q t = q 0 + ∫ s in (0 : ℝ)..t, ∑ i, u s i • unicycleFields i (q s)) →
        (∀ t ∈ Icc 0 T, q t ∈ U) → ∀ t ∈ Icc 0 T, F (q t) = F (q 0) := by
  rintro ⟨F, -, hgrad, hF⟩
  obtain ⟨p, hp⟩ := hne
  exact hgrad p hp ((hasFDerivAt_const (F p) p).congr_of_eventuallyEq
    (eventually_eq_of_unicycle_first_integral hU hF hp)).fderiv

end MathlibExt.Analysis.Control
