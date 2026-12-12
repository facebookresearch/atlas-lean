/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Filippov solutions of discontinuous differential equations

For a vector field `F : E → E` that may be discontinuous, A. F. Filippov replaces the equation
`u' = F u` by the differential inclusion `u' ∈ K[F](u)`, where the *Filippov set* of `F` at `p`
is
`K[F](p) = ⋂_{δ > 0} ⋂_{N null} closure (convexHull (F '' (ball p δ \ N)))`:
the closed convex hull of the values of `F` near `p`, however a null set of exceptional points is
removed.  A *Filippov solution* on `[0, ∞)` is a map `u` that is absolutely continuous on every
`[0, T]` and satisfies `u' (t) ∈ K[F](u t)` for almost every `t > 0`.  The null sets are those of
the ambient measure `volume`; the lemmas that need a measure with positive mass on nonempty open
sets (such as Lebesgue measure on `ℝⁿ`) say so.

## Main definitions

* `filippovSet F p`: the Filippov set `K[F](p)`.
* `IsFilippovSolution F u`: `u` is a Filippov solution of `u' = F u` on `[0, ∞)`.

## Main results

* `mem_filippovSet_of_continuousAt`: where `F` is continuous, `F p ∈ K[F](p)`.
* `filippovSet_const`: for a constant field, `K[F](p)` is that constant.
* `IsFilippovSolution.of_hasDerivAt`: a continuously differentiable solution of `u' = F u` of a
  continuous field `F` is a Filippov solution.

## References

* A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Kluwer (1988),
  Chapter 2 (the set-valued map and the solutions of discontinuous systems).
* J. Cortés, "Discontinuous dynamical systems", arXiv:0901.3583 (2008), pp. 13–14, equations
  (19)–(21), which state these two definitions.
-/

@[expose] public section

open MeasureTheory Metric Set

namespace MathlibExt.Analysis.ODE.FilippovSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The **Filippov set** `K[F](p)` of a vector field `F`: the intersection, over all radii
`δ > 0` and all `volume`-null sets `N`, of the closed convex hull of `F '' (ball p δ \ N)`.

Source: A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides* (1988),
Chapter 2; J. Cortés, "Discontinuous dynamical systems", arXiv:0901.3583, equations (19)–(20). -/
def filippovSet (F : E → E) (p : E) : Set E :=
  ⋂ δ > (0 : ℝ), ⋂ N ∈ {N : Set E | volume N = 0}, closure (convexHull ℝ (F '' (ball p δ \ N)))

/-- A **Filippov solution** of `u' = F u` on `[0, ∞)`: `u` is absolutely continuous on every
compact interval `[0, T]` and, for almost every `t > 0`, `u` is differentiable at `t` with
`u' (t) ∈ K[F](u t)`.

Source: A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides* (1988),
Chapter 2; J. Cortés, "Discontinuous dynamical systems", arXiv:0901.3583, equation (21). -/
def IsFilippovSolution (F : E → E) (u : ℝ → E) : Prop :=
  (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval u 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), DifferentiableAt ℝ u t ∧ deriv u t ∈ filippovSet F (u t)

theorem mem_filippovSet_iff (F : E → E) (p v : E) :
    v ∈ filippovSet F p ↔ ∀ δ > (0 : ℝ), ∀ N : Set E, volume N = 0 →
      v ∈ closure (convexHull ℝ (F '' (ball p δ \ N))) := by
  simp [filippovSet]

variable [(volume : Measure E).IsOpenPosMeasure]

omit [NormedSpace ℝ E] in
/-- For a measure `volume` giving positive measure to every nonempty open set (such as Lebesgue
measure on `ℝⁿ`), removing a `volume`-null set from a ball around `p` leaves `p` in the closure.

Source: derived here. -/
theorem mem_closure_ball_diff {p : E} {δ : ℝ} (hδ : 0 < δ) {N : Set E} (hN : volume N = 0) :
    p ∈ closure (ball p δ \ N) := by
  rw [_root_.mem_closure_iff]
  intro o ho hpo
  have hpos : 0 < volume (o ∩ ball p δ) :=
    (ho.inter isOpen_ball).measure_pos _ ⟨p, hpo, mem_ball_self hδ⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : o ∩ ball p δ ⊆ N := by
    intro x hx
    by_contra hxN
    have : x ∈ o ∩ (ball p δ \ N) := ⟨hx.1, hx.2, hxN⟩
    rw [hne] at this
    exact this
  exact absurd (measure_mono_null hsub hN) hpos.ne'

/-- For a measure `volume` giving positive measure to every nonempty open set (such as Lebesgue
measure on `ℝⁿ`): where `F` is continuous at `p`, the value `F p` belongs to the Filippov set
at `p`.

Source: derived here. -/
theorem mem_filippovSet_of_continuousAt {F : E → E} {p : E} (hF : ContinuousAt F p) :
    F p ∈ filippovSet F p := by
  rw [mem_filippovSet_iff]
  intro δ hδ N hN
  exact closure_mono (subset_convexHull ℝ _)
    (_root_.mem_closure_image hF (mem_closure_ball_diff hδ hN))

omit [(volume : Measure E).IsOpenPosMeasure] in
/-- The Filippov set is convex.

Source: derived here. -/
theorem convex_filippovSet (F : E → E) (p : E) : Convex ℝ (filippovSet F p) := by
  refine convex_iInter₂ fun δ _ => convex_iInter₂ fun N _ => ?_
  exact (convex_convexHull ℝ _).closure

/-- For a measure `volume` giving positive measure to every nonempty open set (such as Lebesgue
measure on `ℝⁿ`): if `F` agrees on an open set `U` having `p` in its closure with a field `G`
that is continuous at `p`, then `G p ∈ K[F](p)`.

Source: derived here. -/
theorem mem_filippovSet_of_eqOn_open {F G : E → E} {p : E} {U : Set E} (hU : IsOpen U)
    (hpU : p ∈ closure U) (hFG : EqOn F G U) (hG : ContinuousAt G p) :
    G p ∈ filippovSet F p := by
  rw [mem_filippovSet_iff]
  intro δ hδ N hN
  have hclos : p ∈ closure ((ball p δ ∩ U) \ N) := by
    rw [_root_.mem_closure_iff]
    intro o ho hpo
    have hne0 : ((o ∩ ball p δ) ∩ U).Nonempty := by
      have h := (_root_.mem_closure_iff.1 hpU) (o ∩ ball p δ) (ho.inter isOpen_ball)
        ⟨hpo, mem_ball_self hδ⟩
      simpa [inter_comm, inter_left_comm, inter_assoc] using h
    have hpos : 0 < volume ((o ∩ ball p δ) ∩ U) :=
      ((ho.inter isOpen_ball).inter hU).measure_pos _ hne0
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : (o ∩ ball p δ) ∩ U ⊆ N := by
      intro x hx
      by_contra hxN
      have : x ∈ o ∩ ((ball p δ ∩ U) \ N) := ⟨hx.1.1, ⟨hx.1.2, hx.2⟩, hxN⟩
      rw [hne] at this
      exact this
    exact absurd (measure_mono_null hsub hN) hpos.ne'
  have hmem : G p ∈ closure (G '' ((ball p δ ∩ U) \ N)) := _root_.mem_closure_image hG hclos
  have himg : G '' ((ball p δ ∩ U) \ N) ⊆ F '' (ball p δ \ N) := by
    rintro _ ⟨q, ⟨⟨hqb, hqU⟩, hqN⟩, rfl⟩
    exact ⟨q, ⟨hqb, hqN⟩, hFG hqU⟩
  exact closure_mono (subset_convexHull ℝ _)
    (closure_mono himg hmem)

/-- For a measure `volume` giving positive measure to every nonempty open set (such as Lebesgue
measure on `ℝⁿ`): for a constant field the Filippov set is the constant value.

Source: derived here. -/
theorem filippovSet_const (c p : E) : filippovSet (fun _ => c) p = {c} := by
  refine Subset.antisymm ?_ ?_
  · intro v hv
    rw [mem_filippovSet_iff] at hv
    have h := hv 1 one_pos ∅ (by simp)
    have himg : (fun _ : E => c) '' (ball p 1 \ ∅) = {c} := by
      rw [sdiff_empty]
      exact Set.Nonempty.image_const ⟨p, mem_ball_self one_pos⟩ c
    rw [himg, convexHull_singleton, closure_singleton] at h
    exact h
  · intro v hv
    rw [mem_singleton_iff] at hv
    subst hv
    exact mem_filippovSet_of_continuousAt continuousAt_const

/-- For a measure `volume` giving positive measure to every nonempty open set (such as Lebesgue
measure on `ℝⁿ`): a solution `u` of `u' = F u` on all of `ℝ`, for a continuous field `F`, is a
Filippov solution.

Source: derived here. -/
theorem IsFilippovSolution.of_hasDerivAt {F : E → E} (hF : Continuous F) {u : ℝ → E}
    (hderiv : ∀ t, HasDerivAt u (F (u t)) t) : IsFilippovSolution F u := by
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
    have hd : deriv u = fun t => F (u t) := funext fun t => (hderiv t).deriv
    rw [hd]
    exact hF.comp (continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt)
  refine ⟨fun T _ => hu.contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ⟨(hderiv t).differentiableAt, ?_⟩
  rw [(hderiv t).deriv]
  exact mem_filippovSet_of_continuousAt hF.continuousAt

end MathlibExt.Analysis.ODE.FilippovSolution
