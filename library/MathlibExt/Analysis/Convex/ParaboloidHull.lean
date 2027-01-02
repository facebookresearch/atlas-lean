/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Chords and exposed points of a paraboloid

In a real inner product space a vertical displacement above the squared-norm graph determines
the length of a symmetric chord's horizontal half-displacement. No closure is needed when
taking the convex hull of the graph.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace ParaboloidHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "liftP" => (fun x : E => (x, ‖x‖ ^ 2))
local notation "epi" => (Set.ofPred (fun p : E × ℝ => ‖Prod.fst p‖ ^ 2 ≤ Prod.snd p))

/-- **Height of a symmetric chord of the squared-norm graph.**
For vectors $x,v$ in a real inner product space, the midpoint of the graph points over $x-v$
and $x+v$ is $(x,\|x\|^2+\|v\|^2)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.15, p. 19, poses the strict-epigraph convexity problem for the real parabola. The chord
identity in an inner product space is derived here from the parallelogram law. -/
theorem midpoint_graph (x v : E) :
    midpoint ℝ (liftP (x - v)) (liftP (x + v)) = (x, ‖x‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [midpoint_eq_smul_add]; apply Prod.ext
  · change (⅟ (2 : ℝ)) • (x - v + (x + v)) = x
    rw [show x - v + (x + v) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul, invOf_mul_self,
      one_smul]
  · change ⅟ (2 : ℝ) * (‖x - v‖ ^ 2 + ‖x + v‖ ^ 2) = _
    rw [invOf_eq_inv]; linarith [parallelogram_law_with_norm_mul ℝ x v]

private theorem convex_epi : Convex ℝ (epi : Set (E × ℝ)) := by
  have h : ConvexOn ℝ univ (fun x : E => ‖x‖ ^ 2) :=
    (convexOn_univ_norm (E := E)).pow (fun x _ => norm_nonneg x) 2
  simpa only [mem_univ, true_and] using h.convex_epigraph

/-- **Convex hull of the squared-norm graph.**
In a nonzero real inner product space $E$, the convex hull of $\{(x,\|x\|^2):x\in E\}$ is
exactly the closed epigraph $\{(x,t):\|x\|^2\le t\}$. This is the ordinary convex hull, not
only its closure.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.15, p. 19, asks about convexity above a parabola. The full hull description for a
nonzero inner product space is derived here. -/
theorem convexHull_graph [Nontrivial E] : convexHull ℝ (range liftP) = epi := by
  refine Subset.antisymm (convexHull_min ?_ convex_epi) ?_
  · rintro _ ⟨x, rfl⟩; exact (le_refl (‖x‖ ^ 2))
  · rintro ⟨x, t⟩ (h : ‖x‖ ^ 2 ≤ t)
    obtain ⟨v, hv⟩ := exists_norm_eq E (Real.sqrt_nonneg (t - ‖x‖ ^ 2))
    have hm := (convex_convexHull ℝ (range liftP)).midpoint_mem
      (subset_convexHull ℝ _ (mem_range_self (x - v)))
      (subset_convexHull ℝ _ (mem_range_self (x + v)))
    rw [midpoint_graph, hv, Real.sq_sqrt (sub_nonneg.mpr h), add_sub_cancel] at hm
    exact hm

/-- **Exposed and extreme points of the closed paraboloid epigraph.**
In a nonzero real inner product space, the exposed points and the extreme points of the closed
epigraph of the squared norm both consist exactly of the graph points $(x,\|x\|^2)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.15, p. 19, poses convexity of the strict epigraph in the plane. The classification of
exposed and extreme points is derived here. -/
theorem exposed_and_extreme [Nontrivial E] :
    (epi : Set (E × ℝ)).exposedPoints ℝ = range liftP ∧
    (epi : Set (E × ℝ)).extremePoints ℝ = range liftP := by
  have h₁ : range liftP ⊆ (epi : Set (E × ℝ)).exposedPoints ℝ := by
    rintro _ ⟨x, rfl⟩
    let L : E × ℝ →L[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ E ℝ) -
      ContinuousLinearMap.snd ℝ E ℝ
    refine ⟨le_refl (‖x‖ ^ 2), L, ?_⟩
    rintro ⟨y, t⟩ (ht : ‖y‖ ^ 2 ≤ t)
    change 2 * ⟪x, y⟫ - t ≤ 2 * ⟪x, x⟫ - ‖x‖ ^ 2 ∧ _
    rw [real_inner_self_eq_norm_sq]
    have hd := norm_sub_sq_real x y
    refine ⟨by linarith [sq_nonneg ‖x - y‖], ?_⟩
    intro hl
    change 2 * ⟪x, x⟫ - ‖x‖ ^ 2 ≤ 2 * ⟪x, y⟫ - t at hl
    rw [real_inner_self_eq_norm_sq] at hl
    have hxy : x - y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x - y‖, norm_nonneg (x - y)])
    obtain rfl := sub_eq_zero.mp hxy
    rw [real_inner_self_eq_norm_sq] at hl
    exact Prod.ext rfl (by dsimp; linarith)
  have h₂ : (epi : Set (E × ℝ)).extremePoints ℝ ⊆ range liftP := by
    rw [← convexHull_graph]; exact extremePoints_convexHull_subset
  exact ⟨Subset.antisymm (exposedPoints_subset_extremePoints.trans h₂) h₁,
    Subset.antisymm h₂ (h₁.trans exposedPoints_subset_extremePoints)⟩

end ParaboloidHull
