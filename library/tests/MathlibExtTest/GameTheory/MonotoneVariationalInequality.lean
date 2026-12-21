/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MonotoneVariationalInequality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests for extragradient, optimistic gradient, the gap function and the tangent residual

* Without constraints ($Z = E$) the extragradient step is $z - \eta F(z - \eta F(z))$, and the
  optimistic step is $(w - \eta F(z), w - 2\eta F(z))$.
* On $Z = [0, 1] \subseteq \mathbb{R}$ with $F(x) = x$: the point $0$ solves the variational
  inequality, so its gap is $0$; the vector $-1$ lies in the normal cone at $0$, the tangent
  residual at $0$ is $0$, and the gap at $1/2$ is nonnegative and at most the diameter $1$ times
  the tangent residual.
* The uncoupled form of both steps, and the improvements bound, apply to any product of sets and
  any continuous game.
-/

namespace MathlibExt.GameTheory.MonotoneGame

open Set MathlibExt.Analysis.InnerProductSpace.ConvexProjection
open scoped InnerProductSpace

section Unconstrained

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The projection onto the whole space is the identity.
private theorem convexProjection_univ (x : E) : convexProjection (univ : Set E) x = x :=
  convexProjection_eq_self_of_mem univ_nonempty isComplete_univ convex_univ (mem_univ x)

/-- Without constraints the extragradient step is $z - \eta F(z - \eta F(z))$. -/
example (F : E → E) (η : ℝ) (z : E) :
    extragradientStep F univ η z = z - η • F (z - η • F z) := by
  simp [extragradientStep, extragradientHalfStep, convexProjection_univ]

/-- Without constraints the optimistic step is $(w - \eta F(z), w - 2\eta F(z))$. -/
example (F : E → E) (η : ℝ) (w z : E) :
    optimisticStep F univ η (w, z) = (w - η • F z, w - (2 * η) • F z) := by
  simp only [optimisticStep, convexProjection_univ]
  rw [sub_sub, ← add_smul, two_mul]

end Unconstrained

section Interval

-- The point `0` solves the variational inequality of `F x = x` on `[0, 1]`.
private theorem gap_id_zero : gap (fun x : ℝ => x) (Icc 0 1) 0 = 0 :=
  ((gap_nonneg_and_gap_eq_zero_iff isCompact_Icc (by norm_num : (0 : ℝ) ∈ Icc 0 1)).2).2
    fun z' _ => by simp

/-- At the solution $0$ of $F(x) = x$ on $[0, 1]$, the gap is $0$. -/
example : gap (fun x : ℝ => x) (Icc 0 1) 0 = 0 := gap_id_zero

/-- The vector $-1$ lies in the normal cone of $[0, 1]$ at $0$. -/
example : (-1 : ℝ) ∈ normalCone (Icc (0 : ℝ) 1) 0 := by
  rw [mem_normalCone]
  intro z' hz'
  simp [hz'.1]

/-- At $0$, the tangent residual of $F(x) = x$ on $[0, 1]$ is $0$. -/
example : tangentResidual (fun x : ℝ => x) (Icc 0 1) 0 = 0 := by
  refine IsLeast.csInf_eq ⟨⟨0, (normalCone (Icc (0 : ℝ) 1) 0).zero_mem, by simp⟩, ?_⟩
  rintro _ ⟨c, -, rfl⟩
  exact norm_nonneg _

/-- At $1/2$, the gap of $F(x) = x$ on $[0, 1]$ is nonnegative and at most the diameter times the
tangent residual. -/
example : 0 ≤ gap (fun x : ℝ => x) (Icc 0 1) (1 / 2) ∧
    gap (fun x : ℝ => x) (Icc 0 1) (1 / 2) ≤
      Metric.diam (Icc (0 : ℝ) 1) * tangentResidual (fun x : ℝ => x) (Icc 0 1) (1 / 2) :=
  ⟨(gap_nonneg_and_gap_eq_zero_iff isCompact_Icc (by norm_num)).1,
    gap_le_diam_mul_tangentResidual isCompact_Icc (by norm_num)⟩

end Interval

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Each block of the extragradient step on a product of sets uses its own block only. -/
example {X : ∀ i, Set (E i)} (hne : ∀ i, (X i).Nonempty) (hc : ∀ i, IsComplete (X i))
    (hv : ∀ i, Convex ℝ (X i)) (F : PiLp 2 E → PiLp 2 E) (η : ℝ) (z : PiLp 2 E) (i : ι) :
    extragradientStep F {z | ∀ i, z i ∈ X i} η z i =
      convexProjection (X i)
        (z i - η • F (extragradientHalfStep F {z | ∀ i, z i ∈ X i} η z) i) :=
  (extragradientStep_apply_and_optimisticStep_apply hne hc hv F η z (z, z) i).1.2

/-- In a continuous game, the players' unilateral improvements sum to at most the gap. -/
example {X : ∀ i, Set (E i)} {f : ι → (∀ i, E i) → ℝ} (hG : IsContinuousGame X f)
    {z : ∀ i, E i} (hz : z ∈ univ.pi X) :
    ∑ i, (f i z - sInf ((fun a => f i (Function.update z i a)) '' X i)) ≤
      gap (fun y : PiLp 2 E => gradientOperator f (WithLp.ofLp y))
        {y : PiLp 2 E | WithLp.ofLp y ∈ univ.pi X} (WithLp.toLp 2 z) :=
  sum_sub_sInf_le_gap hG hz

end Product

end MathlibExt.GameTheory.MonotoneGame
