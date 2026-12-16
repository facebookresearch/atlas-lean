/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for left-invariant Riemannian metrics on Lie groups

These examples evaluate the left-invariant metric with a given inner product at the identity,
check that left-invariant metrics agreeing at the identity agree everywhere and that every
left-invariant metric is of this form, show that on a commutative Lie group every left-invariant
metric is right-invariant, and build the bi-invariant metric on the group of units of `ℂ` from the
real inner product of `ℂ`.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace MathlibExtTest.Geometry.Manifold.Riemannian.LieGroup

open ContMDiffRiemannianMetric

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)

-- The left-invariant metric is given by translating tangent vectors back to the identity.
example (x : G) (v w : TangentSpace I x) :
    (leftInvariant I G B hsymm hpos).inner x v w =
      B (mfderiv I I (x⁻¹ * ·) x v) (mfderiv I I (x⁻¹ * ·) x w) :=
  leftInvariant_inner_apply B hsymm hpos x v w

-- It is left-invariant and equals `B` at the identity.
example (a x : G) (v w : TangentSpace I x) :
    (leftInvariant I G B hsymm hpos).inner (a * x) (mfderiv I I (a * ·) x v)
      (mfderiv I I (a * ·) x w) = (leftInvariant I G B hsymm hpos).inner x v w :=
  isLeftInvariant_leftInvariant B hsymm hpos a x v w

example (v w : TangentSpace I (1 : G)) :
    (leftInvariant I G B hsymm hpos).inner 1 v w = B v w :=
  leftInvariant_inner_one B hsymm hpos v w

-- Two left-invariant metrics that agree at the identity agree everywhere.
example {g g' : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : g.IsLeftInvariant) (hg' : g'.IsLeftInvariant)
    (h1 : ∀ u w : TangentSpace I (1 : G), g.inner 1 u w = g'.inner 1 u w) (x : G)
    (v w : TangentSpace I x) : g.inner x v w = g'.inner x v w :=
  (hg.inner_eq x v w).trans ((h1 _ _).trans (hg'.inner_eq x v w).symm)

-- Every left-invariant metric is the left-invariant metric built from its inner product at `1`.
example {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : g.IsLeftInvariant) :
    ∃ (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v)
      (hpos : ∀ v, v ≠ 0 → 0 < B v v), g = leftInvariant I G B hsymm hpos :=
  hg.exists_eq_leftInvariant

end Group

section Comm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]

-- On a commutative Lie group, the conjugations are trivial, so every left-invariant metric is
-- also right-invariant.
theorem isRightInvariant_of_comm (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    (leftInvariant I G B hsymm hpos).IsRightInvariant := by
  refine (isRightInvariant_leftInvariant_iff B hsymm hpos).2 fun a u w ↦ ?_
  have h : (fun y : G ↦ a * y * a⁻¹) = id := funext fun y ↦ by simp [mul_comm a y]
  have e (u : TangentSpace I (1 : G)) :
      (mfderiv I I (fun y : G ↦ a * y * a⁻¹) 1 u : E) = u := by
    rw [h, mfderiv_id]
    rfl
  rw [e, e]

end Comm

-- The real inner product of `ℂ` determines a left-invariant metric on the commutative Lie group
-- `ℂˣ`, which is therefore bi-invariant.
example : (leftInvariant 𝓘(ℝ, ℂ) ℂˣ (innerₗ ℂ) (fun v w ↦ real_inner_comm w v)
      fun _ hv ↦ real_inner_self_pos.2 hv).IsLeftInvariant ∧
    (leftInvariant 𝓘(ℝ, ℂ) ℂˣ (innerₗ ℂ) (fun v w ↦ real_inner_comm w v)
      fun _ hv ↦ real_inner_self_pos.2 hv).IsRightInvariant :=
  ⟨isLeftInvariant_leftInvariant _ _ _, isRightInvariant_of_comm _ _ _⟩

end MathlibExtTest.Geometry.Manifold.Riemannian.LieGroup
