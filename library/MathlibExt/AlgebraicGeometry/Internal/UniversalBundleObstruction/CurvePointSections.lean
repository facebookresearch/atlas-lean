/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointCharts

@[expose] public noncomputable section

/-!
# Cohomology of one-point line bundles and their section spaces
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] [SmoothOfRelativeDimension 1 f] (T : PointCharts X)

private theorem transition_one : T.Transition (1 : Matrix (Fin 1) (Fin 1) X.functionField) := by
  have h : ∀ i j, IsRegularOn (T.U ⊓ T.V) ((1 : Matrix (Fin 1) (Fin 1) X.functionField) i j) := by
    intro i j
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    exact isRegularOn_one _
  exact ⟨h, 1, one_mul _, mul_one _, h⟩

private theorem degree_one : bundleDegree f _ _ T.transition_one.bundle = 0 := by
  have hd := T.transition_one.twist_degree f (-1)
  have he : T.twist (1 : Matrix (Fin 1) (Fin 1) X.functionField) (-1) ≅ pointIdeal T.x := by
    have heq : T.τ ^ (-1 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) X.functionField) =
        pointMat T.left T.t := by
      ext i j
      fin_cases i; fin_cases j
      simp [pointMat, τ]
    exact (eqToIso (congrArg (gluedSheaf T.U T.V) heq)) ≪≫
      pointGluedIso T.left T.unit T.span T.ne T.sup
  have hdeg := bundleDegree_eq_of_iso f he (T.transition_one.twist_bundle (-1))
    (isVectorBundle_pointIdeal f T.closed)
  rw [bundleDegree_pointIdeal f T.closed, hd] at hdeg
  norm_num at hdeg
  linarith

-- The matrix of the twist by a nonnegative multiple of the marked point.
abbrev lineMatrix (m : ℕ) := scalarChart (T.τ ^ m)

-- The line with a pole allowed at the marked point.
abbrev line (m : ℕ) := gluedSheaf T.U T.V (T.lineMatrix m)

-- The powers of the point parameter are transition matrices.
theorem line_transition (m : ℕ) : T.Transition (T.lineMatrix m) := by
  simpa only [lineMatrix, scalarChart, zpow_natCast] using T.transition_one.pow (m : ℤ)

-- Degree of the one-point line.
private theorem degree_line (m : ℕ)
    (h : IsVectorBundle (T.line m) 1) : bundleDegree f _ 1 h = m := by
  have hd := T.transition_one.twist_degree f (m : ℤ)
  rw [T.degree_one f, zero_add, Nat.cast_one, mul_one] at hd
  simpa only [line, lineMatrix, scalarChart, twist, zpow_natCast] using hd

-- Euler characteristic of the one-point line.
theorem chi_line (m : ℕ) : (Module.finrank k (cohomology f (T.line m) 0) : ℤ) -
    Module.finrank k (cohomology f (T.line m) 1) = (m : ℤ) + 1 - genus f := by
  have hd := T.degree_line f m (T.line_transition m).bundle
  rw [bundleDegree, finrank_cohomology_zero_structureModule, Nat.cast_one, one_mul] at hd
  unfold genus
  linarith

-- First cohomology vanishes for every sufficiently high one-point twist.
theorem line_vanishing : ∃ N : ℕ, ∀ m ≥ N, Module.finrank k (cohomology f (T.line m) 1) = 0 := by
  obtain ⟨N, hN⟩ := exists_bound_one f
  refine ⟨N, fun m hm ↦ hN (gluedSubmodule T.U T.V (T.lineMatrix m))
    (T.line_transition m).bundle ?_⟩
  rw [T.degree_line f m]
  exact_mod_cast hm

variable [Algebra k X.functionField] (hf : algebraMap k X.functionField = kK f)

-- Coefficient rings of the two charts.
abbrev rings := chartRings f hf T.U T.V

-- Rational functions with a prescribed pole bound at the marked point.
abbrev space (m : ℕ) := (T.rings f hf).scalars (T.τ ^ m)

-- A scalar section of the one-point line is a rational function with bounded pole.
def spaceEquiv (m : ℕ) : (T.rings f hf).sections (T.lineMatrix m) ≃ₗ[k] T.space f hf m := by
  let E := (T.rings f hf).sections (T.lineMatrix m)
  have h (z : Fin 1 → X.functionField) : z ∈ E ↔ z 0 ∈ T.space f hf m := by
    rw [show E = _ from rfl, Charts.mem_sections, Charts.mem_scalars, lineMatrix,
      scalarChart_mulVec]
    constructor
    · intro hx; exact ⟨hx.1 0, hx.2 0⟩
    · intro hx
      constructor <;> intro i <;> rw [Subsingleton.elim i 0]
      · exact hx.1
      · exact hx.2
  exact { toFun := fun z ↦ ⟨_, (h z.val).mp z.property⟩
          invFun := fun x ↦ ⟨fun _ ↦ x.val, (h _).mpr x.property⟩
          left_inv := fun z ↦ Subtype.ext (funext fun i ↦ congrArg z.val (Subsingleton.elim _ i))
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
-- The scalar section space is finite.
theorem space_finite (m : ℕ) : FiniteDimensional k (T.space f hf m) := by
  have := finite_sectionEquiv f hf (T.line_transition m).bundle
  exact LinearEquiv.finiteDimensional (T.spaceEquiv f hf m)

-- Dimension of the scalar space in the nonspecial range.
theorem dim_space (m : ℕ) (h : Module.finrank k (cohomology f (T.line m) 1) = 0) :
    (Module.finrank k (T.space f hf m) : ℤ) = (m : ℤ) + 1 - genus f := by
  have hχ := T.chi_line f m
  rw [h, Nat.cast_zero, sub_zero] at hχ
  rw [← (T.spaceEquiv f hf m).finrank_eq, finrank_sectionEquiv]
  exact hχ

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
-- Acyclicity written in terms of the two scalar coefficient rings.
theorem scalar_vanishing_iff (m : ℕ) : Module.finrank k (cohomology f (T.line m) 1) = 0 ↔
    ∀ y ∈ (T.rings f hf).C, ∃ x ∈ (T.rings f hf).B, y + T.τ ^ m * x ∈ (T.rings f hf).A := by
  obtain ⟨N, _, hmn, hN⟩ := (T.line_transition m).inv
  rw [chart_vanishing_iff f hf T.affineU T.affineV T.sup T.overlap (T.line_transition m).bundle
    N hmn (T.line_transition m).reg hN]
  simp only [Submodule.mem_pi, Set.mem_univ, forall_const]
  constructor
  · intro h y hy
    obtain ⟨x, hx, hxy⟩ := h (fun _ ↦ y) (fun _ ↦ hy)
    rw [lineMatrix, scalarChart_mulVec] at hxy
    exact ⟨x 0, hx 0, hxy 0⟩
  · intro h y hy
    choose x hx he using fun i ↦ h (y i) (hy i)
    refine ⟨x, hx, ?_⟩
    rw [lineMatrix, scalarChart_mulVec]
    exact he

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts
