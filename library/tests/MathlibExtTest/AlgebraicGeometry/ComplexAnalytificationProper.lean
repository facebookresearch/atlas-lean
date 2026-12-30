/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexAnalytificationProper

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tests for separated schemes and proper morphisms on complex points

The complex points of a proper scheme over `ℂ` form a compact Hausdorff space. Those of the affine
line are Hausdorff but not compact, and its closed unit disc is compact. The points `0` and `1` of
the affine line have distinct underlying points of the scheme, and the extension by zero of a
regular function vanishes at a point outside its domain.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open scoped Polynomial

namespace MathlibExtTest.AlgebraicGeometry.ComplexAnalytificationProper

/-- `Spec ℂ`, as a scheme over itself, has at most one complex point. -/
private theorem subsingleton_complexPoints_spec :
    Subsingleton (ComplexPoints (𝟙 (Spec (.of ℂ)))) where
  allEq p q := ComplexPoints.ext <| (Category.comp_id p.hom).symm.trans <|
    p.hom_comp.trans <| q.hom_comp.symm.trans <| Category.comp_id q.hom

/-- The complex points of a proper scheme over `ℂ` form a compact Hausdorff space. -/
example {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [IsProper y] :
    CompactSpace (ComplexPoints y) ∧ T2Space (ComplexPoints y) := by
  have := subsingleton_complexPoints_spec
  have h := ComplexPoints.isProperMap_map (y' := 𝟙 _) y (Category.comp_id y)
  exact ⟨⟨h.isCompact_preimage isCompact_univ⟩, ComplexPoints.t2Space y⟩

/-! ### The affine line -/

/-- The structure morphism of the affine line over `ℂ`. -/
private def line : Spec (.of ℂ[X]) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private instance instIsSeparatedLine : IsSeparated line :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* ℂ[X]))))

/-- The point of the affine line with coordinate `a`. -/
private def point (a : ℂ) : ComplexPoints line :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)), by
    rw [line, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      simp
    rw [h]
    exact Spec.map_id _⟩

/-- The regular function on the affine line given by a polynomial. -/
private def function (P : ℂ[X]) : Γ(Spec (.of ℂ[X]), ⊤) := (Scheme.ΓSpecIso (.of ℂ[X])).inv P

private theorem eval_point (a : ℂ) (P : ℂ[X]) :
    ComplexPoints.eval (function P) (point a) (point a).mem_top = P.eval a := by
  change ((Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).appTop ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom) ((Scheme.ΓSpecIso (.of ℂ[X])).inv P) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp

private theorem exists_eq_point (p : ComplexPoints line) : ∃ a, p = point a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.hom
  have h : Spec.map (CommRingCat.ofHom Polynomial.C ≫ φ) = Spec.map (𝟙 _) := by
    rw [Spec.map_comp, hφ, Spec.map_id]
    exact p.hom_comp
  refine ⟨φ Polynomial.X, ComplexPoints.ext ?_⟩
  rw [← hφ]
  change Spec.map φ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (φ Polynomial.X)))
  congr 1
  ext c
  · refine (ConcreteCategory.congr_hom (Spec.map_injective h) c).trans ?_
    simp
  · simp

/-- The coordinate separates the points `0` and `1`, so they have disjoint neighbourhoods and
distinct underlying points of the scheme. -/
example : (∃ U V : Set (ComplexPoints line), IsOpen U ∧ IsOpen V ∧ point 0 ∈ U ∧ point 1 ∈ V ∧
    Disjoint U V) ∧ (point 0).schemePoint ≠ (point 1).schemePoint := by
  have h : point 0 ≠ point 1 := fun h ↦ by
    have h' := congrArg
      (fun p : ComplexPoints line ↦ ComplexPoints.eval (function Polynomial.X) p p.mem_top) h
    simp [eval_point] at h'
  have := ComplexPoints.t2Space line
  exact ⟨t2_separation h, ComplexPoints.schemePoint_injective.ne h⟩

private theorem continuous_coordinate :
    Continuous (ComplexPoints.evalExtend (y := line) ⊤ (function Polynomial.X)) := by
  have h := ComplexPoints.continuousOn_evalExtend (y := line) ⊤ (function Polynomial.X)
  rwa [show {p : ComplexPoints line | p.Mem ⊤} = Set.univ from
    Set.eq_univ_of_forall fun p ↦ p.mem_top, continuousOn_univ] at h

private theorem coordinate_point (a : ℂ) :
    ComplexPoints.evalExtend ⊤ (function Polynomial.X) (point a) = a := by
  rw [ComplexPoints.evalExtend_of_mem _ (point a).mem_top, eval_point, Polynomial.eval_X]

/-- The complex points of the affine line do not form a compact space. -/
example : ¬ CompactSpace (ComplexPoints line) := by
  intro h
  have hc := isCompact_range continuous_coordinate
  rw [Function.Surjective.range_eq fun a ↦ ⟨point a, coordinate_point a⟩] at hc
  exact noncompact_univ ℂ hc

/-- The closed unit disc of the affine line is compact, since polynomials are bounded on it. -/
example : IsCompact {p : ComplexPoints line |
    ‖ComplexPoints.evalExtend ⊤ (function Polynomial.X) p‖ ≤ 1} := by
  have h := ComplexPoints.isCompact_inter_setOf_mem (isAffineOpen_top (Spec (.of ℂ[X])))
    (isClosed_le continuous_coordinate.norm continuous_const (g := fun _ ↦ (1 : ℝ))) fun g ↦ by
      let P : ℂ[X] := (Scheme.ΓSpecIso (.of ℂ[X])).hom g
      have hg : g = function P := by simp [P, function]
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        P.continuous.continuousOn
      refine ⟨B, fun p hp hpU ↦ ?_⟩
      obtain ⟨a, rfl⟩ := exists_eq_point p
      rw [Set.mem_ofPred_eq, coordinate_point] at hp
      rw [hg, eval_point]
      exact hB a (by simpa using hp)
  rwa [show {p : ComplexPoints line | p.Mem ⊤} = Set.univ from
    Set.eq_univ_of_forall fun p ↦ p.mem_top, Set.inter_univ] at h

/-- The extension by zero of a regular function on an open subset of the affine line that does not
contain the point `0` vanishes at that point. -/
example (V : (Spec (.of ℂ[X])).Opens) (g : Γ(Spec (.of ℂ[X]), V)) (hV : ¬ (point 0).Mem V) :
    ComplexPoints.evalExtend V g (point 0) = 0 :=
  ComplexPoints.evalExtend_of_notMem g hV

end MathlibExtTest.AlgebraicGeometry.ComplexAnalytificationProper
