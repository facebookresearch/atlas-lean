/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AnalyticAffineCohomology
public import MathlibExt.AlgebraicGeometry.AnalyticCohomologicalDimension
public import MathlibExt.AlgebraicGeometry.AnalyticFiniteness
public import MathlibExt.AlgebraicGeometry.ComplexPointProperness

/-!
# Tests for the cohomology of analytic modules on complex points

The trivial line bundle and the empty divisor are instances of the data `Cocycle` and `Divisor`.
On a proper scheme the complex points are compact and Hausdorff, so the cohomology of the trivial
line bundle is spanned by finitely many classes, and all cohomology vanishes in large degrees.
Skyscraper modules have nonzero sections at their point and none elsewhere, on which functions act
through their values.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.ComplexPointProperness
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
open MathlibExt.AlgebraicGeometry.AnalyticMeromorphic
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology

namespace MathlibExtTest.AlgebraicGeometry.AnalyticCohomology

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-! ### Instances of the data -/

/-- The trivial line bundle. -/
def trivialCocycle : Cocycle X d Unit where
  dom _ := ⊤
  g _ _ _ := 1
  hol _ _ := holOn_const _ 1
  self _ _ _ := rfl
  mul _ _ _ _ _ _ _ := mul_one 1

/-- The empty divisor. -/
def emptyDivisor : Divisor X d Unit where
  dom _ := ⊤
  eqn _ _ := 1
  reg := univ
  hol _ := holOn_const _ 1
  cover _ := ⟨(), trivial⟩
  dense := dense_univ
  mem_reg _ _ _ := ⟨fun _ ↦ one_ne_zero, fun _ ↦ trivial⟩
  ratio _ _ _ _ _ := extendsAt_const _

/-- A constant function is a function with poles along the empty divisor. -/
example (c : ℂ) : (emptyDivisor X d).mero.pred ⊤ fun _ _ ↦ c :=
  (emptyDivisor X d).mero_pred_iff.2 ⟨fun _ h ↦ (h trivial).elim, fun _ h ↦ (h trivial).elim,
    fun _ _ _ _ ↦ ⟨0, (extendsAt_const c).mul ((extendsAt_const 1).pow 0)⟩⟩

/-! ### Proper schemes -/

example [IsProper X.hom] : CompactSpace (space X) := compactSpace_complexPoints (y := X.hom)

example [IsProper X.hom] : T2Space (space X) := t2Space_complexPoints (y := X.hom)

/-- The complex points of the point form a compact Hausdorff space. -/
example : CompactSpace (ComplexPoints (𝟙 (Spec (.of ℂ)))) ∧
    T2Space (ComplexPoints (𝟙 (Spec (.of ℂ)))) :=
  ⟨compactSpace_complexPoints, t2Space_complexPoints⟩

/-- On a proper scheme, finitely many classes span the cohomology of the trivial line bundle. -/
example [IsProper X.hom] [HasExt.{0} (AnalyticModules X d)] (q : ℕ) :
    ∃ (n : ℕ) (h : Fin n → Coh ⊤ ((trivialCocycle X d).bounded Unit ⊤) q),
      ∀ x : Coh ⊤ ((trivialCocycle X d).bounded Unit ⊤) q, ∃ r : Fin n → ℂ,
        x = ∑ i, mapCoh ((trivialCocycle X d).reindex (Q := ⊤) (Q' := ⊤) id (fun _ ↦ r i)
          ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial) (h i) := by
  have : CompactSpace (space X) := compactSpace_complexPoints (y := X.hom)
  have : T2Space (space X) := t2Space_complexPoints (y := X.hom)
  exact (trivialCocycle X d).exists_finite_span (fun _ ↦ ⟨(), trivial⟩) q

/-- On a proper scheme of dimension zero, the cohomology of degree at least two vanishes. -/
example [AnalyticManifold X 0] [IsProper X.hom] [HasExt.{0} (AnalyticModules X 0)]
    (M : AnalyticModules X 0) (ξ : Coh ⊤ M 2) : ξ = 0 := by
  have : CompactSpace (space X) := compactSpace_complexPoints (y := X.hom)
  have : T2Space (space X) := t2Space_complexPoints (y := X.hom)
  exact MathlibExt.AlgebraicGeometry.AnalyticCohomologicalDimension.coh_eq_zero M 1 le_rfl ξ

/-! ### Skyscraper modules -/

/-- Every complex number is the value of a section of the skyscraper over an algebraic open set that
contains its point. -/
example [RegularFunctions X d] (z : space X) (V : X.left.Opens) (h : z ∈ analyticOpen X V)
    (c : ℂ) : ∃ φ : (skyscraper X d z).val.obj (op (analyticOpen X V)),
      value X d z (analyticOpen X V) h φ = c :=
  ⟨(evalUnit X d z).val.app (op V) (ComplexPoints.constHom (y := X.hom) V c),
    (value_evalUnit_app X d z V _ h).trans (ComplexPoints.eval_constHom c z _)⟩

/-- The sections of the skyscraper away from its point are zero. -/
example (z : space X) (U : Opens (space X)) (h : z ∉ U)
    (φ ψ : (skyscraper X d z).val.obj (op U)) : φ = ψ :=
  ext_of_value X d z U φ ψ fun hz ↦ (h hz).elim

example (z : space X) (U : Opens (space X)) (h : z ∈ U)
    (f : (holomorphicRingSheaf X d).obj.obj (op U)) (φ : (skyscraper X d z).val.obj (op U)) :
    value X d z U h (f • φ) = valueAt X d z U h f * value X d z U h φ :=
  value_smul X d z U h f φ

end MathlibExtTest.AlgebraicGeometry.AnalyticCohomology
