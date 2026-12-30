/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The de Rham quotient in positive even degrees

On a smooth real manifold modeled on `Coordinates n` with `ExteriorTheory`, closed forms of
degree `2 * (q + 1)` modulo exact forms are isomorphic to the native cochain homology in that
degree. The isomorphism sends the class of each closed form to the class of the same form.

## References

- [J. Riou, *Homology and exactness of short complexes of modules*
  (`ShortComplex.moduleCatHomologyIso`, `ShortComplex.moduleCatCyclesIso_inv_π`)][riouModuleCat436]
-/

public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

/-- Three consecutive spaces of forms, with the exterior derivatives as arrows. -/
private abbrev formShortComplex (p : ℕ) : ShortComplex (ModuleCat.{0} ℝ) :=
  ShortComplex.moduleCatMk (d ℝ (Coordinates n) M p) (d ℝ (Coordinates n) M (p + 1))
    (LinearMap.ext fun α ↦ Subtype.ext (ExteriorTheory.square_zero p α))

/-- Identify the explicit pair of derivatives with the short complex used for native homology. -/
private def formShortComplexIso (p : ℕ) :
    formShortComplex (n := n) (M := M) p ≅ (realDeRhamComplex (n := n) (M := M)).sc (p + 1) := by
  let K := realDeRhamComplex (n := n) (M := M)
  refine ?_ ≪≫ (K.isoSc' p (p + 1) ((p + 1) + 1) (by simp) (by simp)).symm
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ <;>
    simp [K, realDeRhamComplex, formShortComplex, ShortComplex.moduleCatMk]

/-- The comparison through a short-complex isomorphism commutes with taking classes. -/
private theorem quotientComparison_apply {S T : ShortComplex (ModuleCat.{0} ℝ)} (e : S ≅ T)
    (x : S.moduleCatLeftHomologyData.K) :
    (S.moduleCatHomologyIso.symm ≪≫ ShortComplex.homologyMapIso e).hom.hom
      (S.moduleCatLeftHomologyData.π.hom x) =
      T.homologyπ.hom ((S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap e.hom).hom x) := by
  have comm : S.moduleCatLeftHomologyData.π ≫
      (S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap e.hom) =
      (S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap e.hom) ≫ T.homologyπ := by
    rw [← Category.assoc, ← S.moduleCatCyclesIso_inv_π, Category.assoc,
      ShortComplex.homologyπ_naturality, Category.assoc]
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f x) comm

-- Preserve the original name and its 103-character docstring line.
set_option linter.style.longLine.maxLineLength 103 in
/-- The native closed/exact quotient agrees with native cochain homology on each actual closed form. -/
@[nolint defsWithUnderscore]
def native_even_deRham_quotient_source (q : ℕ) : EvenDeRhamQuotientSource (n := n) (M := M) q := by
  let p := 2 * q + 1
  let K := realDeRhamComplex (n := n) (M := M)
  let S := formShortComplex (n := n) (M := M) p
  let e := formShortComplexIso (n := n) (M := M) p
  have middle : e.hom.τ₂ = 𝟙 _ := rfl
  have cycles : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap e.hom =
      closedFormCycles (n := n) (M := M) q := by
    apply (cancel_mono (K.iCycles (p + 1))).1
    change (_ ≫ _) ≫ (K.sc (p + 1)).iCycles = _ ≫ K.iCycles (p + 1)
    rw [Category.assoc, ShortComplex.cyclesMap_i, middle]
    change S.moduleCatCyclesIso.inv ≫ S.iCycles ≫ 𝟙 S.X₂ = _
    rw [Category.comp_id, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    symm
    unfold closedFormCycles HomologicalComplex.liftCycles'
    apply HomologicalComplex.liftCycles_i
  refine ⟨S.moduleCatHomologyIso.symm ≪≫ ShortComplex.homologyMapIso e, fun α ↦ ?_⟩
  have h := quotientComparison_apply e α
  rw [cycles] at h
  exact h
