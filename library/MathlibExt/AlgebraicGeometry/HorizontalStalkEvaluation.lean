/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels
public import MathlibExt.AlgebraicGeometry.HorizontalBundleSections
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Evaluation of horizontal germs

For a flat smooth connection with section calculus on a smooth real manifold
modeled on complex coordinate space, local existence and uniqueness make
evaluation of horizontal germs a bijection from the presheaf stalk to the fibre.
The final realization also assumes a smooth complex manifold structure and
sheafification of presheaves of complex modules. The stalk isomorphism induced
by sheafification identifies each section's germ with its sheaf germ.
-/

set_option backward.isDefEq.respectTransparency false
public noncomputable section

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M]

namespace MathlibExt.AlgebraicGeometry.HorizontalSections

open CategoryTheory.Limits Opposite

variable {n r : ℕ} [ChartedSpace (Coordinates n) M] {B : SmoothComplexBundle n M r}
  (A : SmoothConnection B) [SectionCalculus B A.value] (x : M)

private def evaluationCocone :
    Cocone ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙ horizontalPresheaf B A.value) where
  pt := ModuleCat.of ℂ (B.core.Fiber x)
  ι :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s : horizontalModule B A.value U.unop.1 =>
            s.val ⟨x, U.unop.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        ext s
        rfl }

private theorem raw_evaluation [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] (hA : IsFlat B A) :
    Function.Bijective (colimit.desc _ (evaluationCocone A x)).hom ∧
      ∀ (U : Opens M) (hx : x ∈ U) (s : horizontalModule B A.value U),
        (colimit.desc _ (evaluationCocone A x)).hom
          ((TopCat.Presheaf.germ (X := TopCat.of M) (horizontalPresheaf B A.value) U x hx).hom s) =
            s.val ⟨x, hx⟩ := by
  let G : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) := horizontalPresheaf B A.value
  have ev (U : Opens M) (hx : x ∈ U) (s : horizontalModule B A.value U) :
      (colimit.desc _ (evaluationCocone A x)).hom ((G.germ U x hx).hom s) =
        s.val ⟨x, hx⟩ := by
    have h := colimit.ι_desc (evaluationCocone A x) (op ⟨U, hx⟩)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) s
  refine ⟨⟨?_, ?_⟩, ev⟩
  · intro a b hab
    obtain ⟨U, hx, s, rfl⟩ := G.exists_germ_eq (x := x) a
    obtain ⟨V, hy, t, rfl⟩ := G.exists_germ_eq (x := x) b
    obtain ⟨W, i, j, hw, he⟩ := section_unique A x hx hy s t
      ((ev U hx s).symm.trans (hab.trans (ev V hy t)))
    exact G.germ_ext W hw (homOfLE i) (homOfLE j) he
  · intro e
    obtain ⟨U, hx, s, he⟩ := section_exists A hA x e
    exact ⟨(G.germ U x hx).hom s, (ev U hx s).trans he⟩

end MathlibExt.AlgebraicGeometry.HorizontalSections

/-- The actual horizontal germ is evaluated in the actual native bundle fibre. -/
def native_flat_horizontal_stalk_realization (n : ℕ) [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (r : ℕ) (B : SmoothComplexBundle n M r) (A : SmoothConnection B)
    [SectionCalculus B A.value] [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]
    (hA : IsFlat B A) (x : M) : FlatStalkRealization B A x := by
  let G : (TopCat.of M).Presheaf (ModuleCat.{0} ℂ) := horizontalPresheaf B A.value
  let m := toSheafify (Opens.grothendieckTopology M) G
  let φ := (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat.{0} ℂ) x).map m
  have hi : IsIso φ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := TopCat.of M) x _ G
  obtain ⟨hb, he⟩ := MathlibExt.AlgebraicGeometry.HorizontalSections.raw_evaluation A x hA
  refine ⟨(asIso φ).symm.toLinearEquiv.trans (LinearEquiv.ofBijective _ hb), ?_⟩
  intro U hx s
  have h : φ.hom ((G.germ U x hx).hom s) =
      (TopCat.Presheaf.germ (X := TopCat.of M) (horizontalSheaf B A.value).obj U x hx).hom
        (horizontalSheafSection B A U s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of M) U x hx m s
  rw [← h]
  exact (congrArg (LinearEquiv.ofBijective _ hb)
    ((asIso φ).toLinearEquiv.symm_apply_apply ((G.germ U x hx).hom s))).trans (he U hx s)
