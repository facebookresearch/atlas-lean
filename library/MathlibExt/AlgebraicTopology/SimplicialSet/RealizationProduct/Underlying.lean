/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Sites.Point.Basic
import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing

/-!
# Points of a product of simplicial sets

For any simplicial sets `X` and `Y`, the realization of their projections gives a bijection
from the points of `|X ⊗ Y|` to the pairs of points of `|X|` and `|Y|`.
-/

public noncomputable section

open CategoryTheory Limits Convexity MonoidalCategory
open scoped Simplicial

universe u

namespace SSet

private theorem prefixMass {n m : ℕ} (p : StdSimplex ℝ (Fin (n + 1)))
    (f : Fin (n + 1) → Fin (m + 1)) (j : Fin (m + 1)) :
    ∑ b ∈ Finset.Iic j, (p.map f).weights b = ∑ i ∈ Finset.univ.filter (f · ≤ j), p.weights i := by
  simp_rw [StdSimplex.weights_map_apply]
  simpa only [Finset.mem_Iic] using
    Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.Iic j) f (fun i => p.weights i)

private theorem not_lt_of_map_eq {n m : ℕ} (p : StdSimplex ℝ (Fin (n + 1)))
    (hp : ∀ i, 0 < p.weights i) {f g : Fin (n + 1) →o Fin (m + 1)}
    (h : p.map f = p.map g) (i : Fin (n + 1)) : ¬f i < g i := by
  intro hi
  have hsub : Finset.univ.filter (g · ≤ f i) ⊆ Finset.univ.filter (f · ≤ f i) := by
    intro b hb
    have hb' : g b ≤ f i := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.monotone
      (le_of_not_ge fun hib => (hi.trans_le (g.monotone hib)).not_ge hb')⟩
  have hlt := Finset.sum_lt_sum_of_subset (f := fun b => p.weights b) hsub
    (i := i) (by simp) (by simpa using hi.not_ge) (hp i) (fun b _ _ => (hp b).le)
  rw [← prefixMass, ← prefixMass, h] at hlt
  exact hlt.false

private abbrev weightsFunctor := SimplexCategory.toTop.{u} ⋙ forget TopCat

private theorem commonRefinements : IsCofiltered weightsFunctor.{u}.Elements where
  nonempty := ⟨weightsFunctor.elementsMk ⦋0⦌ (ULift.up (StdSimplex.single 0))⟩
  cone_objs := by
    intro X Y
    obtain ⟨S, z, hz⟩ := exists_shuffleCell_mem_range X.val.down Y.val.down
    refine ⟨weightsFunctor.elementsMk ⦋X.obj.len + Y.obj.len⦌ (ULift.up z),
      ⟨SimplexCategory.Hom.mk ⟨S.projA, S.monoA⟩, ?_⟩,
      ⟨SimplexCategory.Hom.mk ⟨S.projB, S.monoB⟩, ?_⟩, trivial⟩
    · exact congrArg ULift.up (congrArg Prod.fst hz)
    · exact congrArg ULift.up (congrArg Prod.snd hz)
  cone_maps := by
    rintro X Y ⟨f, hf⟩ ⟨g, hg⟩
    obtain ⟨d, θ, _, p, hp, hx⟩ := StdSimplex.exists_support_face_mono X.val.down
    refine ⟨weightsFunctor.elementsMk ⦋d⦌ (ULift.up p), ⟨θ, congrArg ULift.up hx⟩, ?_⟩
    have he : p.map (f.toOrderHom.comp θ.toOrderHom) = p.map (g.toOrderHom.comp θ.toOrderHom) := by
      change p.map (f.toOrderHom ∘ θ.toOrderHom) = p.map (g.toOrderHom ∘ θ.toOrderHom)
      rw [StdSimplex.map_comp p θ.toOrderHom f.toOrderHom,
        StdSimplex.map_comp p θ.toOrderHom g.toOrderHom, hx]
      exact congrArg ULift.down (hf.trans hg.symm)
    apply Functor.Elements.hom_ext
    ext i
    exact le_antisymm (le_of_not_gt (not_lt_of_map_eq p hp he.symm i))
      (le_of_not_gt (not_lt_of_map_eq p hp he i))

private def simplexPoint :
    GrothendieckTopology.Point.{u} (⊥ : GrothendieckTopology SimplexCategory) where
  fiber := weightsFunctor
  isCofiltered := commonRefinements
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR x := by
    obtain rfl : R = ⊤ := by simpa using hR
    exact ⟨X, 𝟙 _, by simp, x, by rw [weightsFunctor.map_id X]; rfl⟩

private def underlyingFiberIso : SSet.toTop.{u} ⋙ forget TopCat ≅
    simplexPoint.{u}.presheafFiber (A := Type u) := by
  let L := SSet.toTop.{u} ⋙ forget TopCat
  let P := simplexPoint.{u}.presheafFiber (A := Type u)
  let e : uliftYoneda.{u} ⋙ L ≅ weightsFunctor.{u} :=
    (Functor.associator stdSimplex toTop (forget TopCat)).symm ≪≫
      Functor.isoWhiskerRight toTopSimplex (forget TopCat)
  let d : uliftYoneda.{u} ⋙ P ≅ weightsFunctor.{u} :=
    Functor.isoWhiskerRight uliftYonedaIsoShrinkYoneda P ≪≫
      simplexPoint.{u}.shrinkYonedaCompPresheafFiberIso
  have hPcol : PreservesColimitsOfSize.{0, u} P := by
    dsimp [P, GrothendieckTopology.Point.presheafFiber]
    infer_instance
  have hL := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u} e
  have hP := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u} d
  exact Functor.leftKanExtensionUnique L e.inv P d.inv

/-- Sending a simplicial set to the set of points of its realization preserves finite limits. -/
theorem preservesFiniteLimits_toTop_comp_forget :
    PreservesFiniteLimits (SSet.toTop.{u} ⋙ forget TopCat) :=
  preservesFiniteLimits_of_natIso underlyingFiberIso.symm

/-- The canonical map from the realization of the degreewise product of two simplicial sets
is a bijection onto the product of their realizations as sets. -/
theorem bijective_realizationProdComparison (X Y : SSet.{u}) :
    Function.Bijective (CartesianMonoidalCategory.prodComparison SSet.toTop X Y) := by
  let L := SSet.toTop.{u} ⋙ forget TopCat
  have hL : PreservesFiniteLimits L := preservesFiniteLimits_toTop_comp_forget
  exact (isIso_iff_bijective (CartesianMonoidalCategory.prodComparison L X Y)).1 inferInstance

end SSet
