/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.ColimitCriterion
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# The original maximal marking preserves native colimits of any shape

Every simplex of a presheaf colimit comes from an actual stage. In degree
one every stage edge is marked under maximal marking, so the same native
colimit point has precisely its full maximal marking. This proves
colimit preservation on the original carrier without a model structure.
The shape category may live in any universes; native small colimits are a
special case.
-/

noncomputable section
universe w v u
open CategoryTheory Limits Opposite
open scoped Simplicial

namespace SSet.Marked

/-- The legs of a colimit cocone of simplicial sets, of any shape, are jointly surjective in
every degree: the union of their images is a subcomplex through which every leg factors, so by
uniqueness of the descended map it is the whole colimit point. -/
private theorem jointly_surjective_of_isColimit {J : Type w} [Category.{v} J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (n : SimplexCategoryᵒᵖ)
    (x : c.pt.obj n) : ∃ (j : J) (y : (F.obj j).obj n), (c.ι.app j).app n y = x := by
  let S : Subfunctor c.pt := ⨆ j, Subfunctor.range (c.ι.app j)
  have hS : ∀ j, Subfunctor.range (c.ι.app j) ≤ S := fun j =>
    le_iSup (fun j => Subfunctor.range (c.ι.app j)) j
  let s : Cocone F :=
    { pt := S.toFunctor
      ι :=
        { app := fun j => Subfunctor.lift (c.ι.app j) (hS j)
          naturality := by
            intro j j' f
            rw [← cancel_mono S.ι]
            simp [Subfunctor.lift_ι] } }
  have h : hc.desc s ≫ S.ι = 𝟙 c.pt := hc.hom_ext fun j => by
    rw [← Category.assoc, hc.fac, Category.comp_id]
    exact Subfunctor.lift_ι (c.ι.app j) (hS j)
  have hx : x ∈ S.obj n := by
    have hmem := ((hc.desc s).app n x).2
    have he := ConcreteCategory.congr_hom (congr_app h n) x
    change ((hc.desc s).app n x : c.pt.obj n) = x at he
    rw [← he]
    exact hmem
  rw [Subfunctor.iSup_obj] at hx
  simp only [Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range] at hx
  obtain ⟨j, y, hy⟩ := hx
  exact ⟨j, y, hy⟩

/-- Maximal marking sends each original native colimit cocone, of any shape `J : Type w` with
`[Category.{v} J]`, to a genuine marked colimit cocone. Native small colimit cocones
(`J : Type u` with `[SmallCategory J]`) are the special case. -/
def maximalMapCoconeIsColimit {J : Type w} [Category.{v} J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) : IsColimit (maximal.mapCocone c) := by
  apply isColimitOfUnderlyingMarking
  · exact hc
  · intro e _
    obtain ⟨j, b, hb⟩ := jointly_surjective_of_isColimit hc (op ⦋1⦌) e
    exact ⟨j, b, Set.mem_univ _, hb⟩

/-- The actual maximal-marking functor preserves colimits of every size
(`PreservesColimitsOfSize.{v, w}`). Preservation of all original-value-universe small colimits
(`PreservesColimitsOfSize.{u, u}`) is the special case. -/
theorem maximal_preservesColimits : PreservesColimitsOfSize.{v, w} maximal.{u} where
  preservesColimitsOfShape := by
    intro J hJ
    exact
      { preservesColimit :=
          { preserves hc := ⟨maximalMapCoconeIsColimit hc⟩ } }

end SSet.Marked
