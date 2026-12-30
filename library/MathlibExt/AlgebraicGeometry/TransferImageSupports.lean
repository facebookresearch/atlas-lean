/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.TransferComponentDominance
import MathlibExt.AlgebraicGeometry.IsFiniteOfComp
import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage

/-!
# Projected components of an intersection of finite correspondences

Project the reduced induced scheme on each component. Its scheme-theoretic image
is reduced, and its finiteness over the source descends along the surjection
from the component.
-/

set_option backward.isDefEq.respectTransparency false
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

open Scheme.IdealSheafData

/-- For composable generators on smooth separated finite type schemes over a field in
`Type` and a composition projection, the closure of the projected generic point of each
intersection component is the support of a generator from the first scheme to the last.
Finiteness over the first scheme uses
`IsFinite.of_comp_of_surjective` and the range uses `composition_genericPoint`. -/
theorem exists_composition_image (P : CompositionProjection g h)
    (z : irreducibleComponents (compositionScheme g h)) :
    ∃ d : Generator U Y, (d.support : Set _) = closure {P.map z.2.1.genericPoint} := by
  let C : TopologicalSpace.Closeds (compositionScheme g h) :=
    ⟨z, isClosed_of_mem_irreducibleComponents _ z.2⟩
  let c := (vanishingIdeal C).subschemeι
  let f := c ≫ P.map
  let π : productScheme U Y ⟶ U.scheme.left := pullback.fst U.scheme.hom Y.scheme.hom
  let a : compositionScheme g h ⟶ g.presentation.scheme :=
    pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _
  let b := g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom
  have ha : IsFinite a := MorphismProperty.of_isPullback (P := @IsFinite)
    (composition_isPullback g h).flip h.presentation.finite
  have hb : IsFinite b := g.presentation.finite
  have hp : P.map ≫ π = a ≫ b := by
    unfold π
    rw [P.fst_eq]
    simp only [a, b, Category.assoc, leftInclusion, pullback.condition_assoc]
  have hπ : IsFinite (P.map ≫ π) := by rw [hp]; infer_instance
  have hπ' : IsFinite (f ≫ π) := by
    rw [show f = c ≫ P.map from rfl, Category.assoc]
    infer_instance
  have hcomp : IsFinite (f.toImage ≫ f.imageι ≫ π) := by
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact hπ'
  have : LocallyOfFiniteType π := inferInstanceAs
    (LocallyOfFiniteType (pullback.fst U.scheme.hom Y.scheme.hom))
  have : IsSeparated π := inferInstanceAs (IsSeparated (pullback.fst U.scheme.hom Y.scheme.hom))
  have hd : IsFinite (f.imageι ≫ π) := IsFinite.of_comp_of_surjective f.toImage _
  have hz := z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ z.2)
  have hr : Set.range f.imageι = closure {P.map z.2.1.genericPoint} := by
    rw [f.range_imageι]
    change closure (Set.range (P.map ∘ c)) = _
    rw [Set.range_comp, show Set.range c = z.val from range_subschemeι_vanishingIdeal C]
    exact (hz.image P.map.continuous).def.symm
  have hr' : Set.range (f.imageι ≫ π) = Set.range b := by
    rw [← f.toImage.surjective.range_comp (f.imageι ≫ π)]
    change Set.range (f.toImage ≫ f.imageι ≫ π) = _
    rw [Scheme.Hom.toImage_imageι_assoc]
    change Set.range ((P.map ≫ π) ∘ c) = _
    rw [Set.range_comp, show Set.range c = z.val from range_subschemeι_vanishingIdeal C,
      ← hz.def, ← (P.map ≫ π).isClosedMap.closure_image_eq_of_continuous (P.map ≫ π).continuous,
      Set.image_singleton, hp, Scheme.Hom.comp_apply]
    have he : a z.2.1.genericPoint = genericPoint g.presentation.scheme :=
      composition_genericPoint g h z
    rw [he, ← Set.image_singleton, b.isClosedMap.closure_image_eq_of_continuous b.continuous,
      (genericPoint_spec g.presentation.scheme).def, Set.image_univ]
  have := isReduced_subscheme_vanishingIdeal C
  have : IrreducibleSpace f.image := by
    change IrreducibleSpace (f.ker.support : Set (productScheme U Y))
    apply Subtype.irreducibleSpace
    rw [← f.ker.range_subschemeι]
    change IsIrreducible (Set.range f.imageι)
    rw [hr]
    exact isIrreducible_singleton.closure
  have := isIntegral_of_irreducibleSpace_of_isReduced f.image
  have : IsNoetherian f.image :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (f.imageι ≫ π)
      __ := QuasiCompact.compactSpace_of_compactSpace (f.imageι ≫ π) }
  let D : TopologicalSpace.Closeds (productScheme U Y) :=
    ⟨closure {P.map z.2.1.genericPoint}, isClosed_closure⟩
  refine ⟨⟨D, ⟨{ scheme := f.image
                 inclusion := f.imageι
                 finite := hd
                 support_eq := hr
                 component := ?_ }⟩⟩, rfl⟩
  obtain ⟨u, hu⟩ := g.presentation.component
  exact ⟨u, hr'.trans hu⟩

end MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
