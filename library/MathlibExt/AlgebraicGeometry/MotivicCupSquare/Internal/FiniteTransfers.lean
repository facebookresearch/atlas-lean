/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
import MathlibExt.AlgebraicGeometry.Immersions
import MathlibExt.AlgebraicGeometry.TransferProjectionSquare
import MathlibExt.AlgebraicGeometry.VanishingIdeal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Finite correspondences: graphs, compositions and two-fold covers

Finite correspondences between smooth schemes over a field are formal sums of generators, integral
closed subschemes `Z` of `U × X` which are finite and surjective over a connected component of `U`.
This file determines the cycles of graphs from the supports of the generators.

Suppose that finite correspondences form a category whose composition is biadditive and in which
taking graphs is functorial. Then composition with the graph of a closed immersion between integral
schemes is the direct image of cycles, and composition of the graph of an isomorphism with cycles to
an integral scheme is the inverse image. Let `m` be a finite surjective morphism of integral
schemes, and let `s` be an involution of its source over its target. Under the conditions stated in
the section on two-fold covers, the graph of `m` followed by its transposed graph is the sum of the
identity and of the graph of `s`.
-/

set_option autoImplicit false

/-! ## Supports and degrees of the generators of finite correspondences

A generator of the group of finite correspondences from `U` to `X` is an integral closed subscheme
of `U × X` which is finite over `U` and maps onto a connected component of `U`. This section shows
that a generator is determined by its support, that two generators with nested supports are equal,
and that its degree over `U` can be computed on any integral closed subscheme with that support.
It also identifies the cycle of the graph of a morphism: its coefficient is `1` at the generators
whose support lies on the graph, and `0` at the others.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels

variable {k : Type} [Field k]

variable {U X Y : SmoothScheme k}

/- A generator of the group of finite correspondences from `U` to `X` is determined by its support
in `U × X`. -/
private theorem generator_ext {g g' : Generator U X}
    (h : (g.support : Set (productScheme U X)) = g'.support) : g = g' := by
  obtain ⟨s, r⟩ := g
  obtain ⟨s', r'⟩ := g'
  obtain rfl : s = s' := SetLike.coe_injective h
  rfl

/-- The projection to `U` of a generator of the finite correspondences from `U` to `X`. -/
public abbrev toSource (g : Generator U X) : g.presentation.scheme ⟶ U.scheme.left :=
  g.presentation.inclusion ≫ pullback.fst U.scheme.hom X.scheme.hom

/- The projection to `X` of a generator of the finite correspondences from `U` to `X`. -/
private abbrev toTarget (g : Generator U X) : g.presentation.scheme ⟶ X.scheme.left :=
  g.presentation.inclusion ≫ pullback.snd U.scheme.hom X.scheme.hom

/- The underlying set of the closed subscheme of `U × X` which presents a generator of the finite
correspondences from `U` to `X` is the support of the generator. -/
private theorem range_inclusion (g : Generator U X) :
    Set.range g.presentation.inclusion = (g.support : Set (productScheme U X)) :=
  g.presentation.support_eq

/- The image of the generic point of an irreducible and quasi-sober space under a continuous map is
a generic point of the closure of the range. -/
private theorem isGenericPoint_range {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [QuasiSober Z] [IrreducibleSpace Z] (f : Z → W) (hf : Continuous f) :
    IsGenericPoint (f (genericPoint Z)) (closure (Set.range f)) := by
  have h := (genericPoint_spec Z).image hf
  rwa [Set.image_univ] at h

/- The image in `U` of a generator of the finite correspondences from `U` to `X` is closed. -/
private theorem isClosed_range_toSource (g : Generator U X) : IsClosed (Set.range (toSource g)) :=
  (toSource g).isClosedMap.isClosed_range

private theorem isGenericPoint_toSource (g : Generator U X) :
    IsGenericPoint (toSource g (genericPoint g.presentation.scheme)) (Set.range (toSource g)) := by
  have h := isGenericPoint_range (toSource g) (toSource g).continuous
  rwa [(isClosed_range_toSource g).closure_eq] at h

/- The image in `U × X` of the generic point of the integral scheme which presents a generator of
the finite correspondences from `U` to `X` is a generic point of the support of the generator. -/
private theorem isGenericPoint_support (g : Generator U X) :
    IsGenericPoint (g.presentation.inclusion (genericPoint g.presentation.scheme))
      (g.support : Set (productScheme U X)) := by
  have h := isGenericPoint_range g.presentation.inclusion g.presentation.inclusion.continuous
  rwa [g.presentation.inclusion.isClosedEmbedding.isClosed_range.closure_eq, range_inclusion] at h

/- The image in `U` of a generator of the finite correspondences from `U` to `X` is the connected
component in `U` of each of its points. -/
private theorem range_toSource_eq_connectedComponent (g : Generator U X) (z : g.presentation.scheme)
    :
    Set.range (toSource g) = connectedComponent (toSource g z) := by
  obtain ⟨u, hu⟩ := g.presentation.component
  have hz : toSource g z ∈ connectedComponent u := hu ▸ Set.mem_range_self z
  rw [hu, connectedComponent_eq hz]

/- The first projection of `U × X` sends the support of a generator of the finite correspondences
from `U` to `X` onto the image of the generator in `U`. -/
private theorem fst_image_support (g : Generator U X) :
    (pullback.fst U.scheme.hom X.scheme.hom) '' (g.support : Set (productScheme U X)) =
      Set.range (toSource g) := by
  rw [← range_inclusion, ← Set.range_comp]
  rfl

/- Two generators whose images in the source meet have the same image. -/
private theorem range_toSource_eq {g : Generator U X} {g' : Generator U Y}
    (h : (Set.range (toSource g) ∩ Set.range (toSource g')).Nonempty) :
    Set.range (toSource g) = Set.range (toSource g') := by
  obtain ⟨_, ⟨z, rfl⟩, ⟨z', hz'⟩⟩ := h
  rw [range_toSource_eq_connectedComponent g z, range_toSource_eq_connectedComponent g' z', hz']

/- Specialisations inside a fibre of a finite morphism are trivial. -/
private theorem eq_of_specializes_of_finite {Z W : Scheme.{0}} (f : Z ⟶ W) [IsFinite f] {x y : Z}
    (h : x ⤳ y) (hf : f x = f y) : x = y := by
  have hd := f.isDiscrete_preimage_singleton (f y)
  have : DiscreteTopology (f ⁻¹' {f y}) := hd.to_subtype
  have h' : (⟨x, hf⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := by
    rwa [subtype_specializes_iff]
  exact congrArg Subtype.val h'.eq

-- Two generators are equal if the support of the first one is contained in that of the second one.
public theorem generator_eq_of_support_subset {g g' : Generator U X}
    (h : (g.support : Set (productScheme U X)) ⊆ g'.support) : g = g' := by
  let ξ := genericPoint g.presentation.scheme
  let ξ' := genericPoint g'.presentation.scheme
  have hξ : g.presentation.inclusion ξ ∈ Set.range g'.presentation.inclusion := by
    rw [range_inclusion]
    exact h (range_inclusion g ▸ Set.mem_range_self ξ)
  obtain ⟨y, hy⟩ := hξ
  have hs : toSource g' y = toSource g ξ :=
    congrArg (pullback.fst U.scheme.hom X.scheme.hom) hy
  have hr : Set.range (toSource g) = Set.range (toSource g') :=
    range_toSource_eq ⟨_, ⟨ξ, rfl⟩, ⟨y, hs⟩⟩
  have hgen : toSource g ξ = toSource g' ξ' :=
    (isGenericPoint_toSource g).eq (hr ▸ isGenericPoint_toSource g')
  have hyξ : ξ' = y := eq_of_specializes_of_finite (toSource g')
    ((genericPoint_spec g'.presentation.scheme).specializes (Set.mem_univ y))
    (hgen.symm.trans hs.symm)
  apply generator_ext
  rw [← (isGenericPoint_support g).def, ← (isGenericPoint_support g').def]
  change closure {g.presentation.inclusion ξ} = closure {g'.presentation.inclusion ξ'}
  rw [hyξ, hy]

/- The degree of a generator of the finite correspondences from `U` to `X` over its image in `U`:
the degree of the extension of residue fields at its generic point. -/
private def degree (g : Generator U X) : ℕ :=
  (toSource g).residueDegree (genericPoint g.presentation.scheme)

/- Let `g` be a generator of the finite correspondences from `U` to `X`, and let `Z` be an integral
closed subscheme of `U × X` whose underlying set is the support of `g`. The degree of `g` over `U`
is the degree of the extension of residue fields at the generic point of `Z`. -/
private theorem degree_eq (g : Generator U X) {Z : Scheme.{0}} [IsIntegral Z]
    (i : Z ⟶ productScheme U X)
    [IsClosedImmersion i] (h : Set.range i = (g.support : Set (productScheme U X))) :
    degree g = (i ≫ pullback.fst U.scheme.hom X.scheme.hom).residueDegree (genericPoint Z) := by
  obtain ⟨e, he⟩ := IsClosedImmersion.exists_iso_hom_comp_eq_of_range_eq i g.presentation.inclusion
    (h.trans (range_inclusion g).symm)
  have h' : i ≫ pullback.fst U.scheme.hom X.scheme.hom = e.hom ≫ toSource g := by
    rw [← he, Category.assoc]
  rw [h', Scheme.Hom.residueDegree_comp,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks e.hom, mul_one,
    genericPoint_eq_of_isOpenImmersion]
  rfl

/- The residue extensions of a finite morphism have positive degree: they are finite. -/
private theorem residueDegree_pos_of_finite {Z W : Scheme.{0}} (f : Z ⟶ W) [IsFinite f] (z : Z) :
    0 < f.residueDegree z := by
  rw [Scheme.Hom.residueDegree_pos_iff]
  have h₁ : (f.stalkMap z ≫ Z.residue z).hom.QuasiFinite := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.QuasiFinite.of_finite
      (RingHom.Finite.of_surjective _ (Z.residue_surjective z))).comp (f.quasiFiniteAt z)
  rw [← Scheme.residue_residueFieldMap, CommRingCat.hom_comp] at h₁
  have h₂ : (f.residueFieldMap z).hom.QuasiFinite := h₁.of_comp
  algebraize [(f.residueFieldMap z).hom]
  exact Module.Finite.of_quasiFinite

/- The degree over `U` of a generator of the finite correspondences from `U` to `X` is positive. -/
private theorem degree_pos (g : Generator U X) : 0 < degree g := residueDegree_pos_of_finite _ _

/- The generator of the finite correspondences from `U` to `X` given by an integral Noetherian
closed subscheme of `U × X` which is finite over `U` and whose image in `U` is a connected
component. -/
private def ofClosedImmersion {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
    (i : Z ⟶ productScheme U X) [IsClosedImmersion i]
    [IsFinite (i ≫ pullback.fst U.scheme.hom X.scheme.hom)]
    (h : ∃ u : U.scheme.left, Set.range (i ≫ pullback.fst U.scheme.hom X.scheme.hom) =
      connectedComponent u) : Generator U X where
  support := ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩
  represented := ⟨{ scheme := Z, inclusion := i, support_eq := rfl, component := h }⟩

/-! ### Cycles of graphs -/

-- The graph `U ⟶ U × X` of a morphism `U ⟶ X` of smooth schemes over a field is a closed immersion.
public instance graphMap_isClosedImmersion (f : U ⟶ X) : IsClosedImmersion (graphMap f) := by
  have h {A B S : Scheme.{0}} (a : A ⟶ S) (f : A ⟶ B) (g : B ⟶ S) [IsSeparated g]
      (w : 𝟙 A ≫ a = f ≫ g) : IsClosedImmersion (pullback.lift (𝟙 A) f w) := by
    obtain rfl : a = f ≫ g := (Category.id_comp a).symm.trans w
    infer_instance
  exact h _ _ _ _

/- The first projection of the graph of a morphism `U ⟶ X` of smooth schemes over a field is the
identity of `U`. -/
@[simp]
private theorem graphMap_fst (f : U ⟶ X) :
    graphMap f ≫ pullback.fst U.scheme.hom X.scheme.hom = 𝟙 _ := pullback.lift_fst _ _ _

/- The second projection of the graph of a morphism `f : U ⟶ X` of smooth schemes over a field is
`f`. -/
@[simp]
private theorem graphMap_snd (f : U ⟶ X) :
    graphMap f ≫ pullback.snd U.scheme.hom X.scheme.hom = f.left := pullback.lift_snd _ _ _

/- The first projection of `U × X` sends the point of the graph of a morphism `U ⟶ X` given by a
point `u` of `U` to `u`. -/
private theorem fst_graphMap_apply (f : U ⟶ X) (u : U.scheme.left) :
    pullback.fst U.scheme.hom X.scheme.hom (graphMap f u) = u :=
  congrArg (fun a : U.scheme.left ⟶ U.scheme.left => a u) (graphMap_fst f)

/- The graph of a morphism `U ⟶ X` of smooth schemes over a field gives a generator of the finite
correspondences from `U` to `X` for each irreducible component of `U`. The support of this generator
is the image of the component in the graph. -/
private theorem support_graph (G : GraphSystem k) (f : U ⟶ X)
    (z : irreducibleComponents U.scheme.left) :
    (((G.geometry U X f).image z).support : Set (productScheme U X)) = graphMap f '' z.1 := by
  have hz : IsClosed z.1 := isClosed_of_mem_irreducibleComponents _ z.2
  have h : IsGenericPoint z.2.1.genericPoint z.1 := z.2.1.isGenericPoint_genericPoint hz
  refine ((G.geometry U X f).image_eq z).trans ((h.image (graphMap f).continuous).def.trans ?_)
  exact ((graphMap f).isClosedEmbedding.isClosedMap _ hz).closure_eq

/- The image in `U` of a generator of the finite correspondences from `U` to `X` is an irreducible
component of `U`. -/
private theorem range_toSource_mem_irreducibleComponents (g : Generator U X) :
    Set.range (toSource g) ∈ irreducibleComponents U.scheme.left := by
  have hi : IsIrreducible (Set.range (toSource g)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (toSource g).continuous.continuousOn
  refine ⟨hi, fun t ht hle => ?_⟩
  let ξ := genericPoint g.presentation.scheme
  rw [range_toSource_eq_connectedComponent g ξ]
  exact ht.isConnected.isPreconnected.subset_connectedComponent (hle (Set.mem_range_self ξ))

-- The cycle of the graph of a morphism has coefficient `1` at the generators whose support lies on
-- the graph, and `0` at all other generators.
public theorem graphCycle_apply (G : GraphSystem k) (f : U ⟶ X) (g : Generator U X)
    [Decidable ((g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f))] :
    graphCycle G f g =
      if (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f) then 1 else 0 := by
  classical
  let := U.noetherian
  let : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  have hsum : graphCycle G f g = ∑ z : irreducibleComponents U.scheme.left,
      if (G.geometry U X f).image z = g then (1 : ℤ) else 0 := by
    change (GraphGeometry.cycle _) g = _
    unfold GraphGeometry.cycle
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [generatorCycle, Finsupp.single_apply]
  rw [hsum]
  split_ifs with hg
  · let z₀ : irreducibleComponents U.scheme.left :=
      ⟨Set.range (toSource g), range_toSource_mem_irreducibleComponents g⟩
    have h₀ : (G.geometry U X f).image z₀ = g := by
      apply generator_ext
      rw [support_graph]
      apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        have hy : g.presentation.inclusion y ∈ (g.support : Set (productScheme U X)) :=
          range_inclusion g ▸ Set.mem_range_self y
        obtain ⟨u, hu⟩ := hg hy
        have : toSource g y = u := by
          change pullback.fst U.scheme.hom X.scheme.hom (g.presentation.inclusion y) = u
          rw [← hu, fst_graphMap_apply]
        rwa [this, hu]
      · intro p hp
        obtain ⟨u, rfl⟩ := hg hp
        refine ⟨u, ?_, rfl⟩
        change u ∈ Set.range (toSource g)
        rw [← fst_image_support]
        exact ⟨_, hp, fst_graphMap_apply f u⟩
    have h₁ (z : irreducibleComponents U.scheme.left) :
        (G.geometry U X f).image z = g ↔ z = z₀ := by
      refine ⟨fun h => ?_, fun h => h ▸ h₀⟩
      have hz := support_graph G f z
      have hz₀ := support_graph G f z₀
      rw [h] at hz
      rw [h₀] at hz₀
      exact Subtype.ext ((graphMap f).isClosedEmbedding.injective.image_injective
        (hz.symm.trans hz₀))
    simp [h₁]
  · refine Finset.sum_eq_zero fun z _ => ?_
    rw [ite_eq_right]
    rintro rfl
    rw [support_graph] at hg
    exact hg (Set.image_subset_range _ _)

-- A generator from `U` to `X` whose support lies on the graph of `f : U ⟶ X` is a closed subscheme
-- of `U`, included in `U × X` by the graph.
public theorem inclusion_eq_toSource_comp_graphMap (f : U ⟶ X) (g : Generator U X)
    (h : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f)) :
    IsClosedImmersion (toSource g) ∧ g.presentation.inclusion = toSource g ≫ graphMap f := by
  obtain ⟨w, hw, -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced
    (graphMap f) g.presentation.inclusion (by rwa [range_inclusion])
  have h₁ : IsClosedImmersion (w ≫ graphMap f) := by rw [hw]; infer_instance
  have h₂ : toSource g = w := by rw [toSource, ← hw, Category.assoc, graphMap_fst, Category.comp_id]
  rw [h₂]
  exact ⟨.of_comp w (graphMap f), hw.symm⟩

/- Let `g` be a generator of the finite correspondences from `U` to `X` whose support lies on the
graph of a morphism `f : U ⟶ X`. The projection of `g` to `X` is its projection to `U` followed by
`f`. -/
private theorem toTarget_of_support_subset (f : U ⟶ X) (g : Generator U X)
    (h : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f)) :
    toTarget g = toSource g ≫ f.left := by
  rw [toTarget, (inclusion_eq_toSource_comp_graphMap f g h).2, Category.assoc, graphMap_snd]

/-! ### Supports of compositions -/

/- The map of products `U × X ⟶ U' × X'` induced by two morphisms. -/
private def productMap {U' X' : SmoothScheme k} (f : U ⟶ U') (φ : X ⟶ X') :
    productScheme U X ⟶ productScheme U' X' :=
  pullback.map _ _ _ _ f.left φ.left (𝟙 _) (by simp) (by simp)

/- The first projection of the product `U × X ⟶ U' × X'` of two morphisms `f : U ⟶ U'` and
`φ : X ⟶ X'` is the first projection of `U × X` followed by `f`. -/
@[reassoc (attr := simp)]
private theorem productMap_fst {U' X' : SmoothScheme k} (f : U ⟶ U') (φ : X ⟶ X') :
    productMap f φ ≫ pullback.fst U'.scheme.hom X'.scheme.hom =
      pullback.fst U.scheme.hom X.scheme.hom ≫ f.left := pullback.lift_fst _ _ _

/- The second projection of the product `U × X ⟶ U' × X'` of two morphisms `f : U ⟶ U'` and
`φ : X ⟶ X'` is the second projection of `U × X` followed by `φ`. -/
@[simp]
private theorem productMap_snd {U' X' : SmoothScheme k} (f : U ⟶ U') (φ : X ⟶ X') :
    productMap f φ ≫ pullback.snd U'.scheme.hom X'.scheme.hom =
      pullback.snd U.scheme.hom X.scheme.hom ≫ φ.left := pullback.lift_snd _ _ _

/- The projection of the composition scheme of a generator from `U` to `X` and of a generator from
`X` to `Y` to the first generator. -/
private def compositionLeft (g : Generator U X) (h : Generator X Y) :
    compositionScheme g h ⟶ g.presentation.scheme :=
  pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _

/- The projection of the composition scheme of a generator from `U` to `X` and of a generator from
`X` to `Y` to the second generator. -/
private def compositionRight (g : Generator U X) (h : Generator X Y) :
    compositionScheme g h ⟶ h.presentation.scheme :=
  pullback.snd (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _

/- Let `g` be a generator of the finite correspondences from `U` to `X` and `h` one from `X` to
`Y`. On their composition scheme, the projection to `g` followed by the projection of `g` to `X` is
the projection to `h` followed by the projection of `h` to `X`. -/
private theorem composition_condition (g : Generator U X) (h : Generator X Y) :
    compositionLeft g h ≫ toTarget g = compositionRight g h ≫ toSource h :=
  (composition_isPullback g h).w

/- Let `g` be a generator of the finite correspondences from `U` to `X` and `h` one from `X` to
`Y`. The first coordinate of the map from their composition scheme to `U × Y` is the projection to
`g` followed by the projection of `g` to `U`. -/
private theorem projection_fst {g : Generator U X} {h : Generator X Y}
    (D : CompositionProjection g h) :
    D.map ≫ pullback.fst U.scheme.hom Y.scheme.hom = compositionLeft g h ≫ toSource g := by
  have h₂ : leftInclusion (Y := Y) g ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ g.presentation.inclusion := pullback.condition.symm
  rw [D.fst_eq, compositionLeft, toSource, Category.assoc, reassoc_of% h₂]

/- Let `g` be a generator of the finite correspondences from `U` to `X` and `h` one from `X` to
`Y`. The second coordinate of the map from their composition scheme to `U × Y` is the projection to
`h` followed by the projection of `h` to `Y`. -/
private theorem projection_snd {g : Generator U X} {h : Generator X Y}
    (D : CompositionProjection g h) :
    D.map ≫ pullback.snd U.scheme.hom Y.scheme.hom = compositionRight g h ≫ toTarget h := by
  have h₃ : rightInclusion (U := U) h ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ h.presentation.inclusion := pullback.condition.symm
  rw [D.snd_eq, compositionRight, toTarget, Category.assoc, reassoc_of% h₃]

/- Let `g` be a generator of the finite correspondences from `U` to `X` whose support lies on the
graph of a morphism `f : U ⟶ X`, and let `h` be a generator from `X` to `Y`. The map from their
composition scheme to `U × Y`, followed by `f × id`, is the projection to `h` followed by the
inclusion of `h` in `X × Y`. -/
private theorem projection_productMap_left {g : Generator U X} {h : Generator X Y}
    (D : CompositionProjection g h) (f : U ⟶ X)
    (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f)) :
    D.map ≫ productMap f (𝟙 Y) = compositionRight g h ≫ h.presentation.inclusion := by
  have hid : (𝟙 Y : Y ⟶ Y).left = 𝟙 _ := rfl
  apply pullback.hom_ext
  · calc
      _ = (D.map ≫ pullback.fst _ _) ≫ f.left := by
        rw [Category.assoc, productMap_fst, Category.assoc]
      _ = compositionLeft g h ≫ toTarget g := by
        rw [projection_fst, Category.assoc, toTarget_of_support_subset f g hg]
      _ = compositionRight g h ≫ toSource h := composition_condition g h
      _ = _ := (Category.assoc _ _ _).symm
  · calc
      _ = D.map ≫ pullback.snd _ _ := by
        rw [Category.assoc, productMap_snd, hid, Category.comp_id]
      _ = compositionRight g h ≫ toTarget h := projection_snd D
      _ = _ := (Category.assoc _ _ _).symm

/- Let `g` be a generator of the finite correspondences from `U` to `X`, and let `h` be a generator
from `X` to `Y` whose support lies on the graph of a morphism `φ : X ⟶ Y`. The map from their
composition scheme to `U × Y` is the projection to `g`, followed by the inclusion of `g` in `U × X`
and by `id × φ`. -/
private theorem projection_productMap_right {g : Generator U X} {h : Generator X Y}
    (D : CompositionProjection g h) (φ : X ⟶ Y)
    (hh : (h.support : Set (productScheme X Y)) ⊆ Set.range (graphMap φ)) :
    D.map = compositionLeft g h ≫ g.presentation.inclusion ≫ productMap (𝟙 U) φ := by
  have hid : (𝟙 U : U ⟶ U).left = 𝟙 _ := rfl
  apply pullback.hom_ext
  · calc
      _ = compositionLeft g h ≫ toSource g := projection_fst D
      _ = _ := by simp only [toSource, Category.assoc, productMap_fst, hid, Category.comp_id]
  · calc
      _ = compositionRight g h ≫ toTarget h := projection_snd D
      _ = (compositionRight g h ≫ toSource h) ≫ φ.left := by
        rw [toTarget_of_support_subset φ h hh]
        exact (Category.assoc _ _ _).symm
      _ = (compositionLeft g h ≫ toTarget g) ≫ φ.left := by rw [composition_condition]
      _ = _ := by simp only [toTarget, Category.assoc, productMap_snd]

/- A generator of the finite correspondences from `U` to `Y` with a nonzero coefficient in the
composition of two generators is the image in `U × Y` of an irreducible component of their
composition scheme. -/
private theorem exists_image_of_cycle_ne_zero {g : Generator U X} {h : Generator X Y}
    (D : CompositionGeometry g h) (e : Generator U Y) (he : D.cycle e ≠ 0) :
    ∃ z, D.image z = e := by
  classical
  by_contra hc
  push Not at hc
  apply he
  unfold CompositionGeometry.cycle
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Finsupp.smul_apply, generatorCycle, Finsupp.single_apply, ite_eq_right (hc z), smul_zero]

/- The composition of two generators, as finite correspondences, is the cycle given by the
irreducible components of their composition scheme. -/
private theorem composeCycles_generatorCycle (D : CompositionSystem k) (g : Generator U X)
    (h : Generator X Y) :
    composeCycles D (generatorCycle g) (generatorCycle h) = (D.geometry U X Y g h).cycle := by
  simp [composeCycles, generatorCycle]

/-! ### Multiplicities of intersections with an isomorphism -/

private theorem length_ringModule {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hS : IsField S) : Module.length R (ringModule f) = 1 := by
  let := hS.toField
  let := Module.compHom S f
  let := f.toAlgebra
  have : IsScalarTower R S S := .of_algebraMap_smul fun _ _ => rfl
  change Module.length R S = 1
  rw [Module.length_eq_of_surjective (R := S) (S := R) (M := S) hf, Module.length_eq_one]

/- A bijective ring map from `R` to `S` is an isomorphism of modules over `R`, where `R` acts on
`S` through this map. -/
private def ringModuleIso {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) : ModuleCat.of R R ≅ ringModule f := by
  let := Module.compHom S f
  exact (LinearEquiv.ofBijective
    { toFun := f, map_add' := map_add f, map_smul' := fun a b => map_mul f a b } hf).toModuleIso

/- Let `i` be a closed immersion and let `j` be an isomorphism with the same target. At a point
where the stalk of the source of `i` is a field, the alternating sum of the lengths of the local Tor
modules is `1`. -/
private theorem euler_eq_one_of_isIso {A Z W : Scheme.{0}} (i : Z ⟶ A) (j : W ⟶ A)
    [IsClosedImmersion i]
    [IsIso j] (t : intersectionScheme i j) (D : LocalTorBounds i j t)
    (hf : IsField (Z.presheaf.stalk (pullback.fst i j t))) : D.euler = 1 := by
  let L := intersectionLeft i j t
  let M := intersectionRight i j t
  let e : ModuleCat.of (intersectionRing i j t) (intersectionRing i j t) ≅ M :=
    ringModuleIso _ (ConcreteCategory.bijective_of_isIso _)
  have : Projective (ModuleCat.of (intersectionRing i j t) (intersectionRing i j t)) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis _ _)
  have : Projective M := Projective.of_iso e inferInstance
  have : PreservesFiniteColimits
      ((MonoidalCategory.tensoringLeft (ModuleCat.{0} (intersectionRing i j t))).obj L) :=
    inferInstanceAs (PreservesFiniteColimits (MonoidalCategory.tensorLeft L))
  let e₀ : intersectionTor i j t 0 ≅ L :=
    ((MonoidalCategory.tensoringLeft _).obj L).leftDerivedZeroIsoSelf.app M ≪≫
      (MonoidalCategory.whiskerLeftIso L e).symm ≪≫ MonoidalCategory.rightUnitor L
  have h₀ : Module.length (intersectionRing i j t) (intersectionTor i j t 0) = 1 := by
    rw [e₀.toLinearEquiv.length_eq]
    exact length_ringModule _ (i.stalkMap_surjective _) hf
  have h₁ (n : ℕ) : Module.length (intersectionRing i j t) (intersectionTor i j t (n + 1)) = 0 := by
    have hz : IsZero (intersectionTor i j t (n + 1)) := isZero_Tor_succ_of_projective _ L M n
    have := ModuleCat.subsingleton_of_isZero hz
    exact Module.length_eq_zero
  have hb : D.bound ≠ 0 := by
    intro hb
    have := ModuleCat.subsingleton_of_isZero (D.vanishes 0 hb.le)
    have h' : Module.length (intersectionRing i j t) (intersectionTor i j t 0) = 0 :=
      Module.length_eq_zero
    rw [h₀] at h'
    exact one_ne_zero h'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [LocalTorBounds.euler, hb, Finset.sum_range_succ', h₀, Finset.sum_eq_zero]
  · simp
  · intro n _
    rw [h₁]
    simp

/-! ### Composition with the structure map to a point -/

/- An irreducible space has a unique irreducible component. -/
@[instance_reducible]
private def uniqueIrreducibleComponent (Z : Type*) [TopologicalSpace Z] [IrreducibleSpace Z] :
    Unique (irreducibleComponents Z) := by
  rw [irreducibleComponents_eq_singleton]
  infer_instance

private theorem irreducibleComponent_eq_univ {Z : Type*} [TopologicalSpace Z] [IrreducibleSpace Z]
    (z : irreducibleComponents Z) : z.1 = Set.univ := by
  simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using z.2

/- In an irreducible, quasi-sober and `T₀` space, the generic point of an irreducible component is
the generic point of the space. -/
private theorem genericPoint_irreducibleComponent {Z : Type*} [TopologicalSpace Z]
    [IrreducibleSpace Z]
    [QuasiSober Z] [T0Space Z] (z : irreducibleComponents Z) :
    z.2.1.genericPoint = genericPoint Z := by
  have h := z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ z.2)
  exact h.eq ((irreducibleComponent_eq_univ z).symm ▸ genericPoint_spec Z)

/- Let `U` and `X` be smooth schemes over a field, with `U` irreducible. As a finite
correspondence, the graph of a morphism `U ⟶ X` is a single generator, whose support is the range of
the graph. -/
private theorem exists_graphCycle_eq_generatorCycle (G : GraphSystem k)
    [IrreducibleSpace U.scheme.left]
    (f : U ⟶ X) : ∃ γ : Generator U X, graphCycle G f = generatorCycle γ ∧
      (γ.support : Set (productScheme U X)) = Set.range (graphMap f) := by
  classical
  let := U.noetherian
  let : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  let := uniqueIrreducibleComponent U.scheme.left
  refine ⟨(G.geometry U X f).image default, ?_, ?_⟩
  · change GraphGeometry.cycle _ = _
    unfold GraphGeometry.cycle
    rw [Fintype.sum_unique]
  · rw [support_graph, irreducibleComponent_eq_univ, Set.image_univ]

/- **Composition with the structure map to a point.** Let `Y` be integral, let `W` be isomorphic to
the base and let `g` be a generator of the finite correspondences from `U` to `Y`. The composition
of `g` with the graph of a morphism `Y ⟶ W` is the degree of `g` over `U` times a generator from `U`
to `W` with the same image in `U` as `g`. -/
private theorem composeCycles_graphCycle_point (D : CompositionSystem k) (G : GraphSystem k)
    {W : SmoothScheme k} [IsIso W.scheme.hom] [IsIntegral Y.scheme.left] (π : Y ⟶ W)
    (g : Generator U Y) :
    ∃ e : Generator U W, Set.range (toSource e) = Set.range (toSource g) ∧
      composeCycles D (generatorCycle g) (graphCycle G π) = (degree g : ℤ) • generatorCycle e := by
  classical
  obtain ⟨γ, hγ, hs⟩ := exists_graphCycle_eq_generatorCycle G π
  have hfst : IsIso (pullback.fst Y.scheme.hom W.scheme.hom) := inferInstance
  have hred : IsReduced (productScheme Y W) := isReduced_of_isOpenImmersion
    (pullback.fst Y.scheme.hom W.scheme.hom)
  have hgraph : IsIso (graphMap π) := by
    have : IsIso (graphMap π ≫ pullback.fst Y.scheme.hom W.scheme.hom) := by
      rw [graphMap_fst]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (pullback.fst Y.scheme.hom W.scheme.hom)
  have : Surjective γ.presentation.inclusion := ⟨by
    rw [← Set.range_eq_univ, range_inclusion, hs]
    exact (graphMap π).homeomorph.surjective.range_eq⟩
  have hinc : IsIso γ.presentation.inclusion := isIso_of_isClosedImmersion_of_surjective _
  have hright : IsIso (rightInclusion (U := U) γ) := by
    unfold rightInclusion
    infer_instance
  have hleft : IsClosedImmersion (leftInclusion (Y := W) g) := by
    unfold leftInclusion
    infer_instance
  have hT : IsIso (pullback.fst (pullback.snd U.scheme.hom Y.scheme.hom)
      (pullback.fst Y.scheme.hom W.scheme.hom)) := inferInstance
  let p₁ : compositionScheme g γ ⟶ pulledLeft (Y := W) g := pullback.fst _ _
  let p₂ : pulledLeft (Y := W) g ⟶ g.presentation.scheme := pullback.fst _ _
  have hp₁ : IsIso p₁ := by dsimp only [p₁]; infer_instance
  have hp₂ : IsIso p₂ := by dsimp only [p₂]; infer_instance
  have : IsIntegral (pulledLeft (Y := W) g) := IsIntegral.of_isIso (inv p₂)
  have : IsIntegral (compositionScheme g γ) := IsIntegral.of_isIso (inv p₁)
  let Dg := D.geometry U Y W g γ
  let := Dg.noetherian
  let : Finite (irreducibleComponents (compositionScheme g γ)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents (compositionScheme g γ))
  let := uniqueIrreducibleComponent (compositionScheme g γ)
  let z : irreducibleComponents (compositionScheme g γ) := default
  let ξ := z.2.1.genericPoint
  have hξ : ξ = genericPoint (compositionScheme g γ) := genericPoint_irreducibleComponent z
  have hfield : IsField ((pulledLeft (Y := W) g).presheaf.stalk (p₁ ξ)) := by
    apply isField_stalk_of_closure_mem_irreducibleComponents
    rw [hξ, genericPoint_eq_of_isOpenImmersion, genericPoint_closure,
      irreducibleComponents_eq_singleton]
    rfl
  have hχ : (Dg.tor z).euler = 1 := euler_eq_one_of_isIso _ _ _ _ hfield
  have hmap : Dg.projection.map ≫ pullback.fst U.scheme.hom W.scheme.hom =
      (p₁ ≫ p₂) ≫ toSource g := projection_fst Dg.projection
  have hd : Dg.projection.map.residueDegree ξ = degree g := by
    have h₁ := congrArg (fun f : compositionScheme g γ ⟶ U.scheme.left => f.residueDegree ξ) hmap
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (p₁ ≫ p₂),
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks
        (pullback.fst U.scheme.hom W.scheme.hom), one_mul, mul_one] at h₁
    rw [h₁, degree, hξ, genericPoint_eq_of_isOpenImmersion]
  refine ⟨Dg.image z, ?_, ?_⟩
  · refine range_toSource_eq ⟨pullback.fst U.scheme.hom W.scheme.hom (Dg.projection.map ξ), ?_, ?_⟩
    · rw [← fst_image_support, Dg.image_eq z]
      exact Set.mem_image_of_mem _ (subset_closure rfl)
    · exact ⟨(p₁ ≫ p₂) ξ, (congrArg (fun f : compositionScheme g γ ⟶ U.scheme.left => f ξ)
        hmap).symm⟩
  · rw [hγ, composeCycles_generatorCycle]
    change Dg.cycle = _
    unfold CompositionGeometry.cycle
    rw [Fintype.sum_unique]
    change ((Dg.tor z).euler * (Dg.projection.map.residueDegree ξ : ℤ)) • _ = _
    rw [hχ, hd, one_mul]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-! ## Composition of finite correspondences with isomorphisms and closed immersions

Suppose that finite correspondences over a field form a category whose composition is biadditive and
in which taking graphs is functorial. Let `Y` and `Y'` be integral, and let `g` be a generator of
the finite correspondences from `U` to `Y`. The composition of `g` with the graph of a closed
immersion `Y ⟶ Y'` is a single generator, with coefficient `1`, whose support is the image of that
of `g`. The composition of the graph of an isomorphism `U' ≅ U` with `g` is a single generator, with
coefficient `1`, whose support is the inverse image of that of `g`. Composition commutes with finite
sums and with integer multiples: in both cases, a combination of generators goes to the
corresponding combination, with the same coefficients.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels

variable {k : Type} [Field k]

/- The spectrum of the base field, as a smooth scheme over itself. -/
private def pointScheme (k : Type) [Field k] : SmoothScheme k :=
  letI X : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  haveI : IsIso X.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  haveI : IsNoetherian X.left := inferInstanceAs (IsNoetherian (Spec (.of k)))
  { scheme := X }

/- The structure morphism of the spectrum of the base field over itself is an isomorphism. -/
private instance isIso_pointScheme_hom : IsIso (pointScheme k).scheme.hom :=
  inferInstanceAs (IsIso (𝟙 (Spec (.of k))))

/- The structure map from a smooth scheme to the spectrum of the base field. -/
private def toPoint (X : SmoothScheme k) : X ⟶ pointScheme k :=
  Over.homMk X.scheme.hom (Category.comp_id _)

variable {U U' X Y Y' : SmoothScheme k}

/- A morphism of smooth schemes `X ⟶ Y` followed by the structure map from `Y` to the spectrum of
the base field is the structure map of `X`. -/
private theorem comp_toPoint (f : X ⟶ Y) : f ≫ toPoint Y = toPoint X := by
  apply Over.OverMorphism.ext
  exact Over.w f

/- Let `W` be a smooth scheme isomorphic to the base. Two generators of the finite correspondences
from `U` to `W` with the same image in `U` are equal. -/
private theorem generator_point_ext {W : SmoothScheme k} [IsIso W.scheme.hom] {e e' : Generator U W}
    (h : Set.range (toSource e) = Set.range (toSource e')) : e = e' := by
  have hfst : Function.Injective (pullback.fst U.scheme.hom W.scheme.hom) :=
    (pullback.fst U.scheme.hom W.scheme.hom).homeomorph.injective
  apply generator_ext
  apply hfst.image_injective
  rw [fst_image_support, fst_image_support, h]

section Laws

-- `CorrespondenceLaws D G`: finite correspondences form a category whose composition is biadditive
-- and in which taking graphs is functorial. This is supposed in the rest of the section.
variable (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]

include G in
/- The composition of finite correspondences commutes with finite sums of the first ones. -/
private theorem composeCycles_sum_left {ι : Type*} (s : Finset ι) (a : ι → Cycles U X)
    (b : Cycles X Y) :
    composeCycles D (∑ i ∈ s, a i) b = ∑ i ∈ s, composeCycles D (a i) b :=
  map_sum (AddMonoidHom.mk' (fun a => composeCycles D a b)
    (fun a a' => CorrespondenceLaws.add_left (D := D) (G := G) U X Y a a' b)) a s

include G in
/- The composition of finite correspondences commutes with the multiplication of the first one by
an integer. -/
private theorem composeCycles_zsmul_left (n : ℤ) (a : Cycles U X) (b : Cycles X Y) :
    composeCycles D (n • a) b = n • composeCycles D a b :=
  map_zsmul (AddMonoidHom.mk' (fun a => composeCycles D a b)
    (fun a a' => CorrespondenceLaws.add_left (D := D) (G := G) U X Y a a' b)) n a

include G in
/- The composition of finite correspondences commutes with the multiplication of the second one by
an integer. -/
private theorem composeCycles_zsmul_right (n : ℤ) (a : Cycles U X) (b : Cycles X Y) :
    composeCycles D a (n • b) = n • composeCycles D a b :=
  map_zsmul (AddMonoidHom.mk' (fun b => composeCycles D a b)
    (fun b b' => CorrespondenceLaws.add_right (D := D) (G := G) U X Y a b b')) n b

include G in
/- Composition is determined by its values on generators of the first correspondence. -/
private theorem composeCycles_eq_sum_left (a : Cycles U X) (b : Cycles X Y) :
    composeCycles D a b = a.sum fun g n => n • composeCycles D (generatorCycle g) b := by
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.sum, composeCycles_sum_left D G]
  refine Finset.sum_congr rfl fun g _ => ?_
  change composeCycles D (Finsupp.single g (a g)) b = a g • _
  rw [← composeCycles_zsmul_left D G, generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]

include G in
/- The composition of finite correspondences commutes with finite sums of the second ones. -/
private theorem composeCycles_sum_right {ι : Type*} (s : Finset ι) (a : Cycles U X)
    (b : ι → Cycles X Y) :
    composeCycles D a (∑ i ∈ s, b i) = ∑ i ∈ s, composeCycles D a (b i) :=
  map_sum (AddMonoidHom.mk' (fun b => composeCycles D a b)
    (fun b b' => CorrespondenceLaws.add_right (D := D) (G := G) U X Y a b b')) b s

include G in
/- Composition is determined by its values on generators of the second correspondence. -/
private theorem composeCycles_eq_sum_right (a : Cycles U X) (b : Cycles X Y) :
    composeCycles D a b = b.sum fun h m => m • composeCycles D a (generatorCycle h) := by
  conv_lhs => rw [← b.sum_single]
  rw [Finsupp.sum, composeCycles_sum_right D G]
  refine Finset.sum_congr rfl fun h _ => ?_
  change composeCycles D a (Finsupp.single h (b h)) = b h • _
  rw [← composeCycles_zsmul_right D G, generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]

end Laws

/- A cycle whose only possible nonzero coefficient is at `e₀` is a multiple of `e₀`. -/
private theorem eq_smul_generatorCycle (c : Cycles U Y) (e₀ : Generator U Y)
    (h : ∀ e, c e ≠ 0 → e = e₀) : c = c e₀ • generatorCycle e₀ := by
  classical
  ext e
  rw [Finsupp.smul_apply, generatorCycle, Finsupp.single_apply]
  split_ifs with he
  · rw [he, smul_eq_mul, mul_one]
  · rw [smul_zero]
    by_contra hc
    exact he (h e hc).symm

/-! ### Direct images along closed immersions -/

/- If `φ : Y ⟶ Y'` is a closed immersion of smooth schemes over a field, then so is
`id × φ : U × Y ⟶ U × Y'`. -/
private instance productMap_isClosedImmersion (φ : Y ⟶ Y') [IsClosedImmersion φ.left] :
    IsClosedImmersion (productMap (𝟙 U) φ) := by
  have h : IsClosedImmersion (𝟙 U : U ⟶ U).left := inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) h ‹_› (by simp) (by simp)

/- The first projection of `id × φ : U × Y ⟶ U × Y'` is the first projection of `U × Y`. -/
private theorem productMap_id_fst (φ : Y ⟶ Y') :
    productMap (𝟙 U) φ ≫ pullback.fst U.scheme.hom Y'.scheme.hom =
      pullback.fst U.scheme.hom Y.scheme.hom := by
  rw [productMap_fst]
  exact Category.comp_id _

/- The second projection of `f × id : U × Y ⟶ U' × Y` is the second projection of `U × Y`. -/
private theorem productMap_id_snd (f : U ⟶ U') :
    productMap f (𝟙 Y) ≫ pullback.snd U'.scheme.hom Y.scheme.hom =
      pullback.snd U.scheme.hom Y.scheme.hom := by
  rw [productMap_snd]
  exact Category.comp_id _

/- The direct image of a generator of the finite correspondences from `U` to `Y` along a closed
immersion `Y ⟶ Y'`: its support is the image of that of the generator. -/
private def pushGenerator (φ : Y ⟶ Y') [IsClosedImmersion φ.left] (g : Generator U Y) : Generator U
    Y' :=
  have h : (g.presentation.inclusion ≫ productMap (𝟙 U) φ) ≫ pullback.fst _ _ = toSource g := by
    rw [Category.assoc, productMap_id_fst]
  haveI : IsFinite ((g.presentation.inclusion ≫ productMap (𝟙 U) φ) ≫
      pullback.fst U.scheme.hom Y'.scheme.hom) := by rw [h]; infer_instance
  ofClosedImmersion (g.presentation.inclusion ≫ productMap (𝟙 U) φ)
    (by rw [h]; exact g.presentation.component)

/- The support of the direct image of a generator of the finite correspondences from `U` to `Y`
along a closed immersion `φ : Y ⟶ Y'` is the image of the support of the generator under `id × φ`.
-/
private theorem support_pushGenerator (φ : Y ⟶ Y') [IsClosedImmersion φ.left] (g : Generator U Y) :
    ((pushGenerator φ g).support : Set (productScheme U Y')) =
      productMap (𝟙 U) φ '' (g.support : Set (productScheme U Y)) := by
  rw [← range_inclusion g, ← Set.range_comp]
  rfl

private theorem degree_pushGenerator (φ : Y ⟶ Y') [IsClosedImmersion φ.left] (g : Generator U Y) :
    degree (pushGenerator φ g) = degree g := by
  have h : (g.presentation.inclusion ≫ productMap (𝟙 U) φ) ≫ pullback.fst _ _ = toSource g := by
    rw [Category.assoc, productMap_id_fst]
  rw [degree_eq (pushGenerator φ g) (g.presentation.inclusion ≫ productMap (𝟙 U) φ) rfl, h]
  rfl

private theorem range_toSource_pushGenerator (φ : Y ⟶ Y') [IsClosedImmersion φ.left]
    (g : Generator U Y) :
    Set.range (toSource (pushGenerator φ g)) = Set.range (toSource g) := by
  rw [← fst_image_support, support_pushGenerator, ← Set.image_comp, ← fst_image_support]
  exact congrArg (fun f : productScheme U Y ⟶ U.scheme.left => f '' _) (productMap_id_fst φ)

variable (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]

/- Suppose that finite correspondences form a category whose composition is biadditive and in which
taking graphs is functorial. Let `Y` and `Y'` be integral and let `g` be a generator of the finite
correspondences from `U` to `Y`. The composition of `g` with the graph of a closed immersion
`Y ⟶ Y'` is the direct image of `g`, with multiplicity `1`. -/
private theorem composeCycles_graphCycle_of_isClosedImmersion [IsIntegral Y.scheme.left]
    [IsIntegral Y'.scheme.left] (φ : Y ⟶ Y') [IsClosedImmersion φ.left] (g : Generator U Y) :
    composeCycles D (generatorCycle g) (graphCycle G φ) = generatorCycle (pushGenerator φ g) := by
  obtain ⟨γ, hγ, hs⟩ := exists_graphCycle_eq_generatorCycle G φ
  set c := composeCycles D (generatorCycle g) (graphCycle G φ) with hc
  have h₁ : c = c (pushGenerator φ g) • generatorCycle (pushGenerator φ g) := by
    refine eq_smul_generatorCycle _ _ fun e he => ?_
    rw [hc, hγ, composeCycles_generatorCycle] at he
    obtain ⟨z, rfl⟩ := exists_image_of_cycle_ne_zero _ _ he
    refine generator_eq_of_support_subset ?_
    rw [(D.geometry U Y Y' g γ).image_eq z]
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) (pushGenerator φ g).support.isClosed
    rw [projection_productMap_right _ φ hs.subset, support_pushGenerator, ← range_inclusion]
    exact ⟨_, Set.mem_range_self _, rfl⟩
  obtain ⟨e₁, hr₁, he₁⟩ := composeCycles_graphCycle_point D G (toPoint Y) g
  obtain ⟨e₂, hr₂, he₂⟩ := composeCycles_graphCycle_point D G (toPoint Y') (pushGenerator φ g)
  have he : e₂ = e₁ := generator_point_ext (hr₂.trans ((range_toSource_pushGenerator φ g).trans
    hr₁.symm))
  have h₂ : composeCycles D c (graphCycle G (toPoint Y')) =
      composeCycles D (generatorCycle g) (graphCycle G (toPoint Y)) := by
    rw [hc, CorrespondenceLaws.assoc (D := D) (G := G), ← CorrespondenceLaws.graph_comp (D := D),
      comp_toPoint]
  rw [h₁, composeCycles_zsmul_left D G, he₁, he₂, degree_pushGenerator, he, smul_smul] at h₂
  have h₃ := congrArg (fun a : Cycles U (pointScheme k) => a e₁) h₂
  simp only [generatorCycle, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h₃
  have h₄ : c (pushGenerator φ g) = 1 :=
    mul_right_cancel₀ (b := (degree g : ℤ)) (by exact_mod_cast (degree_pos g).ne')
      (by rw [h₃, one_mul])
  rw [h₁, h₄, one_smul]

-- Suppose `CorrespondenceLaws D G`. Composition with the graph of a closed immersion `φ` between
-- integral schemes is the direct image of cycles: it sends a generator to the one whose support is
-- the image of its support under `id × φ`.
public theorem exists_push (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]
    (U : SmoothScheme k) {Y Y' : SmoothScheme k} [IsIntegral Y.scheme.left]
    [IsIntegral Y'.scheme.left] (φ : Y ⟶ Y') [IsClosedImmersion φ.left] :
    ∃ (m : productScheme U Y ⟶ productScheme U Y') (F : Generator U Y → Generator U Y'),
      m ≫ pullback.fst _ _ = pullback.fst _ _ ∧ m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ.left ∧
        (∀ g, ((F g).support : Set (productScheme U Y')) = m '' g.support) ∧
          ∀ a : Cycles U Y, composeCycles D a (graphCycle G φ) = a.mapDomain F := by
  refine ⟨productMap (𝟙 U) φ, pushGenerator φ, productMap_id_fst φ, productMap_snd _ φ,
    support_pushGenerator φ, fun a => (composeCycles_eq_sum_left D G a _).trans ?_⟩
  refine Finsupp.sum_congr fun g _ => ?_
  rw [composeCycles_graphCycle_of_isClosedImmersion, generatorCycle, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-! ### Inverse images along isomorphisms -/

/- If `σ : U' ⟶ U` is an isomorphism of schemes, then so is `σ × id : U' × Y ⟶ U × Y`. -/
private instance productMap_isIso (σ : U' ⟶ U) [IsIso σ.left] : IsIso (productMap σ (𝟙 Y)) := by
  have : IsIso (𝟙 Y : Y ⟶ Y).left := inferInstanceAs (IsIso (𝟙 _))
  unfold productMap
  infer_instance

/- The morphism of schemes underlying an isomorphism of smooth schemes over a field is an
isomorphism. -/
private theorem isIso_left (σ : U' ⟶ U) [IsIso σ] : IsIso σ.left :=
  inferInstanceAs (IsIso (schemeFunctor.map σ))

/- The inverse image of a generator of the finite correspondences from `U` to `Y` along an
isomorphism `U' ≅ U`: its support is the inverse image of that of the generator. -/
private def pullGenerator (σ : U' ≅ U) (g : Generator U Y) : Generator U' Y :=
  haveI : IsIso σ.inv.left := isIso_left σ.inv
  have h : (g.presentation.inclusion ≫ productMap σ.inv (𝟙 Y)) ≫ pullback.fst _ _ =
      toSource g ≫ σ.inv.left := by rw [Category.assoc, productMap_fst, Category.assoc]
  haveI : IsFinite ((g.presentation.inclusion ≫ productMap σ.inv (𝟙 Y)) ≫
      pullback.fst U'.scheme.hom Y.scheme.hom) := by rw [h]; infer_instance
  ofClosedImmersion (g.presentation.inclusion ≫ productMap σ.inv (𝟙 Y)) (by
    obtain ⟨u, hu⟩ := g.presentation.component
    refine ⟨σ.inv.left u, ?_⟩
    rw [h, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hu]
    have hc := σ.inv.left.homeomorph.image_connectedComponentIn (Set.mem_univ u)
    rw [connectedComponentIn_univ, Set.image_univ, σ.inv.left.homeomorph.surjective.range_eq,
      connectedComponentIn_univ] at hc
    exact hc)

/- The support of the inverse image of a generator of the finite correspondences from `U` to `Y`
along an isomorphism `σ : U' ≅ U` is the image of the support of the generator under `σ⁻¹ × id`. -/
private theorem support_pullGenerator (σ : U' ≅ U) (g : Generator U Y) :
    ((pullGenerator σ g).support : Set (productScheme U' Y)) =
      productMap σ.inv (𝟙 Y) '' (g.support : Set (productScheme U Y)) := by
  rw [← range_inclusion g, ← Set.range_comp]
  rfl

private theorem degree_pullGenerator (σ : U' ≅ U) (g : Generator U Y) :
    degree (pullGenerator σ g) = degree g := by
  have : IsIso σ.inv.left := isIso_left σ.inv
  have h : (g.presentation.inclusion ≫ productMap σ.inv (𝟙 Y)) ≫ pullback.fst _ _ =
      toSource g ≫ σ.inv.left := by rw [Category.assoc, productMap_fst, Category.assoc]
  rw [degree_eq (pullGenerator σ g) (g.presentation.inclusion ≫ productMap σ.inv (𝟙 Y)) rfl, h,
    Scheme.Hom.residueDegree_comp,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks σ.inv.left, one_mul]
  rfl

private theorem range_toSource_pullGenerator (σ : U' ≅ U) (g : Generator U Y) :
    Set.range (toSource (pullGenerator σ g)) = σ.inv.left '' Set.range (toSource g) := by
  rw [← fst_image_support, support_pullGenerator, ← Set.image_comp, ← fst_image_support,
    ← Set.image_comp]
  exact congrArg (fun f : productScheme U Y ⟶ U'.scheme.left => f '' _)
    (productMap_fst σ.inv (𝟙 Y))

private theorem pullGenerator_injective (σ : U' ≅ U) :
    Function.Injective (pullGenerator (Y := Y) σ) := by
  intro g g' h
  have : IsIso σ.inv.left := isIso_left σ.inv
  have h' := congrArg (fun e : Generator U' Y => (e.support : Set (productScheme U' Y))) h
  simp only [support_pullGenerator] at h'
  exact generator_ext ((productMap σ.inv (𝟙 Y)).homeomorph.injective.image_injective h')

/- The composition of the graph of an isomorphism with a generator is a multiple of the inverse
image of the generator. -/
private theorem composeCycles_graphCycle_iso_eq_smul (σ : U' ≅ U) (g : Generator U Y) :
    ∃ n : ℤ, composeCycles D (graphCycle G σ.hom) (generatorCycle g) =
      n • generatorCycle (pullGenerator σ g) := by
  classical
  refine ⟨_, eq_smul_generatorCycle _ _ fun e he => ?_⟩
  rw [composeCycles_eq_sum_left D G, Finsupp.sum, Finsupp.finsetSum_apply] at he
  obtain ⟨γ, hγ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finsupp.smul_apply, composeCycles_generatorCycle] at hne
  obtain ⟨z, rfl⟩ := exists_image_of_cycle_ne_zero _ _ (right_ne_zero_of_smul hne)
  have hs : (γ.support : Set (productScheme U' U)) ⊆ Set.range (graphMap σ.hom) := by
    rw [Finsupp.mem_support_iff, graphCycle_apply] at hγ
    by_contra hc
    exact hγ (ite_eq_right hc)
  refine generator_eq_of_support_subset ?_
  rw [(D.geometry U' U Y γ g).image_eq z]
  refine closure_minimal (Set.singleton_subset_iff.2 ?_) (pullGenerator σ g).support.isClosed
  rw [support_pullGenerator, ← range_inclusion]
  set P := (D.geometry U' U Y γ g).projection
  have hσ : productMap σ.hom (𝟙 Y) ≫ productMap σ.inv (𝟙 Y) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, productMap_fst, productMap_fst_assoc, Category.id_comp]
      have : σ.hom.left ≫ σ.inv.left = 𝟙 _ := congrArg Over.Hom.left σ.hom_inv_id
      rw [this, Category.comp_id]
    · rw [Category.assoc, productMap_id_snd, productMap_id_snd, Category.id_comp]
  have hP : P.map = (compositionRight γ g ≫ g.presentation.inclusion) ≫
      productMap σ.inv (𝟙 Y) := by
    rw [← projection_productMap_left P σ.hom hs, Category.assoc, hσ, Category.comp_id]
  exact ⟨g.presentation.inclusion (compositionRight γ g z.2.1.genericPoint),
    Set.mem_range_self _, congrArg (fun f : compositionScheme γ g ⟶ productScheme U' Y =>
      f z.2.1.genericPoint) hP.symm⟩

/- Let `W` be isomorphic to the base. The composition of the graph of an isomorphism `U' ≅ U` with a
generator of the finite correspondences from `U` to `W` is the inverse image of the generator. -/
private theorem composeCycles_graphCycle_iso_point {W : SmoothScheme k} [IsIso W.scheme.hom]
    (σ : U' ≅ U) (g : Generator U W) (π : ∀ X : SmoothScheme k, X ⟶ W)
    (hπ : σ.hom ≫ π U = π U') :
    composeCycles D (graphCycle G σ.hom) (generatorCycle g) =
      generatorCycle (pullGenerator σ g) := by
  classical
  have hall (V : SmoothScheme k) (e : Generator V W) :
      (e.support : Set (productScheme V W)) ⊆ Set.range (graphMap (π V)) := by
    have : IsIso (graphMap (π V)) := by
      have : IsIso (graphMap (π V) ≫ pullback.fst V.scheme.hom W.scheme.hom) := by
        rw [graphMap_fst]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (pullback.fst V.scheme.hom W.scheme.hom)
    have hr : Set.range (graphMap (π V)) = Set.univ :=
      (graphMap (π V)).homeomorph.surjective.range_eq
    rw [hr]
    exact Set.subset_univ _
  choose n hn using composeCycles_graphCycle_iso_eq_smul (Y := W) D G σ
  have h₁ : composeCycles D (graphCycle G σ.hom) (graphCycle G (π U)) = graphCycle G (π U') := by
    rw [← CorrespondenceLaws.graph_comp (D := D), hπ]
  rw [composeCycles_eq_sum_right D G] at h₁
  have h₂ := congrArg (fun a : Cycles U' W => a (pullGenerator σ g)) h₁
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, hn] at h₂
  rw [graphCycle_apply, ite_eq_left (hall _ _), Finset.sum_eq_single g] at h₂
  · rw [graphCycle_apply, ite_eq_left (hall _ _)] at h₂
    simp only [generatorCycle, one_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h₂
    rw [hn, h₂, one_smul]
  · intro e _ he
    rw [Finsupp.smul_apply, Finsupp.smul_apply, generatorCycle, Finsupp.single_apply,
      ite_eq_right (fun h => he (pullGenerator_injective σ h)), smul_zero, smul_zero]
  · intro hg
    rw [Finsupp.notMem_support_iff, graphCycle_apply, ite_eq_left (hall _ _)] at hg
    exact absurd hg one_ne_zero

/- Suppose that finite correspondences form a category whose composition is biadditive and in which
taking graphs is functorial. Let `Y` be integral and let `g` be a generator of the finite
correspondences from `U` to `Y`. The composition of the graph of an isomorphism `U' ≅ U` with `g` is
the inverse image of `g`, with multiplicity `1`. -/
private theorem composeCycles_graphCycle_of_iso [IsIntegral Y.scheme.left] (σ : U' ≅ U)
    (g : Generator U Y) :
    composeCycles D (graphCycle G σ.hom) (generatorCycle g) =
      generatorCycle (pullGenerator σ g) := by
  obtain ⟨n, hn⟩ := composeCycles_graphCycle_iso_eq_smul D G σ g
  obtain ⟨e₁, hr₁, he₁⟩ := composeCycles_graphCycle_point D G (toPoint Y) g
  obtain ⟨e₂, hr₂, he₂⟩ := composeCycles_graphCycle_point D G (toPoint Y) (pullGenerator σ g)
  have he : e₂ = pullGenerator σ e₁ := generator_point_ext (by
    rw [hr₂, range_toSource_pullGenerator, range_toSource_pullGenerator, hr₁])
  have h₂ : composeCycles D (n • generatorCycle (pullGenerator σ g)) (graphCycle G (toPoint Y)) =
      (degree g : ℤ) • generatorCycle (pullGenerator σ e₁) := by
    rw [← hn, CorrespondenceLaws.assoc (D := D) (G := G), he₁, composeCycles_zsmul_right D G,
      composeCycles_graphCycle_iso_point D G σ e₁ toPoint (comp_toPoint _)]
  rw [composeCycles_zsmul_left D G, he₂, degree_pullGenerator, he, smul_smul] at h₂
  have h₃ := congrArg (fun a : Cycles U' (pointScheme k) => a (pullGenerator σ e₁)) h₂
  simp only [generatorCycle, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h₃
  have h₄ : n = 1 :=
    mul_right_cancel₀ (b := (degree g : ℤ)) (by exact_mod_cast (degree_pos g).ne')
      (by rw [h₃, one_mul])
  rw [hn, h₄, one_smul]

-- Suppose `CorrespondenceLaws D G`. Composition of the graph of an isomorphism `σ` with cycles to
-- an integral scheme is their inverse image: it sends a generator to the one whose support is the
-- image of its support under `σ⁻¹ × id`.
public theorem exists_pull (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G]
    (Y : SmoothScheme k) {U U' : SmoothScheme k} [IsIntegral Y.scheme.left] (σ : U' ≅ U) :
    ∃ (m : productScheme U Y ⟶ productScheme U' Y) (F : Generator U Y → Generator U' Y),
      m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ σ.inv.left ∧
        m ≫ pullback.snd _ _ = pullback.snd _ _ ∧
          (∀ g, ((F g).support : Set (productScheme U' Y)) = m '' g.support) ∧
            ∀ a : Cycles U Y, composeCycles D (graphCycle G σ.hom) a = a.mapDomain F := by
  refine ⟨productMap σ.inv (𝟙 Y), pullGenerator σ, productMap_fst _ _, productMap_id_snd σ.inv,
    support_pullGenerator σ, fun a => (composeCycles_eq_sum_right D G _ a).trans ?_⟩
  refine Finsupp.sum_congr fun g _ => ?_
  rw [composeCycles_graphCycle_of_iso, generatorCycle, Finsupp.smul_single, smul_eq_mul, mul_one]

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-! ## Two-fold covers

Suppose that finite correspondences over a field form a category whose composition is biadditive and
in which taking graphs is functorial. Let `m : W ⟶ B` be a finite surjective morphism of integral
smooth schemes, and let `s` be an endomorphism of `W` with `s ≫ s = 𝟙 W` and `s ≫ m = m`. Suppose
that the following conditions hold.

* The residue degree of `m` at the generic point of `W` is at most `2`.
* The map `s` moves a point of the underlying space of `W`.
* Two points of `W` with values in the same field and with the same image in `B` are equal or
  exchanged by `s`.

Then the graph of `m` followed by its transposed graph, a finite correspondence from `B` to `W`, is
the sum of the identity of `W` and of the graph of `s`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels

variable {k : Type} [Field k]

variable {W B : SmoothScheme k} (m : W ⟶ B)

/- The transposed graph `W ⟶ B × W` of a morphism `W ⟶ B`. -/
private def transposeMap : W.scheme.left ⟶ productScheme B W :=
  pullback.lift m.left (𝟙 W.scheme.left) (by simp)

@[simp]
private theorem transposeMap_fst : transposeMap m ≫ pullback.fst B.scheme.hom W.scheme.hom = m.left
    :=
  pullback.lift_fst _ _ _

@[simp]
private theorem transposeMap_snd : transposeMap m ≫ pullback.snd B.scheme.hom W.scheme.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/- The transposed graph `W ⟶ B × W` of a morphism `W ⟶ B` of smooth schemes over a field is a
closed immersion. -/
private instance transposeMap_isClosedImmersion : IsClosedImmersion (transposeMap m) := by
  have : IsClosedImmersion (transposeMap m ≫ pullback.snd B.scheme.hom W.scheme.hom) := by
    rw [transposeMap_snd]
    infer_instance
  exact .of_comp _ (pullback.snd B.scheme.hom W.scheme.hom)

/- The transposed graph of a finite surjective morphism from an integral scheme `W` to an
irreducible scheme `B`, as a generator of the finite correspondences from `B` to `W`. -/
private def transposeGenerator [IsIntegral W.scheme.left] [IrreducibleSpace B.scheme.left]
    [IsFinite m.left] (h : Set.range m.left = Set.univ) : Generator B W :=
  haveI : IsFinite (transposeMap m ≫ pullback.fst B.scheme.hom W.scheme.hom) := by
    rw [transposeMap_fst]; infer_instance
  ofClosedImmersion (transposeMap m)
    ⟨Classical.arbitrary _, by
      rw [transposeMap_fst, h, PreconnectedSpace.connectedComponent_eq_univ]⟩

private theorem support_transposeGenerator [IsIntegral W.scheme.left]
    [IrreducibleSpace B.scheme.left]
    [IsFinite m.left] (h : Set.range m.left = Set.univ) :
    ((transposeGenerator m h).support : Set (productScheme B W)) = Set.range (transposeMap m) := rfl

private theorem degree_transposeGenerator [IsIntegral W.scheme.left]
    [IrreducibleSpace B.scheme.left]
    [IsFinite m.left] (h : Set.range m.left = Set.univ) :
    degree (transposeGenerator m h) = m.left.residueDegree (genericPoint W.scheme.left) := by
  rw [degree_eq _ (transposeMap m) (support_transposeGenerator m h).symm, transposeMap_fst]

private theorem toSource_of_support_subset (g : Generator B W)
    (h : (g.support : Set (productScheme B W)) ⊆ Set.range (transposeMap m)) :
    toSource g = toTarget g ≫ m.left := by
  obtain ⟨w, hw, -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced
    (transposeMap m) g.presentation.inclusion (by rwa [range_inclusion])
  rw [toTarget, toSource, ← hw]
  simp

/- Let `m : W ⟶ B` be a finite surjective morphism from an integral scheme to an irreducible one,
such that two points of `W` with values in the same field and with the same image in `B` are equal
or exchanged by `s`. A generator which occurs in the composition of a generator on the graph of `m`
and of the transposed graph of `m` lies on the diagonal or on the graph of `s`. -/
private theorem support_of_composition [IsIntegral W.scheme.left] [IrreducibleSpace B.scheme.left]
    [IsFinite m.left] (hm : Set.range m.left = Set.univ) {s : W ⟶ W}
    (hs : ∀ (κ : Type) [Field κ] (a c : Spec (.of κ) ⟶ W.scheme.left),
      a ≫ m.left = c ≫ m.left → c = a ∨ c = a ≫ s.left)
    (D : CompositionSystem k) (γ : Generator W B)
    (hγ : (γ.support : Set (productScheme W B)) ⊆ Set.range (graphMap m)) (e : Generator W W)
    (he : (D.geometry _ _ _ γ (transposeGenerator m hm)).cycle e ≠ 0) :
    (e.support : Set (productScheme W W)) ⊆ Set.range (graphMap (𝟙 W)) ∨
      (e.support : Set (productScheme W W)) ⊆ Set.range (graphMap s) := by
  obtain ⟨z, rfl⟩ := exists_image_of_cycle_ne_zero _ _ he
  let t := transposeGenerator m hm
  let Q := (D.geometry _ _ _ γ t).projection
  let S := compositionScheme γ t
  let ζ : S := z.2.1.genericPoint
  let q : Spec (S.residueField ζ) ⟶ S := S.fromSpecResidueField ζ
  let a : Spec (.of (S.residueField ζ)) ⟶ W.scheme.left := q ≫ compositionLeft γ t ≫ toSource γ
  let c : Spec (.of (S.residueField ζ)) ⟶ W.scheme.left := q ≫ compositionRight γ t ≫ toTarget t
  have hac : a ≫ m.left = c ≫ m.left := by
    have e₁ := toTarget_of_support_subset _ γ hγ
    have e₂ := toSource_of_support_subset m t (support_transposeGenerator _ _).subset
    calc
      _ = q ≫ compositionLeft γ t ≫ toSource γ ≫ m.left := by simp only [a, Category.assoc]
      _ = q ≫ compositionLeft γ t ≫ toTarget γ := by rw [e₁]
      _ = q ≫ compositionRight γ t ≫ toSource t := by rw [composition_condition]
      _ = q ≫ compositionRight γ t ≫ toTarget t ≫ m.left := by rw [e₂]
      _ = _ := by simp only [c, Category.assoc]
  have hζ (f : W ⟶ W) (hf : c = a ≫ f.left) : closure {Q.map ζ} ⊆ Set.range (graphMap f) := by
    refine closure_minimal (Set.singleton_subset_iff.2 ?_)
      (graphMap f).isClosedEmbedding.isClosed_range
    have h₁ : q ≫ Q.map = a ≫ graphMap f := by
      apply pullback.hom_ext
      · rw [Category.assoc, projection_fst, Category.assoc, graphMap_fst, Category.comp_id]
      · rw [Category.assoc, projection_snd, Category.assoc, graphMap_snd, ← hf]
    let x : Spec (S.residueField ζ) := IsLocalRing.closedPoint _
    have hx : q x = ζ := Scheme.fromSpecResidueField_apply ζ x
    refine ⟨a x, ?_⟩
    have h₂ := congrArg (fun f : Spec (S.residueField ζ) ⟶ productScheme _ _ => f x) h₁
    exact h₂.symm.trans (congrArg Q.map hx)
  rw [(D.geometry _ _ _ γ (transposeGenerator m hm)).image_eq z]
  rcases hs _ a c hac with h | h
  · exact Or.inl (hζ (𝟙 _) (h.trans (Category.comp_id a).symm))
  · exact Or.inr (hζ _ h)

/- Suppose `CorrespondenceLaws D G`. Let `m : W ⟶ B` be a finite surjective morphism of integral
schemes, of residue degree at most `2` at the generic point of `W`, and let `s` be an involution of
`W` over `B` which moves a point of the underlying space of `W`. Suppose that two points of `W` with
values in the same field and with the same image in `B` are equal or exchanged by `s`. The graph of
`m` followed by its transposed graph is the sum of the identity and of the graph of `s`. -/
private theorem composeCycles_transposeGenerator (D : CompositionSystem k) (G : GraphSystem k)
    [CorrespondenceLaws D G] [IsIntegral W.scheme.left] [IsIntegral B.scheme.left] [IsFinite m.left]
    (hm : Set.range m.left = Set.univ) (hd : m.left.residueDegree (genericPoint W.scheme.left) ≤ 2)
    {s : W ⟶ W} (hss : s ≫ s = 𝟙 W) (hsm : s ≫ m = m) (hne : ∃ x, s.left x ≠ x)
    (hs : ∀ (κ : Type) [Field κ] (a c : Spec (.of κ) ⟶ W.scheme.left),
      a ≫ m.left = c ≫ m.left → c = a ∨ c = a ≫ s.left) :
    composeCycles D (graphCycle G m) (generatorCycle (transposeGenerator m hm)) =
      graphCycle G (𝟙 W) + graphCycle G s := by
  classical
  set t := transposeGenerator m hm with ht
  obtain ⟨γ, hγ, hγs⟩ := exists_graphCycle_eq_generatorCycle G m
  obtain ⟨g₁, hg₁, hgs₁⟩ := exists_graphCycle_eq_generatorCycle G (𝟙 W)
  obtain ⟨g₂, hg₂, hgs₂⟩ := exists_graphCycle_eq_generatorCycle G s
  have hg : g₁ ≠ g₂ := by
    intro h
    obtain ⟨x, hx⟩ := hne
    have h₁ : graphMap s x ∈ Set.range (graphMap (𝟙 W)) := by
      rw [← hgs₁, h, hgs₂]
      exact Set.mem_range_self x
    obtain ⟨u, hu⟩ := h₁
    have h₂ : u = x := by rw [← fst_graphMap_apply (𝟙 W) u, hu, fst_graphMap_apply]
    have h₃ : (𝟙 W : W ⟶ W).left u = s.left x := by
      have a₁ (f : W ⟶ W) (x : W.scheme.left) :
          pullback.snd W.scheme.hom W.scheme.hom (graphMap f x) = f.left x :=
        congrArg (fun g : W.scheme.left ⟶ _ => g x) (graphMap_snd f)
      rw [← a₁, hu, a₁]
    exact hx (h₃.symm.trans h₂)
  set c := composeCycles D (graphCycle G m) (generatorCycle t) with hc
  have hsupp (e) (he : c e ≠ 0) : e = g₁ ∨ e = g₂ := by
    rw [hc, hγ, composeCycles_generatorCycle] at he
    rcases support_of_composition m hm hs D γ hγs.subset e he with h | h
    · exact Or.inl (generator_eq_of_support_subset (h.trans hgs₁.symm.subset))
    · exact Or.inr (generator_eq_of_support_subset (h.trans hgs₂.symm.subset))
  have hsum : c = c g₁ • generatorCycle g₁ + c g₂ • generatorCycle g₂ := by
    ext e
    simp only [Finsupp.add_apply, Finsupp.smul_apply, generatorCycle, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h₁ : g₁ = e
    · subst h₁
      simp [hg.symm]
    · by_cases h₂ : g₂ = e
      · subst h₂
        simp [hg]
      · rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
        by_contra he
        rcases hsupp e he with h | h
        · exact h₁ h.symm
        · exact h₂ h.symm
  -- the exchange of the two sheets exchanges the two terms
  have hsc : composeCycles D (graphCycle G s) c = c := by
    rw [hc, ← CorrespondenceLaws.assoc (D := D) (G := G), ← CorrespondenceLaws.graph_comp (D := D),
      hsm]
  have hsw : composeCycles D (graphCycle G s) c =
      c g₁ • generatorCycle g₂ + c g₂ • generatorCycle g₁ := by
    conv_lhs => rw [hsum]
    rw [CorrespondenceLaws.add_right (D := D) (G := G), composeCycles_zsmul_right D G,
      composeCycles_zsmul_right D G, ← hg₁, ← hg₂, ← CorrespondenceLaws.graph_comp (D := D),
      ← CorrespondenceLaws.graph_comp (D := D), Category.comp_id, hss]
  have hcoef : c g₂ = c g₁ := by
    have h := congrArg (fun a : Cycles _ _ => a g₁) (hsw.symm.trans hsc)
    simpa [generatorCycle, Finsupp.single_apply, hg.symm] using h
  -- the degree over a point determines the multiplicity
  obtain ⟨e, -, he⟩ := composeCycles_graphCycle_point D G (toPoint _) t
  obtain ⟨e₀, he₀, -⟩ := exists_graphCycle_eq_generatorCycle G (toPoint B)
  obtain ⟨e₁, he₁, -⟩ := exists_graphCycle_eq_generatorCycle G (toPoint W)
  have hee : e = e₀ := generator_point_ext (by
    have h (g : Generator B (pointScheme k)) : Set.range (toSource g) = Set.univ := by
      rw [range_toSource_eq_connectedComponent g (genericPoint _),
        PreconnectedSpace.connectedComponent_eq_univ]
    rw [h, h])
  have hdeg : composeCycles D c (graphCycle G (toPoint W)) =
      (degree t : ℤ) • generatorCycle e₁ := by
    rw [hc, CorrespondenceLaws.assoc (D := D) (G := G), he, composeCycles_zsmul_right D G, hee,
      ← he₀, ← CorrespondenceLaws.graph_comp (D := D), comp_toPoint, he₁]
  rw [hsum, CorrespondenceLaws.add_left (D := D) (G := G), composeCycles_zsmul_left D G,
    composeCycles_zsmul_left D G, ← hg₁, ← hg₂, ← CorrespondenceLaws.graph_comp (D := D),
    ← CorrespondenceLaws.graph_comp (D := D), comp_toPoint, comp_toPoint, he₁] at hdeg
  have h₂ := congrArg (fun a : Cycles _ _ => a e₁) hdeg
  simp only [generatorCycle, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, hcoef] at h₂
  have hle : degree t ≤ 2 := by rwa [ht, degree_transposeGenerator]
  have hpos := degree_pos t
  have h1 : c g₁ = 1 := by omega
  rw [hsum, hcoef, h1, one_smul, one_smul, hg₁, hg₂]

-- Suppose `CorrespondenceLaws D G`. Let `m : W ⟶ B` be a finite surjective morphism of integral
-- schemes, of residue degree at most `2` at the generic point of `W`, and let `s` be an involution
-- of `W` over `B` which moves a point of the underlying space of `W`. Suppose that two points of
-- `W` with values in the same field and with the same image in `B` are equal or exchanged by `s`.
-- Then `m` followed by some finite correspondence `t` from `B` to `W` is the sum of the identity
-- and of `s`.
public theorem exists_transfer (D : CompositionSystem k) (G : GraphSystem k)
    [CorrespondenceLaws D G] {W B : SmoothScheme k} [IsIntegral W.scheme.left]
    [IsIntegral B.scheme.left] (m : W ⟶ B) [IsFinite m.left] (hm : Function.Surjective m.left)
    (hd : m.left.residueDegree (genericPoint W.scheme.left) ≤ 2) (s : W ⟶ W) (hss : s ≫ s = 𝟙 W)
    (hsm : s ≫ m = m) (hne : ∃ x, s.left x ≠ x)
    (hs : ∀ (κ : Type) [Field κ] (a c : Spec (.of κ) ⟶ W.scheme.left),
      a ≫ m.left = c ≫ m.left → c = a ∨ c = a ≫ s.left) :
    ∃ t : Cycles B W, composeCycles D (graphCycle G m) t = graphCycle G (𝟙 W) + graphCycle G s :=
  ⟨_, composeCycles_transposeGenerator m D G hm.range_eq hd hss hsm hne hs⟩

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end
