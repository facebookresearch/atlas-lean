/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicFinitePowerCycles
import MathlibExt.AlgebraicGeometry.Immersions
import MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient.Powers
import MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal.FiniteTransfers
import MathlibExt.AlgebraicGeometry.MotivicPowerBundlePullback

/-!
# External products of finite correspondences

Suppose that finite correspondences between smooth schemes over a field form a category whose
composition is biadditive and in which taking graphs is functorial. External products of finite
correspondences to `X` are compatible with the exchange of the two factors when `X × X` is integral.
If external products define a bifunctor on this category, then the product of two graphs is the
graph of the product and, for an integral `X`, the products of an identity with finite
correspondences to `X` are compatible with restrictions to rational points.
-/

set_option autoImplicit false

/-! ## External products of graphs and of swapped finite correspondences

Suppose that finite correspondences over a field form a category whose composition is biadditive and
in which taking graphs is functorial. This section proves three facts on their external products.

* If the external products of cycles define a bifunctor on this category, then the external product
  of the graphs of two morphisms is the graph of the product morphism.
* Let `a` be a finite correspondence from `U` to `X` and `b` one from `V` to `Y`. If `X × Y` and
  `Y × X` are integral, then exchanging the factors of `U × V` and those of `X × Y` turns `a × b`
  into `b × a`.
* Let `W` be isomorphic to the base and let `a` be a finite correspondence from `V` to `X`. If `X`
  is integral, then the external product of the identity of `W` with `a` is `a`, up to the
  isomorphisms `V ≅ W × V` and `X ≅ W × X`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels FiniteTransferProductModels MotivicFinitePowerCycles
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted (productSquare)
open MotivicAffinePowerQuotient (pairExt)

variable {k : Type} [Field k] {U V X Y : SmoothScheme k}

/-! ### Lengths and components under isomorphisms -/

private theorem length_self_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let := e.toRingHom.toAlgebra
  have h : Module.length R S = Module.length S S :=
    Module.length_eq_of_surjective (R := S) (S := R) (M := S) e.surjective
  rw [← h]
  exact (LinearEquiv.ofBijective (Algebra.linearMap R S) e.bijective).length_eq

private theorem length_stalk_of_isIso {S S' : Scheme.{0}} (θ : S ⟶ S') [IsIso θ] (x : S) :
    Module.length (S'.presheaf.stalk (θ x)) (S'.presheaf.stalk (θ x)) =
      Module.length (S.presheaf.stalk x) (S.presheaf.stalk x) :=
  length_self_eq_of_ringEquiv (asIso (θ.stalkMap x)).commRingCatIsoToRingEquiv

/- The bijection between the irreducible components of two homeomorphic spaces. -/
private def componentsEquiv {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (θ : S ≃ₜ S')
    :
    irreducibleComponents S ≃ irreducibleComponents S' where
  toFun z := ⟨θ '' z.1, by
    refine ⟨z.2.1.image θ θ.continuous.continuousOn, fun t ht hle => ?_⟩
    have h := z.2.2 (ht.image θ.symm θ.symm.continuous.continuousOn) (by
      rintro x hx
      exact ⟨θ x, hle ⟨x, hx, rfl⟩, θ.symm_apply_apply x⟩)
    intro y hy
    exact ⟨θ.symm y, h ⟨y, hy, rfl⟩, θ.apply_symm_apply y⟩⟩
  invFun z := ⟨θ.symm '' z.1, by
    refine ⟨z.2.1.image θ.symm θ.symm.continuous.continuousOn, fun t ht hle => ?_⟩
    have h := z.2.2 (ht.image θ θ.continuous.continuousOn) (by
      rintro x hx
      exact ⟨θ.symm x, hle ⟨x, hx, rfl⟩, θ.apply_symm_apply x⟩)
    intro y hy
    exact ⟨θ y, h ⟨y, hy, rfl⟩, θ.symm_apply_apply y⟩⟩
  left_inv z := Subtype.ext (by simp [Set.image_image])
  right_inv z := Subtype.ext (by simp [Set.image_image])

private theorem genericPoint_componentsEquiv {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S']
    [QuasiSober S] [QuasiSober S'] [T0Space S'] (θ : S ≃ₜ S') (z : irreducibleComponents S) :
    (componentsEquiv θ z).2.1.genericPoint = θ z.2.1.genericPoint := by
  have h₁ := (componentsEquiv θ z).2.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ (componentsEquiv θ z).2)
  have hz : IsClosed z.1 := isClosed_of_mem_irreducibleComponents _ z.2
  have h₂ := (z.2.1.isGenericPoint_genericPoint hz).image θ.continuous
  rw [(θ.isClosedMap _ hz).closure_eq] at h₂
  exact h₁.eq h₂

/-! ### Coordinates of products -/

variable (P : SmoothProductSystem k)

private theorem product_left_ext {S : Scheme.{0}} {a b : S ⟶ (P.obj X Y).scheme.left}
    (h₁ : a ≫ (P.geometry X Y).fst.left = b ≫ (P.geometry X Y).fst.left)
    (h₂ : a ≫ (P.geometry X Y).snd.left = b ≫ (P.geometry X Y).snd.left) : a = b :=
  (productSquare P X Y).hom_ext h₂ h₁

/- The lemma `pairExt` for morphisms of the category of smooth schemes: two of them to a product
`X × Y` with the same projections are equal. -/
private theorem product_hom_ext {S : SmoothScheme k} {a b : S ⟶ P.obj X Y}
    (h₁ : a ≫ (P.geometry X Y).fst = b ≫ (P.geometry X Y).fst)
    (h₂ : a ≫ (P.geometry X Y).snd = b ≫ (P.geometry X Y).snd) : a = b := pairExt P h₁ h₂

/- The first projection of the product `U × V ⟶ X × Y` of `f : U ⟶ X` and `g : V ⟶ Y` is the first
projection of `U × V` followed by `f`. -/
private theorem productMap_fst (f : U ⟶ X) (g : V ⟶ Y) :
    productMap P f g ≫ (P.geometry X Y).fst = (P.geometry U V).fst ≫ f :=
  (Category.assoc _ _ _).trans (P.map_fst U X V Y f g)

/- The second projection of the product `U × V ⟶ X × Y` of `f : U ⟶ X` and `g : V ⟶ Y` is the
second projection of `U × V` followed by `g`. -/
private theorem productMap_snd (f : U ⟶ X) (g : V ⟶ Y) :
    productMap P f g ≫ (P.geometry X Y).snd = (P.geometry U V).snd ≫ g :=
  (Category.assoc _ _ _).trans (P.map_snd U X V Y f g)

attribute [local simp] productLift_fst productLift_snd productMap_fst productMap_snd

/- The isomorphism of smooth schemes `X × Y ≅ Y × X` which exchanges the two factors. -/
private def productSwap (X Y : SmoothScheme k) : P.obj X Y ≅ P.obj Y X where
  hom := productLift P (P.geometry X Y).snd (P.geometry X Y).fst
  inv := productLift P (P.geometry Y X).snd (P.geometry Y X).fst
  hom_inv_id := by apply product_hom_ext P <;> simp
  inv_hom_id := by apply product_hom_ext P <;> simp

/-! ### External products of cycles -/

variable {P} (E : ExternalSystem P) (G : GraphSystem k)

private theorem externalCycles_generatorCycle (g : Generator U X) (h : Generator V Y) :
    externalCycles E (generatorCycle g) (generatorCycle h) = (E.geometry U X V Y g h).cycle := by
  simp [externalCycles, generatorCycle]

private theorem externalCycles_add_left (a a' : Cycles U X) (b : Cycles V Y) :
    externalCycles E (a + a') b = externalCycles E a b + externalCycles E a' b := by
  unfold externalCycles
  refine Finsupp.sum_add_index' (fun g => ?_) fun g n n' => ?_
  · simp
  · rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun h _ => by rw [add_mul, add_smul]

/- The external product of finite correspondences is additive in the second one. -/
private theorem externalCycles_add_right (a : Cycles U X) (b b' : Cycles V Y) :
    externalCycles E a (b + b') = externalCycles E a b + externalCycles E a b' := by
  unfold externalCycles
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  refine Finsupp.sum_add_index' (fun h => ?_) fun h m m' => ?_
  · simp
  · rw [mul_add, add_smul]

/- The external product of finite correspondences from `U` to `X` and from `V` to `Y`, as a
biadditive map to the finite correspondences from `U × V` to `X × Y`. -/
private def externalHom : Cycles U X →+ Cycles V Y →+ Cycles (P.obj U V) (P.obj X Y) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => externalCycles E a b)
    (externalCycles_add_right E a)) fun a a' => by
      exact AddMonoidHom.ext fun b => externalCycles_add_left E a a' b

private theorem externalHom_apply (a : Cycles U X) (b : Cycles V Y) :
    externalHom E a b = externalCycles E a b := rfl

private theorem graphCycle_eq_sum (f : U ⟶ X) [Fintype (irreducibleComponents U.scheme.left)] :
    graphCycle G f = ∑ z : irreducibleComponents U.scheme.left,
      generatorCycle ((G.geometry U X f).image z) := by
  change GraphGeometry.cycle _ = _
  unfold GraphGeometry.cycle
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

private theorem externalGeometry_cycle_eq_sum {g : Generator U X} {h : Generator V Y}
    (D : ExternalGeometry P g h) [Fintype (irreducibleComponents (externalScheme g h))] :
    D.cycle = ∑ z : irreducibleComponents (externalScheme g h),
      ((Module.length ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)
        ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)).toNat : ℤ) •
          generatorCycle (D.image z) := by
  unfold ExternalGeometry.cycle
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/- Two generators on the graph of a morphism with the same image in the source are equal. -/
private theorem generator_graph_ext (φ : U ⟶ X) {e e' : Generator U X}
    (he : (e.support : Set (productScheme U X)) ⊆ Set.range (graphMap φ))
    (he' : (e'.support : Set (productScheme U X)) ⊆ Set.range (graphMap φ))
    (h : Set.range (toSource e) = Set.range (toSource e')) : e = e' := by
  have hs (e : Generator U X)
      (he : (e.support : Set (productScheme U X)) ⊆ Set.range (graphMap φ)) :
      (e.support : Set (productScheme U X)) = graphMap φ '' Set.range (toSource e) := by
    rw [← e.presentation.support_eq, (inclusion_eq_toSource_comp_graphMap φ e he).2,
      ← Set.range_comp]
    rfl
  exact generator_eq_of_support_subset (by rw [hs e he, hs e' he', h])

/- If the support of a generator is the closure of a point `p` of `U × X`, then the image of the
generator in `U` is the closure of the image of `p`. -/
private theorem range_toSource_of_support_eq (e : Generator U X) (p : productScheme U X)
    (h : (e.support : Set (productScheme U X)) = closure {p}) :
    Set.range (toSource e) = closure {pullback.fst U.scheme.hom X.scheme.hom p} := by
  have hs : Set.range (toSource e) = pullback.fst U.scheme.hom X.scheme.hom '' closure {p} := by
    rw [← h, ← e.presentation.support_eq, ← Set.range_comp]
    rfl
  apply Set.Subset.antisymm
  · rw [hs, ← Set.image_singleton]
    exact image_closure_subset_closure_image (pullback.fst U.scheme.hom X.scheme.hom).continuous
  · refine closure_minimal (Set.singleton_subset_iff.2 ?_) (toSource e).isClosedMap.isClosed_range
    rw [hs]
    exact ⟨p, subset_closure rfl, rfl⟩

/- The first coordinate of the projection of the external product of two generators is determined by
the projections to the two sources. -/
private theorem externalProjection_source_ext {g : Generator U X} {h : Generator V Y}
    (D : ExternalProjection P g h) {S : Scheme.{0}} (θ : externalScheme g h ⟶ S)
    (q : S ⟶ (P.obj U V).scheme.left)
    (h₁ : pullback.fst (generatorBase g) (generatorBase h) ≫ toSource g =
      θ ≫ q ≫ (P.geometry U V).fst.left)
    (h₂ : pullback.snd (generatorBase g) (generatorBase h) ≫ toSource h =
      θ ≫ q ≫ (P.geometry U V).snd.left) :
    D.map ≫ pullback.fst (P.obj U V).scheme.hom (P.obj X Y).scheme.hom = θ ≫ q := by
  apply product_left_ext P
  · rw [Category.assoc, Category.assoc, D.firstSource]
    exact h₁
  · rw [Category.assoc, Category.assoc, D.secondSource]
    exact h₂

/- The external product of generators on two graphs lies on the graph of the product. -/
private theorem externalProjection_graph (f : U ⟶ X) (φ : V ⟶ Y) {g : Generator U X}
    {h : Generator V Y}
    (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f))
    (hh : (h.support : Set (productScheme V Y)) ⊆ Set.range (graphMap φ))
    (D : ExternalProjection P g h) :
    D.map = (D.map ≫ pullback.fst (P.obj U V).scheme.hom (P.obj X Y).scheme.hom) ≫
      graphMap (productMap P f φ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, graphMap, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, graphMap, pullback.lift_snd]
    have ht {U X : SmoothScheme k} (f : U ⟶ X) (g : Generator U X)
        (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f)) :
        g.presentation.inclusion ≫ pullback.snd _ _ = toSource g ≫ f.left := by
      rw [(inclusion_eq_toSource_comp_graphMap f g hg).2, Category.assoc, graphMap,
        pullback.lift_snd]
    have hf : (productMap P f φ).left ≫ (P.geometry X Y).fst.left =
        (P.geometry U V).fst.left ≫ f.left := congrArg Over.Hom.left (productMap_fst P f φ)
    have hs : (productMap P f φ).left ≫ (P.geometry X Y).snd.left =
        (P.geometry U V).snd.left ≫ φ.left := congrArg Over.Hom.left (productMap_snd P f φ)
    apply product_left_ext P
    · rw [Category.assoc, D.firstTarget, Category.assoc, hf, Category.assoc,
        reassoc_of% D.firstSource]
      congr 1
      exact ht f g hg
    · rw [Category.assoc, D.secondTarget, Category.assoc, hs, Category.assoc,
        reassoc_of% D.secondSource]
      congr 1
      exact ht φ h hh

/-! ### The external product of two graphs -/

/- The multiplicity of a component of the external product of two generators on graphs depends
only on the components in the sources, not on the morphisms. -/
private theorem externalCycle_apply_eq {X' Y' : SmoothScheme k} (f : U ⟶ X) (φ : V ⟶ Y)
    (f' : U ⟶ X')
    (φ' : V ⟶ Y') {g : Generator U X} {h : Generator V Y} {g' : Generator U X'}
    {h' : Generator V Y'}
    (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f))
    (hh : (h.support : Set (productScheme V Y)) ⊆ Set.range (graphMap φ))
    (hg' : (g'.support : Set (productScheme U X')) ⊆ Set.range (graphMap f'))
    (hh' : (h'.support : Set (productScheme V Y')) ⊆ Set.range (graphMap φ'))
    (hgg : Set.range (toSource g) = Set.range (toSource g'))
    (hhh : Set.range (toSource h) = Set.range (toSource h'))
    {e : Generator (P.obj U V) (P.obj X Y)} {e' : Generator (P.obj U V) (P.obj X' Y')}
    (he : (e.support : Set (productScheme _ _)) ⊆ Set.range (graphMap (productMap P f φ)))
    (he' : (e'.support : Set (productScheme _ _)) ⊆ Set.range (graphMap (productMap P f' φ')))
    (hee : Set.range (toSource e) = Set.range (toSource e')) :
    (E.geometry U X V Y g h).cycle e = (E.geometry U X' V Y' g' h').cycle e' := by
  classical
  let D := E.geometry U X V Y g h
  let D' := E.geometry U X' V Y' g' h'
  have := (inclusion_eq_toSource_comp_graphMap f g hg).1
  have := (inclusion_eq_toSource_comp_graphMap φ h hh).1
  have := (inclusion_eq_toSource_comp_graphMap f' g' hg').1
  have := (inclusion_eq_toSource_comp_graphMap φ' h' hh').1
  obtain ⟨ε₁, hε₁⟩ :=
    IsClosedImmersion.exists_iso_hom_comp_eq_of_range_eq (toSource g) (toSource g') hgg
  obtain ⟨ε₂, hε₂⟩ :=
    IsClosedImmersion.exists_iso_hom_comp_eq_of_range_eq (toSource h) (toSource h') hhh
  let θ : externalScheme g h ⟶ externalScheme g' h' :=
    pullback.map (generatorBase g) (generatorBase h) (generatorBase g') (generatorBase h')
      ε₁.hom ε₂.hom (𝟙 _)
      (by rw [Category.comp_id]
          change g.presentation.inclusion ≫ _ ≫ _ = ε₁.hom ≫ g'.presentation.inclusion ≫ _ ≫ _
          rw [← Category.assoc, ← Category.assoc g'.presentation.inclusion, ← Category.assoc]
          exact congrArg (· ≫ U.scheme.hom) hε₁.symm)
      (by rw [Category.comp_id]
          change h.presentation.inclusion ≫ _ ≫ _ = ε₂.hom ≫ h'.presentation.inclusion ≫ _ ≫ _
          rw [← Category.assoc, ← Category.assoc h'.presentation.inclusion, ← Category.assoc]
          exact congrArg (· ≫ V.scheme.hom) hε₂.symm)
  have : IsIso θ := by dsimp only [θ]; infer_instance
  have hθ₁ : θ ≫ pullback.fst (generatorBase g') (generatorBase h') =
      pullback.fst (generatorBase g) (generatorBase h) ≫ ε₁.hom := pullback.lift_fst _ _ _
  have hθ₂ : θ ≫ pullback.snd (generatorBase g') (generatorBase h') =
      pullback.snd (generatorBase g) (generatorBase h) ≫ ε₂.hom := pullback.lift_snd _ _ _
  let q := D'.projection.map ≫ pullback.fst (P.obj U V).scheme.hom (P.obj X' Y').scheme.hom
  have hq : D.projection.map ≫ pullback.fst (P.obj U V).scheme.hom (P.obj X Y).scheme.hom =
      θ ≫ q := by
    apply externalProjection_source_ext
    · have h₁ : q ≫ (P.geometry U V).fst.left = pullback.fst _ _ ≫ toSource g' :=
        (Category.assoc _ _ _).trans D'.projection.firstSource
      rw [h₁, reassoc_of% hθ₁, hε₁]
    · have h₁ : q ≫ (P.geometry U V).snd.left = pullback.snd _ _ ≫ toSource h' :=
        (Category.assoc _ _ _).trans D'.projection.secondSource
      rw [h₁, reassoc_of% hθ₂, hε₂]
  have hgraph {X Y : SmoothScheme k} (f : U ⟶ X) (φ : V ⟶ Y) {g : Generator U X}
      {h : Generator V Y} (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f))
      (hh : (h.support : Set (productScheme V Y)) ⊆ Set.range (graphMap φ))
      (D : ExternalGeometry P g h) (z : irreducibleComponents (externalScheme g h)) :
      ((D.image z).support : Set (productScheme _ _)) ⊆
        Set.range (graphMap (productMap P f φ)) := by
    rw [D.image_eq z]
    refine closure_minimal (Set.singleton_subset_iff.2 ?_)
      (graphMap _).isClosedEmbedding.isClosed_range
    rw [externalProjection_graph f φ hg hh D.projection]
    exact ⟨_, rfl⟩
  let := D.noetherian
  let := D'.noetherian
  let : Finite (irreducibleComponents (externalScheme g h)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (irreducibleComponents (externalScheme g' h')) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents (externalScheme g h))
  let := Fintype.ofFinite (irreducibleComponents (externalScheme g' h'))
  let ε := componentsEquiv θ.homeomorph
  change D.cycle e = D'.cycle e'
  rw [externalGeometry_cycle_eq_sum D, externalGeometry_cycle_eq_sum D', Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  refine Fintype.sum_equiv ε _ _ fun z => ?_
  have hζ : (ε z).2.1.genericPoint = θ z.2.1.genericPoint :=
    genericPoint_componentsEquiv θ.homeomorph z
  have hlen : Module.length ((externalScheme g' h').presheaf.stalk (ε z).2.1.genericPoint)
      ((externalScheme g' h').presheaf.stalk (ε z).2.1.genericPoint) =
      Module.length ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)
        ((externalScheme g h).presheaf.stalk z.2.1.genericPoint) := by
    rw [hζ]
    exact length_stalk_of_isIso θ _
  have hr : Set.range (toSource (D.image z)) = Set.range (toSource (D'.image (ε z))) := by
    rw [range_toSource_of_support_eq _ _ (D.image_eq z),
      range_toSource_of_support_eq _ _ (D'.image_eq (ε z)), hζ]
    exact congrArg (fun a : externalScheme g h ⟶ (P.obj U V).scheme.left =>
      closure {a z.2.1.genericPoint}) hq
  have hiff : D.image z = e ↔ D'.image (ε z) = e' := by
    constructor
    · intro hz
      exact generator_graph_ext _ (hgraph f' φ' hg' hh' D' _) he' (by rw [← hr, hz, hee])
    · intro hz
      exact generator_graph_ext _ (hgraph f φ hg hh D _) he (by rw [hr, hz, hee])
  rw [Finsupp.smul_apply, Finsupp.smul_apply, hlen, generatorCycle, generatorCycle,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [hiff]

private theorem externalImage_support_subset (f : U ⟶ X) (φ : V ⟶ Y) {g : Generator U X}
    {h : Generator V Y} (hg : (g.support : Set (productScheme U X)) ⊆ Set.range (graphMap f))
    (hh : (h.support : Set (productScheme V Y)) ⊆ Set.range (graphMap φ))
    (D : ExternalGeometry P g h) (z : irreducibleComponents (externalScheme g h)) :
    ((D.image z).support : Set (productScheme _ _)) ⊆
      Set.range (graphMap (productMap P f φ)) := by
  rw [D.image_eq z]
  refine closure_minimal (Set.singleton_subset_iff.2 ?_)
    (graphMap _).isClosedEmbedding.isClosed_range
  rw [externalProjection_graph f φ hg hh D.projection]
  exact ⟨_, rfl⟩

private theorem exists_image_of_externalCycle_ne_zero {g : Generator U X} {h : Generator V Y}
    (D : ExternalGeometry P g h) (e : Generator (P.obj U V) (P.obj X Y)) (he : D.cycle e ≠ 0) :
    ∃ z, D.image z = e := by
  classical
  by_contra hc
  push Not at hc
  apply he
  unfold ExternalGeometry.cycle
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Finsupp.smul_apply, generatorCycle, Finsupp.single_apply, ite_eq_right (hc z), smul_zero]

private theorem range_toSource_graph (f : U ⟶ X) (z : irreducibleComponents U.scheme.left) :
    Set.range (toSource ((G.geometry U X f).image z)) = z.1 := by
  have hz := z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ z.2)
  refine (range_toSource_of_support_eq _ _ ((G.geometry U X f).image_eq z)).trans (.trans ?_ hz.def)
  exact congrArg (fun a : U.scheme.left ⟶ U.scheme.left => closure {a z.2.1.genericPoint})
    (pullback.lift_fst _ _ _)

private theorem support_graph_subset (f : U ⟶ X) (z : irreducibleComponents U.scheme.left) :
    (((G.geometry U X f).image z).support : Set (productScheme U X)) ⊆ Set.range (graphMap f) := by
  rw [(G.geometry U X f).image_eq z]
  exact closure_minimal (Set.singleton_subset_iff.2 ⟨_, rfl⟩)
    (graphMap f).isClosedEmbedding.isClosed_range

/- Every generator on the graph of a morphism is given by an irreducible component of the source. -/
private theorem exists_image_eq (f : U ⟶ X) (e : Generator U X)
    (he : (e.support : Set (productScheme U X)) ⊆ Set.range (graphMap f)) :
    ∃ z, (G.geometry U X f).image z = e := by
  classical
  let := U.noetherian
  let : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  by_contra hc
  push Not at hc
  have h := graphCycle_apply G f e
  rw [ite_eq_left he, graphCycle_eq_sum, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun z _ => by
    rw [generatorCycle, Finsupp.single_apply, ite_eq_right (hc z)]] at h
  exact zero_ne_one h

/- If the external products of cycles define a bifunctor on the category of finite correspondences,
then the external product of the identities is the identity of the product. -/
private theorem externalCycles_id {D : CompositionSystem k} [CorrespondenceLaws D G]
    (C : CorrespondenceProductModel D G P E) (U V : SmoothScheme k) :
    externalCycles E (graphCycle G (𝟙 U)) (graphCycle G (𝟙 V)) =
      graphCycle G (𝟙 (P.obj U V)) := by
  have h := C.maps_eq ⟨U⟩ ⟨U⟩ ⟨V⟩ ⟨V⟩ (𝟙 _) (𝟙 _)
  have h₁ : (C.tensor.map (𝟙 (⟨U⟩ : CorrespondenceObject D G))).app ⟨V⟩ = 𝟙 _ :=
    congrArg (fun b => b.app ⟨V⟩) (C.tensor.map_id ⟨U⟩)
  rw [h₁, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans,
    eqToHom_refl] at h
  exact h.symm

/- **The external product of two graphs is the graph of the product morphism.** Suppose that finite
correspondences form a category whose composition is biadditive and in which taking graphs is
functorial, and that the external products of cycles define a bifunctor on this category. For
morphisms of smooth schemes `f : U ⟶ X` and `φ : V ⟶ Y`, the external product of the graphs of `f`
and `φ` is the graph of `f × φ`. -/
private theorem externalCycles_graph {D : CompositionSystem k} [CorrespondenceLaws D G]
    (C : CorrespondenceProductModel D G P E) (f : U ⟶ X) (φ : V ⟶ Y) :
    externalCycles E (graphCycle G f) (graphCycle G φ) = graphCycle G (productMap P f φ) := by
  classical
  let := U.noetherian
  let := V.noetherian
  let : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (irreducibleComponents V.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  let := Fintype.ofFinite (irreducibleComponents V.scheme.left)
  have hexp {X Y : SmoothScheme k} (f : U ⟶ X) (φ : V ⟶ Y) (e : Generator _ _) :
      externalCycles E (graphCycle G f) (graphCycle G φ) e =
        ∑ a : irreducibleComponents U.scheme.left, ∑ b : irreducibleComponents V.scheme.left,
          (E.geometry U X V Y ((G.geometry U X f).image a)
            ((G.geometry V Y φ).image b)).cycle e := by
    rw [← externalHom_apply, graphCycle_eq_sum G f, map_sum, AddMonoidHom.finsetSum_apply,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [graphCycle_eq_sum G φ, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [externalHom_apply, externalCycles_generatorCycle]
  ext e
  rw [graphCycle_apply]
  split_ifs with he
  · obtain ⟨e', he', hee⟩ : ∃ e' : Generator (P.obj U V) (P.obj U V),
        (e'.support : Set (productScheme _ _)) ⊆ Set.range (graphMap (𝟙 (P.obj U V))) ∧
          Set.range (toSource e) = Set.range (toSource e') := by
      obtain ⟨z, rfl⟩ := exists_image_eq G _ e he
      exact ⟨(G.geometry _ _ (𝟙 (P.obj U V))).image z, support_graph_subset G _ _, by
        rw [range_toSource_graph, range_toSource_graph]⟩
    have hid : productMap P (𝟙 U) (𝟙 V) = 𝟙 _ := by apply product_hom_ext P <;> simp
    have h₁ : externalCycles E (graphCycle G (𝟙 U)) (graphCycle G (𝟙 V)) e' = 1 := by
      rw [externalCycles_id E G C, graphCycle_apply, ite_eq_left he']
    rw [← h₁, hexp, hexp]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine externalCycle_apply_eq E f φ (𝟙 U) (𝟙 V) (support_graph_subset G _ _)
      (support_graph_subset G _ _) (support_graph_subset G _ _) (support_graph_subset G _ _)
      ?_ ?_ he (by rwa [hid]) hee
    · rw [range_toSource_graph, range_toSource_graph]
    · rw [range_toSource_graph, range_toSource_graph]
  · rw [hexp]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_contra hne
    obtain ⟨z, rfl⟩ := exists_image_of_externalCycle_ne_zero _ _ hne
    exact he (externalImage_support_subset f φ (support_graph_subset G _ _)
      (support_graph_subset G _ _) _ z)

/-! ### Exchanging the two factors -/

/- Biadditive maps on finite correspondences are determined by their values on generators. -/
private theorem biadditive_ext {M : Type*} [AddCommGroup M] {F F' : Cycles U X →+ Cycles V Y →+ M}
    (h : ∀ g h, F (generatorCycle g) (generatorCycle h) =
      F' (generatorCycle g) (generatorCycle h)) : F = F' := by
  refine Finsupp.addHom_ext' fun g => AddMonoidHom.ext_int ?_
  refine Finsupp.addHom_ext' fun h' => AddMonoidHom.ext_int ?_
  exact h g h'

/- Two generators are equal if the support of the first one is the image of a set which contains a
point `p`, and that of the second one is the image of the closure of a point with the same image as
`p`. -/
private theorem generator_eq_of_image {U' X' U'' X'' : SmoothScheme k}
    {m : productScheme U X ⟶ productScheme U'' X''}
    {m' : productScheme U' X' ⟶ productScheme U'' X''} {e e' : Generator U'' X''}
    {s : Set (productScheme U X)} {p : productScheme U X} {p' : productScheme U' X'}
    (he : (e.support : Set (productScheme U'' X'')) = m '' s) (hp : p ∈ s)
    (he' : (e'.support : Set (productScheme U'' X'')) = m' '' closure {p'}) (h : m' p' = m p) :
    e = e' := by
  refine (generator_eq_of_support_subset ?_).symm
  rw [he']
  refine (image_closure_subset_closure_image m'.continuous).trans ?_
  rw [Set.image_singleton, h]
  exact closure_minimal (Set.singleton_subset_iff.2 (he ▸ Set.mem_image_of_mem m hp))
    e.support.isClosed

/- **Exchanging the two factors of an external product.** Suppose that finite correspondences form
a category whose composition is biadditive and in which taking graphs is functorial, and that the
products `X × Y` and `Y × X` are integral. For finite correspondences `a` from `U` to `X` and `b`
from `V` to `Y`, the exchange of the factors of `U × V` followed by `b × a` is `a × b` followed by
the exchange of the factors of `X × Y`. -/
private theorem composeCycles_productSwap (D : CompositionSystem k) [CorrespondenceLaws D G]
    [IsIntegral (P.obj X Y).scheme.left] [IsIntegral (P.obj Y X).scheme.left]
    (a : Cycles U X) (b : Cycles V Y) :
    composeCycles D (graphCycle G (productSwap P U V).hom) (externalCycles E b a) =
      composeCycles D (externalCycles E a b) (graphCycle G (productSwap P X Y).hom) := by
  classical
  have : IsIso (productSwap P X Y).hom.left :=
    inferInstanceAs (IsIso (schemeFunctor.map (productSwap P X Y).hom))
  obtain ⟨m₁, F₁, hm₁, hm₁', hF₁, h₁⟩ := exists_push D G (P.obj U V) (productSwap P X Y).hom
  obtain ⟨m₂, F₂, hm₂, hm₂', hF₂, h₂⟩ := exists_pull D G (P.obj Y X) (productSwap P U V)
  rw [h₁, h₂]
  let F : Cycles U X →+ Cycles V Y →+ Cycles (P.obj U V) (P.obj Y X) :=
    AddMonoidHom.flip ((AddMonoidHom.compHom (Finsupp.mapDomain.addMonoidHom F₂)).comp
      (externalHom E))
  let F' : Cycles U X →+ Cycles V Y →+ Cycles (P.obj U V) (P.obj Y X) :=
    (AddMonoidHom.compHom (Finsupp.mapDomain.addMonoidHom F₁)).comp (externalHom E)
  suffices h : F = F' from congrArg (fun K : Cycles U X →+ Cycles V Y →+ _ => K a b) h
  refine biadditive_ext fun g h => ?_
  change Finsupp.mapDomain F₂ (externalCycles E (generatorCycle h) (generatorCycle g)) =
    Finsupp.mapDomain F₁ (externalCycles E (generatorCycle g) (generatorCycle h))
  rw [externalCycles_generatorCycle, externalCycles_generatorCycle]
  let D₁ := E.geometry U X V Y g h
  let D₂ := E.geometry V Y U X h g
  let θ : externalScheme g h ⟶ externalScheme h g := (pullbackSymmetry _ _).hom
  have : IsIso θ := by dsimp only [θ]; infer_instance
  have hθ₁ : θ ≫ pullback.fst (generatorBase h) (generatorBase g) =
      pullback.snd (generatorBase g) (generatorBase h) := pullbackSymmetry_hom_comp_fst _ _
  have hθ₂ : θ ≫ pullback.snd (generatorBase h) (generatorBase g) =
      pullback.fst (generatorBase g) (generatorBase h) := pullbackSymmetry_hom_comp_snd _ _
  let := D₁.noetherian
  let := D₂.noetherian
  let : Finite (irreducibleComponents (externalScheme g h)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (irreducibleComponents (externalScheme h g)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents (externalScheme g h))
  let := Fintype.ofFinite (irreducibleComponents (externalScheme h g))
  let ε := componentsEquiv θ.homeomorph
  change Finsupp.mapDomain F₂ D₂.cycle = Finsupp.mapDomain F₁ D₁.cycle
  rw [externalGeometry_cycle_eq_sum D₁, externalGeometry_cycle_eq_sum D₂,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine (Fintype.sum_equiv ε _ _ fun z => ?_).symm
  have hζ : (ε z).2.1.genericPoint = θ z.2.1.genericPoint :=
    genericPoint_componentsEquiv θ.homeomorph z
  have hlen : Module.length ((externalScheme h g).presheaf.stalk (ε z).2.1.genericPoint)
      ((externalScheme h g).presheaf.stalk (ε z).2.1.genericPoint) =
      Module.length ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)
        ((externalScheme g h).presheaf.stalk z.2.1.genericPoint) := by
    rw [hζ]
    exact length_stalk_of_isIso θ _
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, hlen, generatorCycle, generatorCycle,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hmap : D₁.projection.map ≫ m₁ = θ ≫ D₂.projection.map ≫ m₂ := by
    have e₁ : (productSwap P U V).inv.left ≫ (P.geometry U V).fst.left =
        (P.geometry V U).snd.left := congrArg Over.Hom.left (productLift_fst P _ _)
    have e₂ : (productSwap P U V).inv.left ≫ (P.geometry U V).snd.left =
        (P.geometry V U).fst.left := congrArg Over.Hom.left (productLift_snd P _ _)
    have e₃ : (productSwap P X Y).hom.left ≫ (P.geometry Y X).fst.left =
        (P.geometry X Y).snd.left := congrArg Over.Hom.left (productLift_fst P _ _)
    have e₄ : (productSwap P X Y).hom.left ≫ (P.geometry Y X).snd.left =
        (P.geometry X Y).fst.left := congrArg Over.Hom.left (productLift_snd P _ _)
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, Category.assoc, Category.assoc, hm₂]
      apply product_left_ext P
      · simp only [Category.assoc, e₁]
        rw [D₁.projection.firstSource, D₂.projection.secondSource, reassoc_of% hθ₂]
      · simp only [Category.assoc, e₂]
        rw [D₁.projection.secondSource, D₂.projection.firstSource, reassoc_of% hθ₁]
    · rw [Category.assoc, hm₁', Category.assoc, Category.assoc, hm₂']
      apply product_left_ext P
      · simp only [Category.assoc, e₃]
        rw [D₁.projection.secondTarget, D₂.projection.firstTarget, reassoc_of% hθ₁]
      · simp only [Category.assoc, e₄]
        rw [D₁.projection.firstTarget, D₂.projection.secondTarget, reassoc_of% hθ₂]
  congr 2
  refine generator_eq_of_image (hF₁ _) (D₁.image_eq z ▸ subset_closure rfl)
    ((hF₂ _).trans (congrArg _ (D₂.image_eq (ε z)))) ?_
  rw [hζ]
  exact (congrArg (fun a : externalScheme g h ⟶ productScheme (P.obj U V) (P.obj Y X) =>
    a z.2.1.genericPoint) hmap).symm

/-! ### External products with a point -/

/- The isomorphism `V ≅ W × V`, for a smooth scheme `W` isomorphic to the base. -/
private def pointProductIso (W V : SmoothScheme k) [IsIso W.scheme.hom] : V ≅ P.obj W V where
  hom := productLift P (Over.homMk (V.scheme.hom ≫ inv W.scheme.hom) (by simp)) (𝟙 V)
  inv := (P.geometry W V).snd
  hom_inv_id := productLift_snd P _ _
  inv_hom_id := by
    apply product_hom_ext P
    · apply Over.OverMorphism.ext
      have h {S : SmoothScheme k} (a : S ⟶ W) : a.left = S.scheme.hom ≫ inv W.scheme.hom := by
        rw [IsIso.eq_comp_inv]
        exact Over.w a
      rw [h, h]
    · rw [Category.assoc, productLift_snd, Category.comp_id, Category.id_comp]

/- **The external product with the identity of a point.** Suppose that finite correspondences form
a category whose composition is biadditive and in which taking graphs is functorial. Let `W` be
isomorphic to the base and let `X` be integral. For a finite correspondence `a` from `V` to `X`, the
isomorphism `V ≅ W × V` followed by `id × a` is `a` followed by the isomorphism `X ≅ W × X`. -/
private theorem composeCycles_pointProduct (D : CompositionSystem k) [CorrespondenceLaws D G]
    (W : SmoothScheme k) [IsIso W.scheme.hom] [IsIntegral X.scheme.left] (a : Cycles V X) :
    composeCycles D (graphCycle G (pointProductIso (P := P) W V).hom)
        (externalCycles E (graphCycle G (𝟙 W)) a) =
      composeCycles D a (graphCycle G (pointProductIso (P := P) W X).hom) := by
  classical
  have : IsIntegral W.scheme.left := IsIntegral.of_isIso (inv W.scheme.hom)
  have : IsIso (pointProductIso (P := P) W X).hom.left :=
    inferInstanceAs (IsIso (schemeFunctor.map (pointProductIso (P := P) W X).hom))
  have : IsIntegral (P.obj W X).scheme.left :=
    IsIntegral.of_isIso (pointProductIso (P := P) W X).hom.left
  obtain ⟨m₁, F₁, hm₁, hm₁', hF₁, h₁⟩ := exists_push D G V (pointProductIso (P := P) W X).hom
  obtain ⟨m₂, F₂, hm₂, hm₂', hF₂, h₂⟩ :=
    exists_pull D G (P.obj W X) (pointProductIso (P := P) W V)
  rw [h₁, h₂]
  let F : Cycles V X →+ Cycles V (P.obj W X) :=
    (Finsupp.mapDomain.addMonoidHom F₂).comp (externalHom E (graphCycle G (𝟙 W)))
  suffices h : F = Finsupp.mapDomain.addMonoidHom F₁ from
    congrArg (fun K : Cycles V X →+ _ => K a) h
  refine Finsupp.addHom_ext' fun g => AddMonoidHom.ext_int ?_
  change Finsupp.mapDomain F₂ (externalCycles E (graphCycle G (𝟙 W)) (generatorCycle g)) =
    Finsupp.mapDomain F₁ (generatorCycle g)
  let (S : Scheme.{0}) [IrreducibleSpace S] : Unique (irreducibleComponents S) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  let := W.noetherian
  let : Finite (irreducibleComponents W.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents W.scheme.left)
  let z₀ : irreducibleComponents W.scheme.left := default
  let g₀ := (G.geometry W W (𝟙 W)).image z₀
  have hg₀ : graphCycle G (𝟙 W) = generatorCycle g₀ := by
    rw [graphCycle_eq_sum, Fintype.sum_unique]
  rw [hg₀, externalCycles_generatorCycle]
  have hc : IsClosedImmersion (toSource g₀) :=
    (inclusion_eq_toSource_comp_graphMap _ g₀ (support_graph_subset G _ _)).1
  have hsurj : Surjective (toSource g₀) := ⟨by
    have h : z₀.1 = Set.univ := irreducibleComponents_eq_singleton.subset z₀.2
    rw [← Set.range_eq_univ, range_toSource_graph, h]⟩
  have hiso : IsIso (toSource g₀) := isIso_of_isClosedImmersion_of_surjective _
  have hbase {V X : SmoothScheme k} (g : Generator V X) :
      generatorBase g = toSource g ≫ V.scheme.hom := (Category.assoc _ _ _).symm
  have hiso' : IsIso (generatorBase g₀) := by rw [hbase]; infer_instance
  let D₁ := E.geometry W W V X g₀ g
  let p₂ : externalScheme g₀ g ⟶ g.presentation.scheme := pullback.snd _ _
  have : IsIso p₂ := by dsimp only [p₂]; infer_instance
  have : IsIntegral (externalScheme g₀ g) := IsIntegral.of_isIso (inv p₂)
  let := D₁.noetherian
  let : Finite (irreducibleComponents (externalScheme g₀ g)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents (externalScheme g₀ g))
  let z : irreducibleComponents (externalScheme g₀ g) := default
  have hlen : Module.length ((externalScheme g₀ g).presheaf.stalk z.2.1.genericPoint)
      ((externalScheme g₀ g).presheaf.stalk z.2.1.genericPoint) = 1 := by
    have hf : IsField ((externalScheme g₀ g).presheaf.stalk z.2.1.genericPoint) := by
      apply isField_stalk_of_closure_mem_irreducibleComponents
      rw [(z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ z.2)).def]
      exact z.2
    let := hf.toField
    exact Module.length_eq_one _ _
  have hD : D₁.cycle = generatorCycle (D₁.image z) := by
    rw [externalGeometry_cycle_eq_sum D₁, Fintype.sum_unique]
    change _ • generatorCycle (D₁.image z) = _
    rw [hlen]
    simp
  change Finsupp.mapDomain F₂ D₁.cycle = _
  rw [hD, generatorCycle, generatorCycle, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hmap : D₁.projection.map ≫ m₂ = p₂ ≫ g.presentation.inclusion ≫ m₁ := by
    have e₁ : (pointProductIso (P := P) W V).inv = (P.geometry W V).snd := rfl
    have e₂ : (pointProductIso (P := P) W X).hom.left ≫ (P.geometry W X).snd.left = 𝟙 _ :=
      congrArg Over.Hom.left (productLift_snd P _ _)
    apply pullback.hom_ext
    · rw [Category.assoc, hm₂, Category.assoc, Category.assoc, hm₁, e₁]
      exact D₁.projection.secondSource
    · rw [Category.assoc, hm₂', Category.assoc, Category.assoc, hm₁']
      apply product_left_ext P
      · rw [← cancel_mono W.scheme.hom]
        have h₁ : (P.geometry W X).fst.left ≫ W.scheme.hom = (P.obj W X).scheme.hom := Over.w _
        have h₂ : (pointProductIso (P := P) W X).hom.left ≫ (P.obj W X).scheme.hom =
          X.scheme.hom := Over.w _
        have h₃ : pullback.snd (P.obj W V).scheme.hom (P.obj W X).scheme.hom ≫
            (P.obj W X).scheme.hom = pullback.fst _ _ ≫ (P.obj W V).scheme.hom :=
          pullback.condition.symm
        have h₄ : (P.geometry W V).snd.left ≫ V.scheme.hom = (P.obj W V).scheme.hom := Over.w _
        have h₅ : pullback.fst (P.obj W V).scheme.hom (P.obj W X).scheme.hom ≫
            (P.obj W V).scheme.hom = pullback.fst _ _ ≫
              (P.geometry W V).snd.left ≫ V.scheme.hom := congrArg (_ ≫ ·) h₄.symm
        simp only [Category.assoc, h₁, h₂, h₃]
        rw [h₅, reassoc_of% D₁.projection.secondSource, pullback.condition]
      · rw [Category.assoc, D₁.projection.secondTarget]
        simp only [Category.assoc, e₂, Category.comp_id]
        rfl
  congr 1
  refine (generator_eq_of_image (hF₁ g) (p := g.presentation.inclusion (p₂ z.2.1.genericPoint))
    (g.presentation.support_eq ▸ Set.mem_range_self _)
      ((hF₂ _).trans (congrArg _ (D₁.image_eq z))) ?_).symm
  exact congrArg (fun a : externalScheme g₀ g ⟶ productScheme V (P.obj W X) =>
    a z.2.1.genericPoint) hmap

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-! ## The product with a fixed scheme

For a smooth scheme `W`, the external product with the identity of `W` sends the finite
correspondences from `V` to `X` to those from `W × V` to `W × X`. Suppose that finite
correspondences form a category whose composition is biadditive and in which taking graphs is
functorial, and that the external products of cycles define a bifunctor on it. Then this map is
compatible with compositions and, when `X` is integral, with the restriction to a rational point of
`W`, that is to a morphism `O ⟶ W` whose source is isomorphic to the base.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicFinitePowerCycles

-- The product of the identity of `W` and of `f` is the image of `f` under the functor `W × -`.
public theorem productMap_id_left {k : Type} [Field k] {P : SmoothProductSystem k}
    (W : SmoothScheme k) {U V : SmoothScheme k} (f : U ⟶ V) :
    productMap P (𝟙 W) f = (P.tensor.obj W).map f := by
  rw [productMap, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

variable {k : Type} [Field k] {D : CompositionSystem k} {G : GraphSystem k}
  [CorrespondenceLaws D G]
  {P : SmoothProductSystem k} {E : ExternalSystem P}

variable (E) in
/-- The external product of a finite correspondence from `U` to `X` and of one from `V` to `Y`, as a
morphism from `U × V` to `X × Y` in the category of finite correspondences. -/
@[expose] public def externalHomOf {U X V Y : CorrespondenceObject D G} (a : U ⟶ X) (b : V ⟶ Y) :
    (⟨P.obj U.scheme V.scheme⟩ : CorrespondenceObject D G) ⟶ ⟨P.obj X.scheme Y.scheme⟩ :=
  externalCycles E a b

variable (C : CorrespondenceProductModel D G P E)

include C in
/- If the external products of cycles define a bifunctor on the category of finite correspondences,
then they are compatible with composition. -/
private theorem externalHomOf_comp {U X X' V Y Y' : CorrespondenceObject D G} (a : U ⟶ X)
    (a' : X ⟶ X')
    (b : V ⟶ Y) (b' : Y ⟶ Y') :
    externalHomOf E (a ≫ a') (b ≫ b') = externalHomOf E a b ≫ externalHomOf E a' b' := by
  have h {U X V Y : CorrespondenceObject D G} (a : U ⟶ X) (b : V ⟶ Y) :
      externalHomOf E a b = eqToHom (C.objects_eq U V).symm ≫
        ((C.tensor.map a).app V ≫ (C.tensor.obj X).map b) ≫ eqToHom (C.objects_eq X Y) := by
    rw [Category.assoc]
    exact (C.maps_eq U X V Y a b).symm
  rw [h, h, h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Functor.map_comp, NatTrans.comp_app, NatTrans.naturality_assoc]

include C in
-- If the external products of cycles define a bifunctor on the category of finite correspondences,
-- then the external product of the graphs of two morphisms is the graph of their product.
public theorem externalHomOf_graph {U X V Y : SmoothScheme k} (f : U ⟶ X) (g : V ⟶ Y) :
    externalHomOf E ((graphFunctor D G).map f) ((graphFunctor D G).map g) =
      (graphFunctor D G).map (productMap P f g) :=
  externalCycles_graph E G C f g

include C in
private theorem externalHomOf_id_comp {W U V X : SmoothScheme k} (f : U ⟶ V)
    (z : (graphFunctor D G).obj V ⟶ (graphFunctor D G).obj X) :
    externalHomOf E (𝟙 ((graphFunctor D G).obj W)) ((graphFunctor D G).map f ≫ z) =
      (graphFunctor D G).map ((P.tensor.obj W).map f) ≫
        externalHomOf E (𝟙 ((graphFunctor D G).obj W)) z := by
  have h := externalHomOf_comp C (𝟙 ((graphFunctor D G).obj W)) (𝟙 ((graphFunctor D G).obj W))
    ((graphFunctor D G).map f) z
  rw [Category.comp_id] at h
  rw [h, ← productMap_id_left, ← externalHomOf_graph C, CategoryTheory.Functor.map_id]

include C in
/- Suppose that the external products of cycles define a bifunctor on the category of finite
correspondences, and let `X` be integral. Let `e` be a rational point of `W`, given by a scheme `O`
isomorphic to the base. The restriction of `id × z` to `e` is `z` followed by the inclusion of `X`
at `e`. -/
private theorem point_comp_externalHomOf {O V X W : SmoothScheme k} [IsIso O.scheme.hom]
    [IsIntegral X.scheme.left] (θ : V ⟶ O) (θ' : X ⟶ O) (e : O ⟶ W)
    (z : (graphFunctor D G).obj V ⟶ (graphFunctor D G).obj X) :
    (graphFunctor D G).map (productLift P (θ ≫ e) (𝟙 V)) ≫
        externalHomOf E (𝟙 ((graphFunctor D G).obj W)) z =
      z ≫ (graphFunctor D G).map (productLift P (θ' ≫ e) (𝟙 X)) := by
  have hpt {S : SmoothScheme k} (a b : S ⟶ O) : a = b := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono O.scheme.hom]
    exact (Over.w a).trans (Over.w b).symm
  have hlift {S : SmoothScheme k} (θ : S ⟶ O) : productLift P (θ ≫ e) (𝟙 S) =
      (pointProductIso (P := P) O S).hom ≫ productMap P e (𝟙 S) := by
    apply product_hom_ext P
    · rw [productLift_fst, Category.assoc, productMap_fst, ← Category.assoc]
      exact congrArg (· ≫ e) (hpt _ _)
    · rw [productLift_snd, Category.assoc, productMap_snd, Category.comp_id]
      exact (productLift_snd P _ _).symm
  have h₁ := composeCycles_pointProduct E G D O (V := V) (X := X) z
  have h₂ : externalHomOf E ((graphFunctor D G).map e) ((graphFunctor D G).map (𝟙 V)) ≫
      externalHomOf E (𝟙 ((graphFunctor D G).obj W)) z =
      externalHomOf E (𝟙 ((graphFunctor D G).obj O)) z ≫
        externalHomOf E ((graphFunctor D G).map e) ((graphFunctor D G).map (𝟙 X)) := by
    rw [← externalHomOf_comp C, ← externalHomOf_comp C]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  rw [hlift, hlift, Functor.map_comp, Functor.map_comp, Category.assoc,
    ← externalHomOf_graph C, h₂, ← externalHomOf_graph C, ← Category.assoc, ← Category.assoc]
  congr 1

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

end

/-! ## The results used in other modules -/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicFinitePowerCycles

variable {k : Type} [Field k]

-- Suppose `CorrespondenceLaws D G`, and let `X × X` be integral. Along a morphism `δ` to `U × U`
-- with equal coordinates, `w × z` is `z × w` followed by the exchange of the two factors of
-- `X × X`.
public theorem composeCycles_externalCycles_swap {P : SmoothProductSystem k} (E : ExternalSystem P)
    (D : CompositionSystem k) (G : GraphSystem k) [CorrespondenceLaws D G] {S U X : SmoothScheme k}
    [IsIntegral (P.obj X X).scheme.left] (δ : S ⟶ P.obj U U)
    (hδ : δ ≫ (P.geometry U U).fst = δ ≫ (P.geometry U U).snd) (τ : P.obj X X ⟶ P.obj X X)
    (h₁ : τ ≫ (P.geometry X X).fst = (P.geometry X X).snd)
    (h₂ : τ ≫ (P.geometry X X).snd = (P.geometry X X).fst) (z w : Cycles U X) :
    composeCycles D (graphCycle G δ) (externalCycles E w z) =
      composeCycles D (composeCycles D (graphCycle G δ) (externalCycles E z w))
        (graphCycle G τ) := by
  have hτ : τ = (productSwap P X X).hom := by
    apply product_hom_ext P
    · rw [h₁]; exact (productLift_fst P _ _).symm
    · rw [h₂]; exact (productLift_snd P _ _).symm
  have hδ' : δ ≫ (productSwap P U U).hom = δ := by
    apply product_hom_ext P
    · exact (Category.assoc _ _ _).trans ((congrArg (δ ≫ ·) (productLift_fst P _ _)).trans hδ.symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (δ ≫ ·) (productLift_snd P _ _)).trans hδ)
  conv_lhs => rw [← hδ', CorrespondenceLaws.graph_comp (D := D) (G := G)]
  rw [CorrespondenceLaws.assoc (D := D) (G := G), composeCycles_productSwap, hτ,
    CorrespondenceLaws.assoc (D := D) (G := G)]

-- Suppose that the external products of cycles define a bifunctor on the category of finite
-- correspondences, and let `X` be integral. A finite correspondence `c` from `W × X` to `Y` gives
-- maps `Φ V`, natural in `V`, from the finite correspondences `V ⟶ X` to those `W × V ⟶ Y`, such
-- that at a rational point `e` of `W` the cycle `Φ V z` is `z` followed by the restriction of `c`
-- to `e`.
public theorem exists_crossing {P : SmoothProductSystem k} {E : ExternalSystem P}
    {D : CompositionSystem k} {G : GraphSystem k} [CorrespondenceLaws D G]
    (C : CorrespondenceProductModel D G P E) {W X Y : SmoothScheme k} [IsIntegral X.scheme.left]
    (c : Cycles (P.obj W X) Y) :
    ∃ Φ : ∀ V : SmoothScheme k, Cycles V X →+ Cycles (P.obj W V) Y,
      (∀ {V V' : SmoothScheme k} (f : V' ⟶ V) (z : Cycles V X),
        Φ V' (composeCycles D (graphCycle G f) z) =
          composeCycles D (graphCycle G ((P.tensor.obj W).map f)) (Φ V z)) ∧
      ∀ {O V : SmoothScheme k} [IsIso O.scheme.hom] (e : O ⟶ W) (θ : V ⟶ O) (θ' : X ⟶ O)
        (p : V ⟶ P.obj W V) (p' : X ⟶ P.obj W X), p ≫ (P.geometry W V).fst = θ ≫ e →
        p ≫ (P.geometry W V).snd = 𝟙 V → p' ≫ (P.geometry W X).fst = θ' ≫ e →
        p' ≫ (P.geometry W X).snd = 𝟙 X → ∀ z : Cycles V X,
          composeCycles D (graphCycle G p) (Φ V z) =
            composeCycles D z (composeCycles D (graphCycle G p') c) := by
  refine ⟨fun V => AddMonoidHom.mk' (fun z => composeCycles D
    (externalCycles E (graphCycle G (𝟙 W)) z) c) fun z z' => ?_, fun {V V'} f z => ?_,
      fun {O V} _ e θ θ' p p' h₁ h₂ h₃ h₄ z => ?_⟩
  · rw [externalCycles_add_right, CorrespondenceLaws.add_left (D := D) (G := G)]
  · have h := externalHomOf_id_comp C (W := W) f z
    refine (congrArg (fun a : Cycles (P.obj W V') (P.obj W X) => composeCycles D a c) ?_).trans
      (CorrespondenceLaws.assoc (D := D) (G := G) _ _ _ _ _ _ _)
    exact h
  · have hp : p = productLift P (θ ≫ e) (𝟙 V) := by
      apply product_hom_ext P
      · rw [h₁, productLift_fst]
      · rw [h₂, productLift_snd]
    have hp' : p' = productLift P (θ' ≫ e) (𝟙 X) := by
      apply product_hom_ext P
      · rw [h₃, productLift_fst]
      · rw [h₄, productLift_snd]
    have h := point_comp_externalHomOf C (W := W) θ θ' e z
    rw [hp, hp']
    refine (CorrespondenceLaws.assoc (D := D) (G := G) _ _ _ _ _ _ _).symm.trans ?_
    refine (congrArg (fun a : Cycles V (P.obj W X) => composeCycles D a c) h).trans ?_
    exact CorrespondenceLaws.assoc (D := D) (G := G) _ _ _ _ _ _ _

end MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal
