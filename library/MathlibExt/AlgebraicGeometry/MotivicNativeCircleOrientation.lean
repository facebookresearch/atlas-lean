/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerSuspensions
import Mathlib.CategoryTheory.SingleObj
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The ordered edge of the motivic simplicial circle

The nerve of the one-object category of the additive group of integers gives a cocycle on
`Δ[1]/∂Δ[1]`: the interval classifies the arrow `1`, and its two endpoints coincide. Composition
in the nerve gives the triangle identity, and every degenerate edge has value zero.

The coefficient of this cocycle is the graph of the structural map to the weight-zero torus.
To check that these coefficients restrict, it suffices to restrict the coefficient over the
terminal scheme. The zeroth algebraic simplex is a point: exterior product with its identity graph
carries each component of a structural graph to the corresponding component, with multiplicity one.
Sheafification and the projection onto Moore chains then preserve the ordered-edge evaluation.

Sources: V. Voevodsky, *Reduced power operations in motivic cohomology*, §2,
https://doi.org/10.1007/s10240-003-0009-z (simplicial suspension); the ordered-edge normalization
in `MotivicPowerSuspensions.CircleCycleOrientation` is verified here on the representing cycles.
-/

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels MotivicRealizationComparisons MotivicPowerSuspensions
open scoped Simplicial

private abbrev IntegerCategory := SingleObj (Multiplicative ℤ)

private abbrev unitArrow : (nerve IntegerCategory) _⦋1⦌ :=
  let star := SingleObj.star (Multiplicative ℤ)
  ComposableArrows.mk₁ (show star ⟶ star from Multiplicative.ofAdd 1)

private def circleCharacter : SSet.S1 ⟶ nerve IntegerCategory :=
  MathlibExt.SpectraSource.SSet.S1.desc (SSet.yonedaEquiv.symm unitArrow) (by
    simp only [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    apply congrArg SSet.yonedaEquiv.symm
    exact ComposableArrows.ext₀ (Subsingleton.elim _ _))

private def arrowNumber (a : ComposableArrows IntegerCategory 1) : ℤ :=
  Multiplicative.toAdd (a.map' 0 1)

private def edgeNumber (x : SSet.S1 _⦋1⦌) : ℤ :=
  arrowNumber (circleCharacter.app _ x)

private lemma edgeNumber_ordered :
    edgeNumber (SSet.yonedaEquiv MathlibExt.SpectraSource.SSet.S1.quotient) = 1 := by
  have eq : circleCharacter.app _ (SSet.yonedaEquiv MathlibExt.SpectraSource.SSet.S1.quotient) =
      unitArrow := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (MathlibExt.SpectraSource.SSet.S1.quotient_desc _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply unitArrow)
  exact congrArg arrowNumber eq

private lemma edgeNumber_degenerate (v : SSet.S1 _⦋0⦌) :
    edgeNumber (SSet.S1.σ 0 v) = 0 := by
  rw [edgeNumber, SSet.σ_naturality_apply]
  let y : ComposableArrows IntegerCategory 0 := circleCharacter.app _ v
  exact congrArg Multiplicative.toAdd (y.map'_self 0)

private lemma edgeNumber_triangle (x : SSet.S1 _⦋2⦌) :
    edgeNumber (SSet.S1.δ 0 x) - edgeNumber (SSet.S1.δ 1 x) + edgeNumber (SSet.S1.δ 2 x) = 0 := by
  simp only [edgeNumber, SSet.δ_naturality_apply]
  let y : ComposableArrows IntegerCategory 2 := circleCharacter.app _ x
  change (y.map' 1 2).toAdd - (y.map' 0 2).toAdd + (y.map' 0 1).toAdd = 0
  rw [y.map'_comp 0 1 2]
  change (y.map' 1 2).toAdd - ((y.map' 1 2).toAdd + (y.map' 0 1).toAdd) + (y.map' 0 1).toAdd = 0
  abel

open MathlibExt.SpectraSource (ReducedFreeModule)
open MotivicCohomologyProducts MotivicCycleProducts MotivicTensorOperations

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k)

private abbrev rawGenerator (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (x : (X.right.obj U).obj n) :=
  (F.valueIso X n U PUnit.unit).inv (ReducedFreeModule.mk ℤ x)

private lemma rawGenerator_restrict (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V) (x : (X.right.obj U).obj n) :
    ((F.functor.obj X).obj n).map a (rawGenerator F X n U x) =
      rawGenerator F X n V (((X.right.map a).app n) x) := by
  let i := F.valueIso X n V PUnit.unit
  exact (i.hom_inv_id_apply _).symm.trans
    (congrArg (fun y ↦ i.inv y) (F.restriction_eq X n U V a PUnit.unit PUnit.unit rfl x))

private lemma rawGenerator_simplex (X : PointedSpaces (k := k)) {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (U : (SmoothScheme k)ᵒᵖ) (x : (X.right.obj U).obj n) :
    ((F.functor.obj X).map a).app U (rawGenerator F X n U x) =
      rawGenerator F X m U ((X.right.obj U).map a x) := by
  let i := F.valueIso X m U PUnit.unit
  exact (i.hom_inv_id_apply _).symm.trans
    (congrArg (fun y ↦ i.inv y) (F.simplex_eq X n m a U PUnit.unit PUnit.unit rfl x))

private lemma rawGenerator_ext (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) {Y : ModuleCat.{1} ℤ}
    {f g : ((F.functor.obj X).obj n).obj U ⟶ Y}
    (h : ∀ x, f (rawGenerator F X n U x) = g (rawGenerator F X n U x)) : f = g := by
  apply (cancel_epi (F.valueIso X n U PUnit.unit).inv).mp
  exact ModuleCat.hom_ext (ReducedFreeModule.linearMap_ext h)

private abbrev circleObj := simplicialCircle (k := k)

private def edgeFunctionalAt (Y : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (s : Y.obj.obj U) : ((F.functor.obj circleObj).obj (op ⦋1⦌)).obj U ⟶ Y.obj.obj U :=
  (F.valueIso circleObj (op ⦋1⦌) U PUnit.unit).hom ≫ ModuleCat.ofHom
    (ReducedFreeModule.lift ℤ (fun x ↦ edgeNumber x.down • s) (by
      have h : edgeNumber (((circleObj (k := k)).hom.app U).app (op ⦋1⦌) PUnit.unit).down = 0 := by
        change edgeNumber (SSet.S1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _) = 0
        rw [← SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]
        exact edgeNumber_degenerate _
      rw [h, zero_smul]))

private lemma edgeFunctionalAt_gen (Y : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ)
    (s : Y.obj.obj U) (x : (circleObj.right.obj U).obj (op ⦋1⦌)) :
    edgeFunctionalAt F Y U s (rawGenerator F circleObj (op ⦋1⦌) U x) = edgeNumber x.down • s := by
  simp [edgeFunctionalAt, rawGenerator, ReducedFreeModule.lift_mk]

private def edgeFunctional (Y : NisModules (k := k)) (s : ∀ U, Y.obj.obj U)
    (hs : ∀ {U V} (a : U ⟶ V), Y.obj.map a (s U) = s V) :
    (F.functor.obj circleObj).obj (op ⦋1⦌) ⟶ Y.obj where
  app U := edgeFunctionalAt F Y U (s U)
  naturality U V a := by
    apply rawGenerator_ext F circleObj (op ⦋1⦌) U
    intro x
    simp only [ModuleCat.comp_apply, rawGenerator_restrict, edgeFunctionalAt_gen]
    change edgeNumber x.down • s V = (Y.obj.map a) (edgeNumber x.down • s U)
    rw [map_zsmul, hs]

private def sheafEdgeFunctional (Y : NisModules (k := k)) (s : ∀ U, Y.obj.obj U)
    (hs : ∀ {U V} (a : U ⟶ V), Y.obj.map a (s U) = s V) :
    ((reducedSimplicialFunctor F).obj circleObj).obj (op ⦋1⦌) ⟶ Y :=
  ((sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).homEquiv _ Y).symm
    (edgeFunctional F Y s hs)

private lemma sheafEdgeFunctional_gen (Y : NisModules (k := k)) (s : ∀ U, Y.obj.obj U)
    (hs : ∀ {U V} (a : U ⟶ V), Y.obj.map a (s U) = s V)
    (U : (SmoothScheme k)ᵒᵖ) (x : (circleObj.right.obj U).obj (op ⦋1⦌)) :
    (sheafEdgeFunctional F Y s hs).hom.app U
      (reducedGenerator F circleObj (op ⦋1⦌) U PUnit.unit x) = edgeNumber x.down • s U := by
  let adj := sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  have h := (adj.homEquiv _ Y).apply_symm_apply (edgeFunctional F Y s hs)
  exact (congrArg (fun f ↦ f.app U (rawGenerator F circleObj (op ⦋1⦌) U x)) h).trans
    (edgeFunctionalAt_gen F Y U (s U) x)

/-- Two maps from a term of a reduced free sheaf are equal if they agree on the generators. -/
public lemma sheafGenerator_ext (X : PointedSpaces (k := k)) (n : SimplexCategoryᵒᵖ)
    (Y : NisModules (k := k)) {f g : ((reducedSimplicialFunctor F).obj X).obj n ⟶ Y}
    (h : ∀ U x, f.hom.app U (reducedGenerator F X n U PUnit.unit x) =
      g.hom.app U (reducedGenerator F X n U PUnit.unit x)) : f = g := by
  let adj := sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  apply (adj.homEquiv ((F.functor.obj X).obj n) Y).injective
  apply NatTrans.ext
  funext U
  exact rawGenerator_ext F X n U (h U)

private lemma sheafGenerator_simplex (X : PointedSpaces (k := k)) {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (U : (SmoothScheme k)ᵒᵖ) (x : (X.right.obj U).obj n) :
    (((reducedSimplicialFunctor F).obj X).map a).hom.app U
        (reducedGenerator F X n U PUnit.unit x) =
      reducedGenerator F X m U PUnit.unit ((X.right.obj U).map a x) := by
  let adj := sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  let η := (adj.unit.app ((F.functor.obj X).obj m)).app U
  calc
    _ = η (((F.functor.obj X).map a).app U (rawGenerator F X n U x)) :=
      congrArg (fun f ↦ f.app U (rawGenerator F X n U x))
        (adj.unit.naturality ((F.functor.obj X).map a)).symm
    _ = _ := congrArg η (rawGenerator_simplex F X a U x)

private lemma sheafEdgeFunctional_boundary (Y : NisModules (k := k)) (s : ∀ U, Y.obj.obj U)
    (hs : ∀ {U V} (a : U ⟶ V), Y.obj.map a (s U) = s V) :
    (alternatingChains ((reducedSimplicialFunctor F).obj circleObj)).d 2 1 ≫
        sheafEdgeFunctional F Y s hs = 0 := by
  let X := (reducedSimplicialFunctor F).obj (circleObj (k := k))
  let z := sheafEdgeFunctional F Y s hs
  have face (i : Fin 3) (U : (SmoothScheme k)ᵒᵖ) (x : (circleObj.right.obj U).obj (op ⦋2⦌)) :
      (X.δ i ≫ z).hom.app U (reducedGenerator F circleObj (op ⦋2⦌) U PUnit.unit x) =
        edgeNumber (SSet.S1.δ i x.down) • s U := by
    change z.hom.app U (((X.map (SimplexCategory.δ i).op).hom.app U) _) = _
    rw [sheafGenerator_simplex, sheafEdgeFunctional_gen]
    rfl
  have d : (alternatingChains X).d 2 1 = X.δ 0 - X.δ 1 + X.δ 2 := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    simp [AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_succ, sub_eq_add_neg,
      add_assoc]
  change (alternatingChains X).d 2 1 ≫ z = 0
  rw [d, Preadditive.add_comp, Preadditive.sub_comp]
  apply sheafGenerator_ext F circleObj (op ⦋2⦌) Y
  intro U x
  change (X.δ 0 ≫ z).hom.app U _ - (X.δ 1 ≫ z).hom.app U _ + (X.δ 2 ≫ z).hom.app U _ = 0
  rw [face, face, face]
  have act (v : Y.obj.obj U) (y : SSet.S1 _⦋2⦌) :
      edgeNumber (SSet.S1.δ 0 y) • v - edgeNumber (SSet.S1.δ 1 y) • v +
        edgeNumber (SSet.S1.δ 2 y) • v = 0 := by
    rw [sub_eq_add_neg, ← sub_zsmul, ← add_zsmul, edgeNumber_triangle, zero_zsmul]
  exact act (s U) x.down

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀))

private lemma sheafEdgeFunctional_normalized (Y : NisModules (k := k)) (s : ∀ U, Y.obj.obj U)
    (hs : ∀ {U V} (a : U ⟶ V), Y.obj.map a (s U) = s V) :
    let X := (reducedSimplicialFunctor F).obj (circleObj (k := k))
    let z := sheafEdgeFunctional F Y s hs
    (mooreProjection X).f 1 ≫ (mooreInclusion X).f 1 ≫ z = z := by
  intro X z
  have hdeg : AlgebraicTopology.DoldKan.DegeneraciesVanish (X := X) (n := 1) z := by
    apply (AlgebraicTopology.DoldKan.degeneraciesVanish_succ_iff _).2
    intro i
    obtain rfl : i = 0 := Fin.ext (by omega)
    apply sheafGenerator_ext F circleObj (op ⦋0⦌) Y
    intro U x
    change z.hom.app U (((X.map (SimplexCategory.σ 0).op).hom.app U) _) = 0
    rw [sheafGenerator_simplex, sheafEdgeFunctional_gen]
    change edgeNumber (SSet.S1.σ 0 x.down) • s U = 0
    rw [edgeNumber_degenerate, zero_smul]
  have hq := (AlgebraicTopology.DoldKan.degeneraciesVanish_iff_QInfty_f_comp _).mp hdeg
  have hp := congrArg (· ≫ z) (AlgebraicTopology.DoldKan.PInfty_f_add_QInfty_f (X := X) 1)
  simp only [Preadditive.add_comp, hq, add_zero, Category.id_comp] at hp
  have hπ : mooreProjection X ≫ mooreInclusion X = AlgebraicTopology.DoldKan.PInfty := by
    simp only [mooreProjection, mooreInclusion, Category.assoc, Iso.inv_hom_id_assoc,
      Idempotents.DoldKan.PInftyToN_app_comp_inclusionN_app]
  rw [← Category.assoc, ← HomologicalComplex.comp_f, hπ]
  exact hp

private abbrev targetIso (L : ChainComplex (NisModules (k := k)) ℕ) :
    ((L.extend negativeEmbedding)⟦(1 : ℤ)⟧).X (-1) ≅ L.X 0 :=
  CochainComplex.shiftFunctorObjXIso _ 1 (-1) 0 (by decide) ≪≫
    L.extendXIso negativeEmbedding (i := 0) (i' := 0) (by decide)

private def supportedMap (K L : ChainComplex (NisModules (k := k)) ℕ)
    (φ : K.X 1 ⟶ L.X 0) (h : K.d 2 1 ≫ φ = 0) :
    K.extend negativeEmbedding ⟶ (L.extend negativeEmbedding)⟦(1 : ℤ)⟧ :=
  HomologicalComplex.mkHomToSingle
    ((K.extendXIso negativeEmbedding (i := 1) (i' := -1) (by decide)).hom ≫ φ) (by
      intro j hj
      have e : j + 1 = -1 := hj
      obtain rfl : j = -2 := by omega
      rw [K.extend_d_eq negativeEmbedding (i := 2) (j := 1) (by decide) (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, h, Limits.comp_zero]) ≫
    HomologicalComplex.mkHomFromSingle (targetIso L).inv (by
      intro j hj
      have e : (-1 : ℤ) + 1 = j := hj
      obtain rfl : j = 0 := by omega
      exact (L.isZero_extend_X negativeEmbedding (0 + 1) (by
        intro i
        change 0 - (i : ℤ) ≠ 0 + 1
        omega)).eq_of_tgt _ _)

private lemma supportedMap_atEdge (K L : ChainComplex (NisModules (k := k)) ℕ)
    (φ : K.X 1 ⟶ L.X 0) (h : K.d 2 1 ≫ φ = 0) :
    (supportedMap K L φ h).f (-1) ≫ (targetIso L).hom =
      (K.extendXIso negativeEmbedding (i := 1) (i' := -1) (by decide)).hom ≫ φ := by
  simp only [supportedMap, HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id]

section PointGraphs

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

open _root_.AlgebraicGeometry TopologicalSpace

@[instance_reducible]
private def uniqueComponent (Z : Type*) [TopologicalSpace Z] [IrreducibleSpace Z] :
    Unique (irreducibleComponents Z) := by
  rw [irreducibleComponents_eq_singleton]
  infer_instance

private lemma component_univ (Z : Type*) [TopologicalSpace Z] [IrreducibleSpace Z]
    (z : irreducibleComponents Z) : z.val = Set.univ := by
  simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using z.property

private theorem genericLength (Z : Scheme.{0}) [IsIntegral Z] (z : irreducibleComponents Z) :
    Module.length (Z.presheaf.stalk z.2.1.genericPoint)
      (Z.presheaf.stalk z.2.1.genericPoint) = 1 := by
  let _ := (isField_stalk_of_closure_mem_irreducibleComponents Z z.2.1.genericPoint
    (genericPoints.ofComponent z).property).toField
  exact Module.length_eq_one _ _

private theorem pointGenerator_isIso (X : SmoothScheme k) [IsIso X.scheme.hom]
    (g : Generator X X) : IsIso (generatorBase g) := by
  let π := pullback.fst X.scheme.hom X.scheme.hom
  let q : productScheme X X ⟶ Spec (.of k) := π ≫ X.scheme.hom
  have : IsIso q := by dsimp [q, π]; infer_instance
  let : Subsingleton (productScheme X X) := q.homeomorph.injective.subsingleton
  let : IsReduced (productScheme X X) := isReduced_of_isOpenImmersion q
  have : Surjective g.presentation.inclusion :=
    ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ y⟩⟩
  have : IsIso g.presentation.inclusion :=
    isIso_of_isClosedImmersion_of_surjective g.presentation.inclusion
  dsimp only [generatorBase]
  infer_instance

private theorem product_snd_isIso (P : SmoothProductSystem k) (X U : SmoothScheme k)
    [IsIso X.scheme.hom] : IsIso (P.geometry X U).snd.left := by
  change IsIso ((P.geometry X U).iso.hom ≫ pullback.snd X.scheme.hom U.scheme.hom)
  infer_instance

private theorem point_product_isIso (P : SmoothProductSystem k) (X W : SmoothScheme k)
    [IsIso X.scheme.hom] [IsIso W.scheme.hom] : IsIso (P.obj X W).scheme.hom := by
  change IsIso (((P.tensor.obj X).obj W).scheme.hom)
  rw [← (P.geometry X W).base_eq]
  infer_instance

private def componentLift {Z W : Scheme.{0}} (p : Z ⟶ W) [IsIso p] :
    irreducibleComponents W ≃ irreducibleComponents Z :=
  (irreducibleComponentsEquivOfIsPreirreducibleFiber p p.continuous p.homeomorph.isOpenMap
    (fun w ↦ ((Set.subsingleton_singleton : ({w} : Set W).Subsingleton).preimage
      p.homeomorph.injective).isPreirreducible) p.homeomorph.surjective).toEquiv

private lemma graph_support_source {U W : SmoothScheme k} [IsIso W.scheme.hom]
    (G : GraphSystem k) (f : U ⟶ W) (z : irreducibleComponents U.scheme.left) :
    (pullback.fst U.scheme.hom W.scheme.hom) ''
      ((G.geometry U W f).image z).support.1 = z.val := by
  let p := pullback.fst U.scheme.hom W.scheme.hom
  have e : p (graphMap f z.2.1.genericPoint) = z.2.1.genericPoint := by
    exact congrArg (fun a : U.scheme.left ⟶ U.scheme.left ↦ a z.2.1.genericPoint)
      (pullback.lift_fst (𝟙 U.scheme.left) f.left _)
  have hi := congrArg (fun t : Set (productScheme U W) ↦ p.homeomorph '' t)
    ((G.geometry U W f).image_eq z)
  refine hi.trans ?_
  rw [Homeomorph.image_closure, Set.image_singleton]
  change closure {p (graphMap f z.2.1.genericPoint)} = _
  rw [e]
  exact genericPoints.isGenericPoint_ofComponent z

private lemma external_graph_atom (P : SmoothProductSystem k) (G : GraphSystem k)
    (X U W : SmoothScheme k) [IsIso X.scheme.hom] [IsIso W.scheme.hom]
    (g : Generator X X) (f : U ⟶ W) (z : irreducibleComponents U.scheme.left)
    (D : ExternalGeometry P g ((G.geometry U W f).image z)) :
    let p := (P.geometry X U).snd.left
    let : IsIso p := product_snd_isIso P X U
    D.cycle = generatorCycle ((G.geometry _ _ ((P.tensor.obj X).map f)).image
      (componentLift p z)) := by
  classical
  let h := (G.geometry U W f).image z
  let S := externalScheme g h
  let v := pullback.snd (generatorBase g) (generatorBase h)
  let : IsIso (generatorBase g) := pointGenerator_isIso X g
  have : IsIso v := by dsimp [v]; infer_instance
  let : IsIntegral S := IsIntegral.of_isIso (inv v)
  let := uniqueComponent S
  let c : irreducibleComponents S := default
  let p := (P.geometry X U).snd.left
  have : IsIso p := product_snd_isIso P X U
  let : IsIso (P.obj X W).scheme.hom := point_product_isIso P X W
  let q := pullback.fst (P.obj X U).scheme.hom (P.obj X W).scheme.hom
  let r := q ≫ p
  have : IsIso r := by dsimp only [r, q, p]; infer_instance
  have hrange : (D.image c).support.1 = Set.range D.projection.map := by
    refine (D.image_eq c).trans ?_
    have hgen : IsGenericPoint c.2.1.genericPoint (Set.univ : Set S) := by
      exact (IsIrreducible.closure_genericPoint c.2.1
        (isClosed_of_mem_irreducibleComponents _ c.2)).trans (component_univ S c)
    calc
      _ = closure (D.projection.map '' (Set.univ : Set S)) :=
        (hgen.image D.projection.map.continuous).def
      _ = closure (Set.range D.projection.map) := congrArg closure Set.image_univ
      _ = _ := D.projection.map.isClosedEmbedding.isClosed_range.closure_eq
  have hsrc : r '' (D.image c).support.1 = z.1 := by
    rw [hrange, ← Set.range_comp]
    change Set.range (D.projection.map ≫ r) = _
    rw [show D.projection.map ≫ r = v ≫ h.presentation.inclusion ≫ pullback.fst
      U.scheme.hom W.scheme.hom from D.projection.secondSource]
    calc
      _ = (pullback.fst U.scheme.hom W.scheme.hom) ''
          (h.presentation.inclusion '' Set.range v) := by
        rw [Set.image_image, ← Set.range_comp]; rfl
      _ = _ := by
        have hv : Set.range v = Set.univ := v.homeomorph.surjective.range_eq
        rw [hv, Set.image_univ, h.presentation.support_eq]
        exact graph_support_source G f z
  let y := (G.geometry _ _ ((P.tensor.obj X).map f)).image (componentLift p z)
  have hy : r '' y.support.1 = z.1 := by
    change (p ∘ q) '' _ = _
    rw [Set.image_comp]
    exact (congrArg (fun t ↦ p '' t) (graph_support_source (U := P.obj X U) (W := P.obj X W)
      G ((P.tensor.obj X).map f) (componentLift p z))).trans
        (Set.image_preimage_eq _ p.homeomorph.surjective)
  have heq : D.image c = y := by
    have eqs := (Set.image_injective.mpr r.homeomorph.injective) (hsrc.trans hy.symm)
    cases hh : D.image c with | mk a ha =>
      cases hy' : y with | mk b hb =>
        rw [hh, hy'] at eqs
        congr 1
        exact SetLike.coe_injective eqs
  change D.cycle = generatorCycle y
  simp only [ExternalGeometry.cycle, Fintype.sum_unique, genericLength, ENat.toNat_one,
    Nat.cast_one, one_smul]
  exact congrArg generatorCycle heq

private lemma external_graph_unit (P : SmoothProductSystem k) (E : ExternalSystem P)
    (G : GraphSystem k) (X U W : SmoothScheme k) [IsIso X.scheme.hom] [IsIso W.scheme.hom]
    (f : U ⟶ W) : externalCycles E (graphCycle G (𝟙 X)) (graphCycle G f) =
      graphCycle G ((P.tensor.obj X).map f) := by
  classical
  let : IsIntegral X.scheme.left := IsIntegral.of_isIso (inv X.scheme.hom)
  let := uniqueComponent X.scheme.left
  let g := (G.geometry X X (𝟙 X)).image default
  have h₁ : graphCycle G (𝟙 X) = generatorCycle g := by
    simp only [graphCycle, GraphGeometry.cycle, Fintype.sum_unique, g]
  let p := (P.geometry X U).snd.left
  let : IsIso p := product_snd_isIso P X U
  let := U.noetherian
  let := ((P.tensor.obj X).obj U).noetherian
  let : Finite (irreducibleComponents U.scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (irreducibleComponents ((P.tensor.obj X).obj U).scheme.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (irreducibleComponents U.scheme.left)
  let := Fintype.ofFinite (irreducibleComponents ((P.tensor.obj X).obj U).scheme.left)
  rw [h₁]
  unfold externalCycles
  rw [generatorCycle, Finsupp.sum_single_index (by simp)]
  simp only [one_mul]
  unfold graphCycle GraphGeometry.cycle
  let add (h : Generator U W) (m : ℤ) := m • (E.geometry X X U W g h).cycle
  have hz (h : Generator U W) : add h 0 = 0 := zero_smul _ _
  have ha (h : Generator U W) (i j : ℤ) : add h (i + j) = add h i + add h j := add_zsmul _ _ _
  rw [← Finsupp.sum_finsetSum_index (h := add) hz ha]
  apply Fintype.sum_equiv (componentLift p) _ _
  intro z
  rw [generatorCycle, Finsupp.sum_single_index (hz _)]
  simp only [add, one_smul]
  exact external_graph_atom P G X U W g f z _

end PointGraphs

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  [CorrespondenceAdditivity D₀ G₀] in
private theorem graphTensorTerminal {X V W : SmoothScheme k}
    [IsIso X.scheme.hom] [IsIso W.scheme.hom] (f : V ⟶ W) :
    (C.tensor.obj ⟨X⟩).map ((graphFunctor D₀ G₀).map f) ≫ eqToHom (C.objects_eq ⟨X⟩ ⟨W⟩) =
      eqToHom (C.objects_eq ⟨X⟩ ⟨V⟩) ≫ (graphFunctor D₀ G₀).map ((P.tensor.obj X).map f) := by
  apply (cancel_epi (eqToHom (C.objects_eq ⟨X⟩ ⟨V⟩).symm)).mp
  have h := C.maps_eq ⟨X⟩ ⟨X⟩ ⟨V⟩ ⟨W⟩ (𝟙 _) ((graphFunctor D₀ G₀).map f)
  have hid : (C.tensor.map (𝟙 (⟨X⟩ : CorrespondenceObject D₀ G₀))).app ⟨V⟩ = 𝟙 _ :=
    congrArg (fun b ↦ b.app ⟨V⟩) (C.tensor.map_id ⟨X⟩)
  rw [hid, Category.id_comp] at h
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact h.trans (external_graph_unit P E G₀ X V W f)

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
private lemma torusClass_precompose {X Y : SmoothScheme k}
    (a : (⟨X⟩ : CorrespondenceObject D₀ G₀) ⟶ ⟨Y⟩) (z : Cycles Y (A.torus 0)) :
    (T.reduced 0).object.obj.map a.op (torusClass T 0 Y z) =
      torusClass T 0 X (composeCycles D₀ a z) := by
  let H := R₀.model ⟨A.torus 0⟩
  let n := (eqToHom (R₀.object_eq ⟨A.torus 0⟩)).hom ≫
    torusProjection (D := D₀) (G := G₀) (P := P) (A := A) (R := R₀) 0 ≫ (T.reduced 0).iso.inv
  let i := H.valueIso ⟨X⟩
  let b := (H.valueIso ⟨Y⟩).inv (ULift.up z)
  have hb : H.object.obj.map a.op b = i.inv (ULift.up (composeCycles D₀ a z)) :=
    (i.hom_inv_id_apply _).symm.trans (congrArg (fun y ↦ i.inv y) (H.action_eq _ _ a z))
  exact (n.naturality_apply a.op b).symm.trans (congrArg (fun w ↦ n.app (op ⟨X⟩) w) hb)

private abbrev pointCycle (U : (SmoothScheme k)ᵒᵖ) :=
  singularClass (S := S₀) T 0 (op ⦋0⦌) U.unop
    (graphCycle G₀ (MotivicFinitePowerCycles.unitMap P
      (P.obj (A.simplex.obj ⦋0⦌) U.unop) ≫ A.torusUnit.inv))

private def orientationOfNaturalPoint
    (hs : ∀ {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V),
      ((torusChains (S := S₀) T 0).X 0).obj.map a (pointCycle (S₀ := S₀) T U) =
        pointCycle (S₀ := S₀) T V) : CircleCycleOrientation (S₀ := S₀) T F := by
  let X := (reducedSimplicialFunctor F).obj (circleObj (k := k))
  let K := (AlgebraicTopology.normalizedMooreComplex _).obj X
  let L := torusChains (S := S₀) T 0
  let z := sheafEdgeFunctional F (L.X 0) (pointCycle (S₀ := S₀) T) hs
  let φ := (mooreInclusion X).f 1 ≫ z
  have hc : K.d 2 1 ≫ φ = 0 := by
    dsimp only [φ]
    rw [← Category.assoc, ← (mooreInclusion X).comm 2 1, Category.assoc,
      sheafEdgeFunctional_boundary, Limits.comp_zero]
  let m := supportedMap K L φ hc
  refine ⟨m, ?_⟩
  intro U t
  cases t
  let e := K.extendXIso negativeEmbedding (i := 1) (i' := -1) (by decide)
  have hev : (mooreProjection X).f 1 ≫ e.inv ≫ m.f (-1) ≫ (targetIso L).hom = z := by
    rw [supportedMap_atEdge, Iso.inv_hom_id_assoc]
    exact sheafEdgeFunctional_normalized F (L.X 0) (pointCycle (S₀ := S₀) T) hs
  let g := reducedGenerator F circleObj (op ⦋1⦌) U PUnit.unit (circleEdge U)
  calc
    _ = z.hom.app U g := congrArg (fun a ↦ a.hom.app U g) hev
    _ = _ := by
      rw [sheafEdgeFunctional_gen]
      change edgeNumber (SSet.yonedaEquiv MathlibExt.SpectraSource.SSet.S1.quotient) • _ = _
      rw [edgeNumber_ordered, one_smul]

private theorem pointCycle_natural_of_terminal (h : ∀ U : SmoothScheme k,
      ((torusChains (S := S₀) T 0).X 0).obj.map (MotivicFinitePowerCycles.unitMap P U).op
        (pointCycle (S₀ := S₀) T (op P.unit)) = pointCycle (S₀ := S₀) T (op U))
    {U V : (SmoothScheme k)ᵒᵖ} (a : U ⟶ V) :
    ((torusChains (S := S₀) T 0).X 0).obj.map a (pointCycle (S₀ := S₀) T U) =
      pointCycle (S₀ := S₀) T V := by
  let u := MotivicFinitePowerCycles.unitMap P
  have hu : a.unop ≫ u U.unop = u V.unop := by
    apply Over.OverMorphism.ext
    change a.unop.left ≫ (U.unop.scheme.hom ≫ P.unitIso.inv) = V.unop.scheme.hom ≫ P.unitIso.inv
    rw [← Category.assoc, Over.w]
  have hop : (u U.unop).op ≫ a = (u V.unop).op := congrArg Quiver.Hom.op hu
  calc
    _ = ((torusChains (S := S₀) T 0).X 0).obj.map a
        (((torusChains (S := S₀) T 0).X 0).obj.map (u U.unop).op
          (pointCycle (S₀ := S₀) T (op P.unit))) := congrArg _ (h U.unop).symm
    _ = _ := by rw [← Functor.map_comp_apply, hop]; exact h V.unop

private lemma pointCycle_terminal (U : SmoothScheme k) :
    ((torusChains (S := S₀) T 0).X 0).obj.map (MotivicFinitePowerCycles.unitMap P U).op
      (pointCycle (S₀ := S₀) T (op P.unit)) = pointCycle (S₀ := S₀) T (op U) := by
  let X := A.simplex.obj ⦋0⦌
  let W := P.unit
  have : IsIso W.scheme.hom := by change IsIso P.unit.scheme.hom; rw [P.unit_base]; infer_instance
  have : IsIso A.simplexUnit.hom.left :=
    inferInstanceAs (IsIso (schemeFunctor.mapIso A.simplexUnit).hom)
  have : IsIso X.scheme.hom := by
    change IsIso (A.simplex.obj ⦋0⦌).scheme.hom
    rw [← Over.w A.simplexUnit.hom]
    infer_instance
  let u := MotivicFinitePowerCycles.unitMap P
  let f := u U
  let g := (P.tensor.obj X).map f
  let π (V : SmoothScheme k) := u (P.obj X V) ≫ A.torusUnit.inv
  have hg : g ≫ π W = π U := by
    have h : g ≫ u (P.obj X W) = u (P.obj X U) := by
      apply Over.OverMorphism.ext
      exact (Category.assoc g.left _ _).symm.trans (congrArg (· ≫ P.unitIso.inv) (Over.w g))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.torusUnit.inv) h)
  let R := (T.reduced 0).object.obj
  let e (V : SmoothScheme k) := eqToHom (C.objects_eq ⟨X⟩ ⟨V⟩)
  let b (V : SmoothScheme k) := R.map (e V).op (torusClass T 0 (P.obj X V) (graphCycle G₀ (π V)))
  let a := (graphFunctor D₀ G₀).map f
  let m := (C.tensor.obj ⟨X⟩).map a
  have hm : m ≫ e W = e U ≫ (graphFunctor D₀ G₀).map g := graphTensorTerminal (C := C) f
  have hb : R.map m.op (b W) = b U := by
    dsimp only [b]
    let w := torusClass T 0 (P.obj X W) (graphCycle G₀ (π W))
    refine (R.map_comp_apply (e W).op m.op w).symm.trans ?_
    refine (congrArg (fun j ↦ R.map (Quiver.Hom.op j) w) hm).trans ?_
    refine (R.map_comp_apply ((graphFunctor D₀ G₀).map g).op (e U).op w).trans ?_
    apply congrArg (fun x ↦ R.map (e U).op x)
    refine (torusClass_precompose T ((graphFunctor D₀ G₀).map g) _).trans ?_
    apply congrArg (torusClass T 0 (P.obj X U))
    exact ((graphFunctor D₀ G₀).map_comp g (π W)).symm.trans (congrArg _ hg)
  let n := ((T.singular 0).degreeIso (op ⦋0⦌)).inv ≫
    (S₀.adjunction.unit.app ((T.singular 0).object.obj (op ⦋0⦌))).hom
  exact (n.naturality_apply a.op (b W)).symm.trans (congrArg (fun w ↦ n.app (op ⟨U⟩) w) hb)

end WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

namespace WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

open CategoryTheory MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels ReducedMotivicCohomologyModels
open MotivicPowerSuspensions

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀))
  (F : ReducedFreeNisSystem k)

/-- The actual circle orientation has its original ordered edge, not an arbitrary sign. -/
public def nativeCircleOrientation : CircleCycleOrientation (S₀ := S₀) T F :=
  orientationOfNaturalPoint F T (pointCycle_natural_of_terminal T (pointCycle_terminal T))

end WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted
