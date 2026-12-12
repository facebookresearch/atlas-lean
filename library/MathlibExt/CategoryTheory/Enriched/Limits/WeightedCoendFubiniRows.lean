/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendFubini
public import MathlibExt.CategoryTheory.Enriched.FunctorOpposite
public import MathlibExt.CategoryTheory.Enriched.ScalarTensor
public import Mathlib.CategoryTheory.Enriched.HomCongr

/-!
# Row presentations of a weighted coend over a tensor product

The B-row presentations retain the original coupled weight and diagram.
Their relation objects contain the entire B-Hom object. The mixed rows also
retain the A-Hom parameter, using its negative central tensor action.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Opposite Limits
open scoped MonoidalClosed

universe uV vV uA uB

namespace CategoryTheory.Enriched.weightedCoend.Fubini

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
  {A : Type uA} [EnrichedCategory V A]
  {B : Type uB} [EnrichedCategory V B]
  (W : EnrichedFunctor V (A × B)ᵒᵖ V) (F : EnrichedFunctor V (A × B) V)

/-- The actual enriched inclusion of the B-coordinate at a fixed A-object. -/
abbrev rowInclusion (a : A) : EnrichedFunctor V B (A × B) where
  obj b := (a, b)
  map b b' := stepB a b b'
  map_id b := stepB_id a b
  map_comp b b' b'' := stepB_comp a b b' b''

/-- Restrict the original coupled weight along the opposite of the actual row inclusion. -/
abbrev fiberWeight (a : A) : EnrichedFunctor V Bᵒᵖ V where
  obj b := W.obj (op (a, b.unop))
  map b b' := stepB a b'.unop b.unop ≫ W.map (op (a, b.unop)) (op (a, b'.unop))
  map_id b := (EnrichedFunctor.comp V
    (EnrichedFunctor.opposite (rowInclusion (B := B) a)) W).map_id b
  map_comp b b' b'' := (EnrichedFunctor.comp V
    (EnrichedFunctor.opposite (rowInclusion (B := B) a)) W).map_comp b b' b''

/-- Restrict the original diagram along the actual row inclusion. -/
abbrev fiberDiagram (a : A) : EnrichedFunctor V B V where
  obj b := F.obj (a, b)
  map b b' := stepB a b b' ≫ F.map (a, b) (a, b')
  map_id b := (EnrichedFunctor.comp V (rowInclusion (B := B) a) F).map_id b
  map_comp b b' b'' := (EnrichedFunctor.comp V (rowInclusion (B := B) a) F).map_comp b b' b''

@[simp]
theorem fiberWeight_obj (a : A) (b : Bᵒᵖ) :
    (fiberWeight W a).obj b = W.obj (op (a, b.unop)) := rfl

theorem fiberWeight_map (a : A) (b b' : Bᵒᵖ) :
    (fiberWeight W a).map b b' =
      stepB a b'.unop b.unop ≫ W.map (op (a, b.unop)) (op (a, b'.unop)) := rfl

@[simp]
theorem fiberDiagram_obj (a : A) (b : B) :
    (fiberDiagram F a).obj b = F.obj (a, b) := rfl

theorem fiberDiagram_map (a : A) (b b' : B) :
    (fiberDiagram F a).map b b' = stepB a b b' ≫ F.map (a, b) (a, b') := rfl

omit [BraidedCategory V] in
private theorem identity_conjugation {X Y : V} (e : X ≅ Y) :
    eId V X ≫ (Iso.eHomCongr V e e).hom = eId V Y := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [Iso.eHomCongr]
  rw [← Category.assoc,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
  simp only [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq,
    MonoidalClosed.uncurry_curry]
  rw [Category.assoc, rightUnitor_naturality_assoc, e.inv_hom_id, Category.comp_id]

omit [BraidedCategory V] in
private theorem composition_conjugation {X Y Z X' Y' Z' : V}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') :
    eComp V X Y Z ≫ (Iso.eHomCongr V a c).hom =
      ((Iso.eHomCongr V a b).hom ⊗ₘ (Iso.eHomCongr V b c).hom) ≫
        eComp V X' Y' Z' := by
  simp only [Iso.eHomCongr, tensorHom_def, Category.assoc]
  rw [eComp_eHomWhiskerRight_assoc]
  rw [eComp_eHomWhiskerLeft]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  conv_rhs => rw [← eComp_eHomWhiskerLeft]
  rw [eHom_whisker_cancel_assoc]
  rw [eComp_eHomWhiskerLeft]

omit [BraidedCategory V] in
/-- Actual pointwise isomorphisms transport every full enriched fiber map and both laws. -/
abbrev conjugateFiber (E : EnrichedFunctor V B V) (Y : B → V)
    (e : ∀ b, E.obj b ≅ Y b) : EnrichedFunctor V B V where
  obj := Y
  map b b' := E.map b b' ≫ (Iso.eHomCongr V (e b) (e b')).hom
  map_id b := by
    rw [E.map_id_assoc]
    exact identity_conjugation (e b)
  map_comp b b' b'' := by
    rw [E.map_comp_assoc, composition_conjugation]
    rw [← tensorHom_comp_tensorHom_assoc]

omit [BraidedCategory V] in
private theorem conjugateFiber_map_uncurry (E : EnrichedFunctor V B V) (Y : B → V)
    (e : ∀ b, E.obj b ≅ Y b) (b b' : B) :
    MonoidalClosed.uncurry ((conjugateFiber E Y e).map b b') =
      (e b).inv ▷ (b ⟶[V] b') ≫ MonoidalClosed.uncurry (E.map b b') ≫ (e b').hom := by
  change MonoidalClosed.uncurry
      (E.map b b' ≫ (Iso.eHomCongr V (e b) (e b')).hom) = _
  rw [Iso.eHomCongr_hom, ← Category.assoc,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.uncurry_natural_right
      (E.map b b' ≫ (MonoidalClosed.pre (e b).inv).app (E.obj b')) (e b').hom,
    MonoidalClosed.uncurry_pre_app (X := E.obj b') (E.map b b') (e b).inv]
  simp only [Category.assoc]

/-- The inverse monodromy is an actual isomorphism built from the original two braidings. -/
def negativeTwistIso (K X : V) : K ⊗ X ≅ K ⊗ X :=
  ((β_ K X) ≪≫ (β_ X K)).symm

/-- The actual scalar tensor of the original fiber, with its literal object and Hom fields. -/
abbrev scalarFiberDiagram (a : A) (K : V) : EnrichedFunctor V B V where
  obj b := K ⊗ F.obj (a, b)
  map b b' := MonoidalClosed.curry
    ((α_ K (F.obj (a, b)) (b ⟶[V] b')).hom ≫
      K ◁ MonoidalClosed.uncurry ((fiberDiagram F a).map b b'))
  map_id b := (EnrichedFunctor.tensorLeft K (fiberDiagram F a)).map_id b
  map_comp b b' b'' := (EnrichedFunctor.tensorLeft K (fiberDiagram F a)).map_comp b b' b''

/-- The literal scalar fiber retains the original scalar tensor's whole Hom morphism. -/
theorem scalarFiberDiagram_map (a : A) (K : V) (b b' : B) :
    (scalarFiberDiagram F a K).map b b' =
      (EnrichedFunctor.tensorLeft K (fiberDiagram F a)).map b b' := rfl

/-- The scalar fiber's uncurried map is the actual original fiber map whiskered by K. -/
theorem scalarFiberDiagram_map_uncurry (a : A) (K : V) (b b' : B) :
    MonoidalClosed.uncurry ((scalarFiberDiagram F a K).map b b') =
      (α_ K (F.obj (a, b)) (b ⟶[V] b')).hom ≫
        K ◁ MonoidalClosed.uncurry ((fiberDiagram F a).map b b') :=
  MonoidalClosed.uncurry_curry _

/-- The A-Hom parameter tensors the original B-fiber with its negative central action.
Both full enriched functor laws are inherited by conjugation through the actual inverse
monodromy isomorphisms. -/
abbrev negativeFiberDiagram (F : EnrichedFunctor V (A × B) V) (a : A) (K : V) :
    EnrichedFunctor V B V where
  obj b := K ⊗ F.obj (a, b)
  map b b' := (scalarFiberDiagram F a K).map b b' ≫
    (Iso.eHomCongr V (negativeTwistIso K (F.obj (a, b)))
      (negativeTwistIso K (F.obj (a, b')))).hom
  map_id b := (conjugateFiber (scalarFiberDiagram F a K)
    (fun b => K ⊗ F.obj (a, b)) (fun b => negativeTwistIso K (F.obj (a, b)))).map_id b
  map_comp b b' b'' :=
    (conjugateFiber (scalarFiberDiagram F a K)
      (fun b => K ⊗ F.obj (a, b))
      (fun b => negativeTwistIso K (F.obj (a, b)))).map_comp b b' b''

@[simp]
theorem negativeFiberDiagram_obj (a : A) (K : V) (b : B) :
    (negativeFiberDiagram F a K).obj b = K ⊗ F.obj (a, b) := rfl

/-- The whole Hom map retains the original scalar tensor map and both actual endpoint twists. -/
theorem negativeFiberDiagram_map (a : A) (K : V) (b b' : B) :
    (negativeFiberDiagram F a K).map b b' =
      (EnrichedFunctor.tensorLeft K (fiberDiagram F a)).map b b' ≫
        (Iso.eHomCongr V (negativeTwistIso K (F.obj (a, b)))
          (negativeTwistIso K (F.obj (a, b')))).hom := rfl

/-- The object summands of the B-row at the original first-coordinate object. -/
abbrev rowObjects (a : A) : B → V := fun b => summands W F (a, b)

/-- The full second-coordinate Hom relations of the B-row. -/
abbrev rowRelations (a : A) : B × B → V := fun bb => bRelations W F (a, bb)

/-- The selected original row relation coproduct is the actual fiber relation coproduct. -/
theorem fiberRowRelations_hasCoproduct (a : A) [HasCoproduct (rowRelations W F a)] :
    HasCoproduct (relations (fiberWeight W a) (fiberDiagram F a)) := by
  change HasCoproduct (rowRelations W F a)
  infer_instance

/-- The selected original row object coproduct is the actual fiber object coproduct. -/
theorem fiberRowObjects_hasCoproduct (a : A) [HasCoproduct (rowObjects W F a)] :
    HasCoproduct (objects (fiberWeight W a) (fiberDiagram F a)) := by
  change HasCoproduct (rowObjects W F a)
  infer_instance

attribute [local instance] fiberRowRelations_hasCoproduct fiberRowObjects_hasCoproduct

/-- The original weight faces in the B-row coproduct presentation. -/
abbrev rowLeft (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)] :
    (∐ rowRelations W F a) ⟶ ∐ rowObjects W F a :=
  Sigma.desc (f := rowRelations W F a) fun bb =>
    bFace0 W F (a, bb) ≫ Sigma.ι (rowObjects W F a) bb.1

/-- The original diagram faces in the B-row coproduct presentation. -/
abbrev rowRight (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)] :
    (∐ rowRelations W F a) ⟶ ∐ rowObjects W F a :=
  Sigma.desc (f := rowRelations W F a) fun bb =>
    bFace1 W F (a, bb) ≫ Sigma.ι (rowObjects W F a) bb.2

/-- The actual fiber weight map is the original selected row parallel map. -/
theorem fiberRowLeft_eq (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)] :
    leftMap (fiberWeight W a) (fiberDiagram F a) = rowLeft W F a := rfl

/-- The actual fiber diagram map is the other original selected row parallel map. -/
theorem fiberRowRight_eq (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)] :
    rightMap (fiberWeight W a) (fiberDiagram F a) = rowRight W F a := rfl

/-- The existing row presentation supplies the actual enriched fiber coequalizer. -/
theorem fiberRow_hasCoequalizer (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)]
    [HasCoequalizer (rowLeft W F a) (rowRight W F a)] :
    HasCoequalizer (leftMap (fiberWeight W a) (fiberDiagram F a))
      (rightMap (fiberWeight W a) (fiberDiagram F a)) := by
  rw [fiberRowLeft_eq, fiberRowRight_eq]
  infer_instance

attribute [local instance] fiberRow_hasCoequalizer

/-- The B-row quotient by the original full-Hom balancing relations. -/
abbrev rowCoend (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)]
    [HasCoequalizer (rowLeft W F a) (rowRight W F a)] :=
  weightedCoend (fiberWeight W a) (fiberDiagram F a)

/-- The row object is literally the weighted coend of the original enriched fibers. -/
theorem rowCoend_eq_weightedCoend (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)]
    [HasCoequalizer (rowLeft W F a) (rowRight W F a)] :
    rowCoend W F a = weightedCoend (fiberWeight W a) (fiberDiagram F a) := rfl

/-- The original B-row generator. -/
def rowGenerator (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)]
    [HasCoequalizer (rowLeft W F a) (rowRight W F a)] (b : B) :
    summands W F (a, b) ⟶ rowCoend W F a := by
  change summands W F (a, b) ⟶ coequalizer (rowLeft W F a) (rowRight W F a)
  exact Sigma.ι (rowObjects W F a) b ≫ coequalizer.π (rowLeft W F a) (rowRight W F a)

/-- The B-row generator satisfies its original full-Hom relation. -/
theorem rowGenerator_condition (a : A) [HasCoproduct (rowRelations W F a)]
    [HasCoproduct (rowObjects W F a)]
    [HasCoequalizer (rowLeft W F a) (rowRight W F a)] (b b' : B) :
    bFace0 W F (a, (b, b')) ≫ rowGenerator W F a b =
      bFace1 W F (a, (b, b')) ≫ rowGenerator W F a b' := by
  change bFace0 W F (a, (b, b')) ≫
      (Sigma.ι (rowObjects W F a) b ≫ coequalizer.π (rowLeft W F a) (rowRight W F a)) =
    bFace1 W F (a, (b, b')) ≫
      (Sigma.ι (rowObjects W F a) b' ≫ coequalizer.π (rowLeft W F a) (rowRight W F a))
  have h := congrArg (fun k => Sigma.ι (rowRelations W F a) (b, b') ≫ k)
    (coequalizer.condition (rowLeft W F a) (rowRight W F a))
  simpa only [rowLeft, rowRight,
    Sigma.ι_comp_desc_assoc, Category.assoc] using h

/-- Move the B-Hom parameter past the fixed A-Hom parameter using the negative braiding. -/
abbrev rowTensorShuffle (K H X : V) : H ⊗ (K ⊗ X) ⟶ K ⊗ (H ⊗ X) :=
  (α_ H K X).inv ≫ (β_ K H).inv ▷ X ≫ (α_ K H X).hom

omit [MonoidalClosed V] in
@[reassoc]
private theorem negativeTensor_word (K X H : V) :
    ((β_ K X).hom ≫ (β_ X K).hom) ▷ H ≫ (α_ K X H).hom ≫
        (β_ (X ⊗ H) K).inv ≫ (β_ K (X ⊗ H)).inv =
      (β_ H (K ⊗ X)).inv ≫ rowTensorShuffle K H X ≫ K ◁ (β_ H X).hom := by
  let g : K ⊗ H ⟶ K ⊗ H := (β_ H K).inv ≫ (β_ K H).inv
  let iA : (K ⊗ X) ⊗ H ≅ X ⊗ (K ⊗ H) :=
    whiskerRightIso (β_ K X) H ≪≫ α_ X K H
  let iB : (K ⊗ H) ⊗ X ≅ (K ⊗ X) ⊗ H :=
    α_ K H X ≪≫ whiskerLeftIso K (β_ H X) ≪≫ (α_ K X H).symm
  have hBraid : iB.hom ≫ iA.hom = (β_ (K ⊗ H) X).hom := by
    simpa only [iA, iB, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] using
      (braiding_tensor_left_hom K H X).symm
  have hNat : g ▷ X ≫ (iB.hom ≫ iA.hom) =
      (iB.hom ≫ iA.hom) ≫ X ◁ g := by
    rw [hBraid]
    exact braiding_naturality_left g X
  have h := congrArg (fun k => iB.inv ≫ k ≫ iA.inv) hNat
  have hConj : iA.hom ≫ X ◁ g ≫ iA.inv = iB.inv ≫ g ▷ X ≫ iB.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using h.symm
  have hNormal := congrArg (fun k => k ≫ (α_ K X H).hom) hConj
  simp only [iA, iB, g, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    at hNormal
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at hNormal
  simp only [rowTensorShuffle, braiding_tensor_left_inv, braiding_tensor_right_inv,
    comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  simpa only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, id_whiskerRight_assoc] using hNormal

omit [MonoidalClosed V] in
private theorem negativeTensor_conjugation (K X Y H : V) (f : X ⊗ H ⟶ Y) :
    (negativeTwistIso K X).inv ▷ H ≫ (α_ K X H).hom ≫
        K ◁ f ≫ (negativeTwistIso K Y).hom =
      (β_ H (K ⊗ X)).inv ≫ rowTensorShuffle K H X ≫ K ◁ ((β_ H X).hom ≫ f) := by
  dsimp only [negativeTwistIso, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv]
  simp only [Category.assoc]
  rw [braiding_inv_naturality_right_assoc, braiding_inv_naturality_left]
  rw [negativeTensor_word_assoc]
  simp only [whiskerLeft_comp]

/-- The full uncurried mixed-fiber map is exactly the negative central tensor action. -/
theorem negativeFiberDiagram_map_uncurry (a : A) (K : V) (b b' : B) :
    MonoidalClosed.uncurry ((negativeFiberDiagram F a K).map b b') =
      (β_ (b ⟶[V] b') (K ⊗ F.obj (a, b))).inv ≫
        rowTensorShuffle K (b ⟶[V] b') (F.obj (a, b)) ≫
        K ◁ actionAlong F (stepB a b b') := by
  change MonoidalClosed.uncurry
      ((conjugateFiber (scalarFiberDiagram F a K)
        (fun b => K ⊗ F.obj (a, b))
        (fun b => negativeTwistIso K (F.obj (a, b)))).map b b') = _
  rw [conjugateFiber_map_uncurry, scalarFiberDiagram_map_uncurry]
  simpa only [Category.assoc, actionAlong] using
    negativeTensor_conjugation K (F.obj (a, b)) (F.obj (a, b')) (b ⟶[V] b')
      (MonoidalClosed.uncurry ((fiberDiagram F a).map b b'))

/-- The mixed row retains the full A-Hom object and the original coupled coefficients. -/
abbrev mixedObjects (aa : A × A) : B → V := fun b => aRelations W F (aa, b)

/-- The mixed row's full B-Hom relation objects. -/
abbrev mixedRelations (aa : A × A) : B × B → V := fun bb =>
  W.obj (op (aa.2, bb.2)) ⊗
    ((bb.1 ⟶[V] bb.2) ⊗ ((aa.1 ⟶[V] aa.2) ⊗ F.obj (aa.1, bb.1)))

/-- The mixed B-row weight face is the original second-coordinate weight action. -/
abbrev mixedFace0 (aa : A × A) (bb : B × B) :
    mixedRelations W F aa bb ⟶ mixedObjects W F aa bb.1 :=
  (α_ (W.obj (op (aa.2, bb.2))) (bb.1 ⟶[V] bb.2)
      ((aa.1 ⟶[V] aa.2) ⊗ F.obj (aa.1, bb.1))).inv ≫
    (MonoidalClosed.uncurry
        (stepB aa.2 bb.1 bb.2 ≫ W.map (op (aa.2, bb.2)) (op (aa.2, bb.1))) ⊗ₘ
      𝟙 ((aa.1 ⟶[V] aa.2) ⊗ F.obj (aa.1, bb.1)))

/-- The mixed B-row diagram face uses the negative central A-Hom tensor action. -/
abbrev mixedFace1 (aa : A × A) (bb : B × B) :
    mixedRelations W F aa bb ⟶ mixedObjects W F aa bb.2 :=
  face1 (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)) bb.1 bb.2

/-- The literal mixed-fiber face retains the required inverse A/B braiding. -/
theorem mixedFace1_eq (aa : A × A) (bb : B × B) :
    mixedFace1 W F aa bb =
      W.obj (op (aa.2, bb.2)) ◁
        (rowTensorShuffle (aa.1 ⟶[V] aa.2) (bb.1 ⟶[V] bb.2) (F.obj (aa.1, bb.1)) ≫
          (aa.1 ⟶[V] aa.2) ◁ actionAlong F (stepB aa.1 bb.1 bb.2)) := by
  change W.obj (op (aa.2, bb.2)) ◁
      ((β_ (bb.1 ⟶[V] bb.2) ((aa.1 ⟶[V] aa.2) ⊗ F.obj (aa.1, bb.1))).hom ≫
        MonoidalClosed.uncurry
          ((negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)).map bb.1 bb.2)) = _
  rw [negativeFiberDiagram_map_uncurry]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The selected mixed relation coproduct is the actual negative-fiber relation coproduct. -/
theorem fiberMixedRelations_hasCoproduct (aa : A × A)
    [HasCoproduct (mixedRelations W F aa)] :
    HasCoproduct (relations (fiberWeight W aa.2)
      (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2))) := by
  change HasCoproduct (mixedRelations W F aa)
  infer_instance

/-- The selected mixed object coproduct is the actual negative-fiber object coproduct. -/
theorem fiberMixedObjects_hasCoproduct (aa : A × A)
    [HasCoproduct (mixedObjects W F aa)] :
    HasCoproduct (objects (fiberWeight W aa.2)
      (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2))) := by
  change HasCoproduct (mixedObjects W F aa)
  infer_instance

attribute [local instance] fiberMixedRelations_hasCoproduct fiberMixedObjects_hasCoproduct

/-- The mixed B-row weight-face coproduct map. -/
abbrev mixedLeft (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)] :
    (∐ mixedRelations W F aa) ⟶ ∐ mixedObjects W F aa :=
  Sigma.desc (f := mixedRelations W F aa) fun bb =>
    mixedFace0 W F aa bb ≫ Sigma.ι (mixedObjects W F aa) bb.1

/-- The mixed B-row diagram-face coproduct map. -/
abbrev mixedRight (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)] :
    (∐ mixedRelations W F aa) ⟶ ∐ mixedObjects W F aa :=
  Sigma.desc (f := mixedRelations W F aa) fun bb =>
    mixedFace1 W F aa bb ≫ Sigma.ι (mixedObjects W F aa) bb.2

/-- The negative fiber weight parallel map is exactly the original selected mixed map. -/
theorem fiberMixedLeft_eq (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)] :
    leftMap (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)) =
      mixedLeft W F aa := rfl

/-- The negative fiber diagram parallel map is exactly the other selected mixed map. -/
theorem fiberMixedRight_eq (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)] :
    rightMap (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)) =
      mixedRight W F aa := rfl

/-- The existing mixed presentation supplies the actual negative-fiber coequalizer. -/
theorem fiberMixed_hasCoequalizer (aa : A × A)
    [HasCoproduct (mixedRelations W F aa)] [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)] :
    HasCoequalizer
      (leftMap (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)))
      (rightMap (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2))) := by
  rw [fiberMixedLeft_eq, fiberMixedRight_eq]
  infer_instance

attribute [local instance] fiberMixed_hasCoequalizer

/-- The mixed B-row quotient with its original full-Hom relations. -/
abbrev mixedCoend (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)] :=
  weightedCoend (fiberWeight W aa.2) (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2))

/-- The mixed row is literally the weighted coend of the original weight fiber and
the actual negative-central A-Hom tensor of the original diagram fiber. -/
theorem mixedCoend_eq_weightedCoend (aa : A × A)
    [HasCoproduct (mixedRelations W F aa)] [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)] :
    mixedCoend W F aa =
      weightedCoend (fiberWeight W aa.2)
        (negativeFiberDiagram F aa.1 (aa.1 ⟶[V] aa.2)) := rfl

/-- The mixed B-row generator, retaining the entire A-Hom parameter. -/
def mixedGenerator (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)] (b : B) :
    aRelations W F (aa, b) ⟶ mixedCoend W F aa := by
  change aRelations W F (aa, b) ⟶ coequalizer (mixedLeft W F aa) (mixedRight W F aa)
  exact Sigma.ι (mixedObjects W F aa) b ≫
    coequalizer.π (mixedLeft W F aa) (mixedRight W F aa)

private theorem actionAlong_parameter {x y : A × B} {H K : V}
    (h : H ⟶ K) (k : K ⟶ (x ⟶[V] y)) :
    h ▷ F.obj x ≫ actionAlong F k = actionAlong F (h ≫ k) := by
  have hβ : h ▷ F.obj x ≫ (β_ K (F.obj x)).hom =
      (β_ H (F.obj x)).hom ≫ F.obj x ◁ h := by
    simpa only [tensorHom_id, id_tensorHom] using
      braiding_naturality h (𝟙 (F.obj x))
  dsimp only [actionAlong]
  simpa only [Category.assoc, MonoidalClosed.uncurry_natural_left, whiskerLeft_comp] using
    congrArg (fun m => m ≫ F.obj x ◁ k ≫ MonoidalClosed.uncurry (F.map x y)) hβ

private theorem face0Along_parameter {x y : A × B} {H K : V}
    (h : H ⟶ K) (k : K ⟶ (x ⟶[V] y)) :
    W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ face0Along W F k =
      face0Along W F (h ≫ k) := by
  rw [← face0Along_eq W F k, ← face0Along_eq W F (h ≫ k)]
  simp only [← whiskerLeft_comp_assoc, tensorHom_comp_tensorHom,
    Category.id_comp]

omit [MonoidalClosed V] in
private theorem rowTensorShuffle_relationShuffle (K H X : V) :
    rowTensorShuffle K H X ≫ relationShuffle H K X = (α_ H K X).inv := by
  dsimp only [rowTensorShuffle, relationShuffle]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The original A- and B-actions commute through the negative central shuffle. -/
theorem mixedDiagram_action (aa : A × A) (bb : B × B) :
    rowTensorShuffle (aa.1 ⟶[V] aa.2) (bb.1 ⟶[V] bb.2) (F.obj (aa.1, bb.1)) ≫
        (aa.1 ⟶[V] aa.2) ◁ actionAlong F (stepB aa.1 bb.1 bb.2) ≫
        actionAlong F (stepA aa.1 aa.2 bb.2) =
      (bb.1 ⟶[V] bb.2) ◁ actionAlong F (stepA aa.1 aa.2 bb.1) ≫
        actionAlong F (stepB aa.2 bb.1 bb.2) := by
  let K : V := aa.1 ⟶[V] aa.2
  let H : V := bb.1 ⟶[V] bb.2
  let X : V := F.obj (aa.1, bb.1)
  let h : K ⊗ H ⟶ ((aa.1, bb.1) ⟶[V] (aa.2, bb.2)) := 𝟙 _
  have hAB : relationShuffle K H X ≫ actionAlong F h =
      H ◁ actionAlong F (stepA aa.1 aa.2 bb.1) ≫
        actionAlong F (stepB aa.2 bb.1 bb.2) := by
    simpa only [K, H, X, h, stepA_comp_stepB] using
      actionAlong_comp F (stepA aa.1 aa.2 bb.1) (stepB aa.2 bb.1 bb.2)
  have hBA : relationShuffle H K X ≫ actionAlong F ((β_ H K).hom) =
      K ◁ actionAlong F (stepB aa.1 bb.1 bb.2) ≫
        actionAlong F (stepA aa.1 aa.2 bb.2) := by
    simpa only [K, H, X, stepB_comp_stepA] using
      actionAlong_comp F (stepB aa.1 bb.1 bb.2) (stepA aa.1 aa.2 bb.2)
  have hp : (β_ H K).hom ▷ X ≫ actionAlong F h =
      actionAlong F ((β_ H K).hom) := by
    simpa only [X, h, Category.comp_id] using
      actionAlong_parameter F ((β_ H K).hom) h
  calc
    _ = rowTensorShuffle K H X ≫ relationShuffle H K X ≫
          actionAlong F ((β_ H K).hom) := by rw [hBA]
    _ = (α_ H K X).inv ≫ actionAlong F ((β_ H K).hom) := by
          rw [← Category.assoc, rowTensorShuffle_relationShuffle]
    _ = relationShuffle K H X ≫ actionAlong F h := by
          rw [← hp]
          simp only [relationShuffle, Category.assoc]
    _ = _ := hAB

/-- Move the original first-coordinate weight action through the B-row relation. -/
abbrev mixedWeightTransport (aa : A × A) (bb : B × B) :
    mixedRelations W F aa bb ⟶ bRelations W F (aa.1, bb) :=
  W.obj (op (aa.2, bb.2)) ◁
      rowTensorShuffle (aa.1 ⟶[V] aa.2) (bb.1 ⟶[V] bb.2) (F.obj (aa.1, bb.1)) ≫
    (α_ (W.obj (op (aa.2, bb.2))) (aa.1 ⟶[V] aa.2)
      ((bb.1 ⟶[V] bb.2) ⊗ F.obj (aa.1, bb.1))).inv ≫
    (MonoidalClosed.uncurry
        (stepA aa.1 aa.2 bb.2 ≫ W.map (op (aa.2, bb.2)) (op (aa.1, bb.2))) ⊗ₘ
      𝟙 ((bb.1 ⟶[V] bb.2) ⊗ F.obj (aa.1, bb.1)))

/-- The two original weight routes agree on the complete mixed relation object. -/
theorem mixedWeightTransport_face0 (aa : A × A) (bb : B × B) :
    mixedWeightTransport W F aa bb ≫ bFace0 W F (aa.1, bb) =
      mixedFace0 W F aa bb ≫ aFace0 W F (aa, bb.1) := by
  let K : V := aa.1 ⟶[V] aa.2
  let H : V := bb.1 ⟶[V] bb.2
  let X : V := F.obj (aa.1, bb.1)
  let U : V := W.obj (op (aa.2, bb.2))
  let h : K ⊗ H ⟶ ((aa.1, bb.1) ⟶[V] (aa.2, bb.2)) := 𝟙 _
  have hAB : U ◁ relationShuffle K H X ≫ face0Along W F h =
      mixedFace0 W F aa bb ≫ aFace0 W F (aa, bb.1) := by
    simpa only [K, H, X, U, h, stepA_comp_stepB, mixedFace0, aFace0, Category.assoc] using
      face0Along_comp W F (stepA aa.1 aa.2 bb.1) (stepB aa.2 bb.1 bb.2)
  have hBA : U ◁ relationShuffle H K X ≫ face0Along W F ((β_ H K).hom) =
      (α_ U K (H ⊗ X)).inv ≫
        (MonoidalClosed.uncurry
            (stepA aa.1 aa.2 bb.2 ≫ W.map (op (aa.2, bb.2)) (op (aa.1, bb.2))) ⊗ₘ
          𝟙 (H ⊗ X)) ≫ bFace0 W F (aa.1, bb) := by
    simpa only [K, H, X, U, stepB_comp_stepA, bFace0] using
      face0Along_comp W F (stepB aa.1 bb.1 bb.2) (stepA aa.1 aa.2 bb.2)
  have hp : U ◁ ((β_ H K).hom ⊗ₘ 𝟙 X) ≫ face0Along W F h =
      face0Along W F ((β_ H K).hom) := by
    simpa only [U, X, h, Category.comp_id] using
      face0Along_parameter W F ((β_ H K).hom) h
  calc
    _ = U ◁ rowTensorShuffle K H X ≫ U ◁ relationShuffle H K X ≫
          face0Along W F ((β_ H K).hom) := by
          dsimp only [mixedWeightTransport]
          simpa only [Category.assoc] using
            congrArg (fun m => U ◁ rowTensorShuffle K H X ≫ m) hBA.symm
    _ = U ◁ (α_ H K X).inv ≫ face0Along W F ((β_ H K).hom) := by
          rw [← whiskerLeft_comp_assoc, rowTensorShuffle_relationShuffle]
    _ = U ◁ relationShuffle K H X ≫ face0Along W F h := by
          rw [← hp, ← whiskerLeft_comp_assoc]
          simp only [relationShuffle, tensorHom_id]
    _ = _ := hAB

/-- The first-coordinate weight route commutes with the independent B-diagram action. -/
theorem mixedWeightTransport_face1 (aa : A × A) (bb : B × B) :
    mixedWeightTransport W F aa bb ≫ bFace1 W F (aa.1, bb) =
      mixedFace1 W F aa bb ≫ aFace0 W F (aa, bb.2) := by
  rw [mixedFace1_eq]
  have h := congrArg
    (fun k => W.obj (op (aa.2, bb.2)) ◁
      rowTensorShuffle (aa.1 ⟶[V] aa.2) (bb.1 ⟶[V] bb.2) (F.obj (aa.1, bb.1)) ≫ k)
    (weight_diagram_exchange
      (MonoidalClosed.uncurry
        (stepA aa.1 aa.2 bb.2 ≫ W.map (op (aa.2, bb.2)) (op (aa.1, bb.2))))
      (actionAlong F (stepB aa.1 bb.1 bb.2)))
  simpa only [mixedWeightTransport, aFace0, bFace1,
    face0Along, face1Along, whiskerLeft_comp, Category.assoc] using h

/-- Move the original first-coordinate diagram action into the B-row relation. -/
abbrev mixedDiagramTransport (aa : A × A) (bb : B × B) :
    mixedRelations W F aa bb ⟶ bRelations W F (aa.2, bb) :=
  W.obj (op (aa.2, bb.2)) ◁
    ((bb.1 ⟶[V] bb.2) ◁ actionAlong F (stepA aa.1 aa.2 bb.1))

/-- The mixed weight face commutes with the original first-coordinate diagram action. -/
theorem mixedDiagramTransport_face0 (aa : A × A) (bb : B × B) :
    mixedFace0 W F aa bb ≫ aFace1 W F (aa, bb.1) =
      mixedDiagramTransport W F aa bb ≫ bFace0 W F (aa.2, bb) := by
  simpa only [mixedFace0, aFace1, mixedDiagramTransport, bFace0,
    face0Along, face1Along, Category.assoc] using
    weight_diagram_exchange
      (MonoidalClosed.uncurry
        (stepB aa.2 bb.1 bb.2 ≫ W.map (op (aa.2, bb.2)) (op (aa.2, bb.1))))
      (actionAlong F (stepA aa.1 aa.2 bb.1))

/-- The mixed diagram face commutes with the original first-coordinate diagram action. -/
theorem mixedDiagramTransport_face1 (aa : A × A) (bb : B × B) :
    mixedFace1 W F aa bb ≫ aFace1 W F (aa, bb.2) =
      mixedDiagramTransport W F aa bb ≫ bFace1 W F (aa.2, bb) := by
  rw [mixedFace1_eq]
  have h := congrArg (fun k => W.obj (op (aa.2, bb.2)) ◁ k)
    (mixedDiagram_action F aa bb)
  simpa only [aFace1, mixedDiagramTransport, bFace1,
    face1Along, whiskerLeft_comp, Category.assoc] using h

/-- The original A-weight faces descend through the mixed B-row quotient. -/
theorem mixed0_condition (aa : A × A) [HasCoproduct (rowRelations W F aa.1)]
    [HasCoproduct (rowObjects W F aa.1)]
    [HasCoequalizer (rowLeft W F aa.1) (rowRight W F aa.1)] (bb : B × B) :
    (mixedFace0 W F aa bb ≫ aFace0 W F (aa, bb.1)) ≫ rowGenerator W F aa.1 bb.1 =
      (mixedFace1 W F aa bb ≫ aFace0 W F (aa, bb.2)) ≫ rowGenerator W F aa.1 bb.2 := by
  calc
    _ = (mixedWeightTransport W F aa bb ≫ bFace0 W F (aa.1, bb)) ≫
          rowGenerator W F aa.1 bb.1 := by rw [mixedWeightTransport_face0]
    _ = mixedWeightTransport W F aa bb ≫
          (bFace0 W F (aa.1, bb) ≫ rowGenerator W F aa.1 bb.1) := Category.assoc _ _ _
    _ = mixedWeightTransport W F aa bb ≫
          (bFace1 W F (aa.1, bb) ≫ rowGenerator W F aa.1 bb.2) := by
          rw [rowGenerator_condition]
    _ = (mixedWeightTransport W F aa bb ≫ bFace1 W F (aa.1, bb)) ≫
          rowGenerator W F aa.1 bb.2 := (Category.assoc _ _ _).symm
    _ = _ := by rw [mixedWeightTransport_face1]

/-- The original A-diagram faces descend through the mixed B-row quotient. -/
theorem mixed1_condition (aa : A × A) [HasCoproduct (rowRelations W F aa.2)]
    [HasCoproduct (rowObjects W F aa.2)]
    [HasCoequalizer (rowLeft W F aa.2) (rowRight W F aa.2)] (bb : B × B) :
    (mixedFace0 W F aa bb ≫ aFace1 W F (aa, bb.1)) ≫ rowGenerator W F aa.2 bb.1 =
      (mixedFace1 W F aa bb ≫ aFace1 W F (aa, bb.2)) ≫ rowGenerator W F aa.2 bb.2 := by
  calc
    _ = (mixedDiagramTransport W F aa bb ≫ bFace0 W F (aa.2, bb)) ≫
          rowGenerator W F aa.2 bb.1 := by rw [mixedDiagramTransport_face0]
    _ = mixedDiagramTransport W F aa bb ≫
          (bFace0 W F (aa.2, bb) ≫ rowGenerator W F aa.2 bb.1) := Category.assoc _ _ _
    _ = mixedDiagramTransport W F aa bb ≫
          (bFace1 W F (aa.2, bb) ≫ rowGenerator W F aa.2 bb.2) := by
          rw [rowGenerator_condition]
    _ = (mixedDiagramTransport W F aa bb ≫ bFace1 W F (aa.2, bb)) ≫
          rowGenerator W F aa.2 bb.2 := (Category.assoc _ _ _).symm
    _ = _ := by rw [mixedDiagramTransport_face1]

/-- The original A-weight face induces the first map between the actual B-row quotients. -/
def rowInduced0 (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)]
    [HasCoproduct (rowRelations W F aa.1)] [HasCoproduct (rowObjects W F aa.1)]
    [HasCoequalizer (rowLeft W F aa.1) (rowRight W F aa.1)] :
    mixedCoend W F aa ⟶ rowCoend W F aa.1 := by
  change coequalizer (mixedLeft W F aa) (mixedRight W F aa) ⟶ rowCoend W F aa.1
  exact coequalizer.desc (f := mixedLeft W F aa) (g := mixedRight W F aa)
    (Sigma.desc (f := mixedObjects W F aa) fun b =>
      aFace0 W F (aa, b) ≫ rowGenerator W F aa.1 b) (by
    apply Sigma.hom_ext
    intro bb
    simpa only [mixedLeft, mixedRight, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
      Category.assoc] using
      mixed0_condition W F aa bb)

/-- The original A-diagram face induces the second map between the actual B-row quotients. -/
def rowInduced1 (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)]
    [HasCoproduct (rowRelations W F aa.2)] [HasCoproduct (rowObjects W F aa.2)]
    [HasCoequalizer (rowLeft W F aa.2) (rowRight W F aa.2)] :
    mixedCoend W F aa ⟶ rowCoend W F aa.2 := by
  change coequalizer (mixedLeft W F aa) (mixedRight W F aa) ⟶ rowCoend W F aa.2
  exact coequalizer.desc (f := mixedLeft W F aa) (g := mixedRight W F aa)
    (Sigma.desc (f := mixedObjects W F aa) fun b =>
      aFace1 W F (aa, b) ≫ rowGenerator W F aa.2 b) (by
    apply Sigma.hom_ext
    intro bb
    simpa only [mixedLeft, mixedRight, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
      Category.assoc] using
      mixed1_condition W F aa bb)

@[reassoc]
theorem mixedGenerator_induced0 (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)]
    [HasCoproduct (rowRelations W F aa.1)] [HasCoproduct (rowObjects W F aa.1)]
    [HasCoequalizer (rowLeft W F aa.1) (rowRight W F aa.1)] (b : B) :
    mixedGenerator W F aa b ≫ rowInduced0 W F aa =
      aFace0 W F (aa, b) ≫ rowGenerator W F aa.1 b := by
  dsimp only [mixedGenerator, rowInduced0, id]
  rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]

@[reassoc]
theorem mixedGenerator_induced1 (aa : A × A) [HasCoproduct (mixedRelations W F aa)]
    [HasCoproduct (mixedObjects W F aa)]
    [HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa)]
    [HasCoproduct (rowRelations W F aa.2)] [HasCoproduct (rowObjects W F aa.2)]
    [HasCoequalizer (rowLeft W F aa.2) (rowRight W F aa.2)] (b : B) :
    mixedGenerator W F aa b ≫ rowInduced1 W F aa =
      aFace1 W F (aa, b) ≫ rowGenerator W F aa.2 b := by
  dsimp only [mixedGenerator, rowInduced1, id]
  rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]

end CategoryTheory.Enriched.weightedCoend.Fubini
