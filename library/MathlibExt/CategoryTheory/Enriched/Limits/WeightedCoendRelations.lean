/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoend

/-!
# Weighted-coend relations with arbitrary Hom parameters

A morphism into a Hom object pulls back the balancing relation. Balancing
for two successive Hom parameters implies balancing for their enriched
composite. These statements keep the full parameter objects.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Opposite Limits
open scoped MonoidalClosed

universe uV vV uC

namespace CategoryTheory.Enriched.weightedCoend

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]

omit [BraidedCategory V] in
private theorem uncurry_comp
    {P Q R H K : V}
    (p : H ⟶ (ihom P).obj Q) (q : K ⟶ (ihom Q).obj R) :
    MonoidalClosed.uncurry ((p ⊗ₘ q) ≫ eComp V P Q R) =
      (α_ P H K).inv ≫ (MonoidalClosed.uncurry p ▷ K) ≫
        MonoidalClosed.uncurry q := by
  simp only [MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.enrichedCategorySelf_comp,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq]
  have hTensor :
      P ◁ (p ⊗ₘ q) ≫
          (α_ P ((ihom P).obj Q) ((ihom Q).obj R)).inv =
        (α_ P H K).inv ≫ ((P ◁ p) ▷ K) ≫
          (P ⊗ (ihom P).obj Q) ◁ q := by
    simpa only [id_tensorHom, tensorHom_def,
      MonoidalCategory.id_whiskerRight, Category.id_comp,
      comp_whiskerRight] using associator_inv_naturality (𝟙 P) p q
  rw [← Category.assoc, hTensor]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalClosed.uncurry_eq]
  dsimp
  rw [← MonoidalClosed.uncurry_eq]

variable {C : Type uC} [EnrichedCategory V C]

/-- The weight face pulled back along an arbitrary Hom parameter. -/
abbrev face0Along (W : EnrichedFunctor V Cᵒᵖ V) (F : EnrichedFunctor V C V)
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) :
    W.obj (op y) ⊗ (H ⊗ F.obj x) ⟶ objects W F x :=
  (α_ (W.obj (op y)) H (F.obj x)).inv ≫
    (MonoidalClosed.uncurry (h ≫ W.map (op y) (op x)) ⊗ₘ 𝟙 (F.obj x))

/-- The diagram action evaluated at an arbitrary Hom parameter. -/
abbrev actionAlong (F : EnrichedFunctor V C V)
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) : H ⊗ F.obj x ⟶ F.obj y :=
  (β_ H (F.obj x)).hom ≫ MonoidalClosed.uncurry (h ≫ F.map x y)

/-- The diagram face pulled back along an arbitrary Hom parameter. -/
abbrev face1Along (W : EnrichedFunctor V Cᵒᵖ V) (F : EnrichedFunctor V C V)
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) :
    W.obj (op y) ⊗ (H ⊗ F.obj x) ⟶ objects W F y :=
  W.obj (op y) ◁ actionAlong F h

/-- Pulling back the weight face gives its parameterized form. -/
@[reassoc]
theorem face0Along_eq (W : EnrichedFunctor V Cᵒᵖ V) (F : EnrichedFunctor V C V)
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) :
    W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ face0 W F x y =
      face0Along W F h := by
  dsimp only [face0, face0Along]
  rw [MonoidalClosed.uncurry_natural_left]
  simp only [tensorHom_id, comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc]

/-- Pulling back the diagram face gives its parameterized form. -/
@[reassoc]
theorem face1Along_eq (W : EnrichedFunctor V Cᵒᵖ V) (F : EnrichedFunctor V C V)
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) :
    W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ face1 W F x y =
      face1Along W F h := by
  dsimp only [face1, face1Along, actionAlong]
  rw [MonoidalClosed.uncurry_natural_left]
  simp only [← whiskerLeft_comp]
  rw [braiding_naturality_assoc]
  simp only [id_tensorHom]

/-- Pull back the full balancing equation along a morphism into its Hom object. -/
theorem conditionAlong (W : EnrichedFunctor V Cᵒᵖ V) (F : EnrichedFunctor V C V)
    [HasCoproduct (relations W F)] [HasCoproduct (objects W F)]
    [HasCoequalizer (leftMap W F) (rightMap W F)]
    {x y : C} {H : V} (h : H ⟶ (x ⟶[V] y)) :
    face0Along W F h ≫ ι W F x = face1Along W F h ≫ ι W F y := by
  calc
    face0Along W F h ≫ ι W F x =
        (W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ face0 W F x y) ≫ ι W F x :=
      congrArg (fun f => f ≫ ι W F x) (face0Along_eq W F h).symm
    _ = W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ (face0 W F x y ≫ ι W F x) :=
      Category.assoc _ _ _
    _ = W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ (face1 W F x y ≫ ι W F y) :=
      congrArg (fun f => W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ f) (condition W F x y)
    _ = (W.obj (op y) ◁ (h ⊗ₘ 𝟙 (F.obj x)) ≫ face1 W F x y) ≫ ι W F y :=
      (Category.assoc _ _ _).symm
    _ = face1Along W F h ≫ ι W F y :=
      congrArg (fun f => f ≫ ι W F y) (face1Along_eq W F h)

omit [MonoidalClosed V] [EnrichedCategory V C] in
/-- Reorder two full Hom parameters before applying their composite. -/
abbrev relationShuffle (K L X : V) : L ⊗ (K ⊗ X) ⟶ (K ⊗ L) ⊗ X :=
  (α_ L K X).inv ≫ (β_ L K).hom ▷ X

omit [MonoidalClosed V] [EnrichedCategory V C] in
private instance relationShuffle_isIso (K L X : V) : IsIso (relationShuffle K L X) := by
  dsimp only [relationShuffle]
  infer_instance

omit [MonoidalClosed V] [EnrichedCategory V C] in
private theorem relationShuffle_braiding (K L X : V) :
    relationShuffle K L X ≫ (β_ (K ⊗ L) X).hom ≫ (α_ X K L).inv =
      L ◁ (β_ K X).hom ≫ (β_ L (X ⊗ K)).hom := by
  have h := congrArg (fun k => k ≫ (α_ X K L).inv) (yang_baxter L K X)
  simpa only [relationShuffle, braiding_tensor_left_hom,
    braiding_tensor_right_hom, Category.assoc, Iso.hom_inv_id_assoc] using h

/-- The diagram action of a composite is the composite of its two parameter actions. -/
@[reassoc]
theorem actionAlong_comp (F : EnrichedFunctor V C V)
    {x y z : C} {K L : V} (h : K ⟶ (x ⟶[V] y)) (k : L ⟶ (y ⟶[V] z)) :
    relationShuffle K L (F.obj x) ≫ actionAlong F ((h ⊗ₘ k) ≫ eComp V x y z) =
      L ◁ actionAlong F h ≫ actionAlong F k := by
  have hc : ((h ⊗ₘ k) ≫ eComp V x y z) ≫ F.map x z =
      ((h ≫ F.map x y) ⊗ₘ (k ≫ F.map y z)) ≫
        eComp V (F.obj x) (F.obj y) (F.obj z) := by
    rw [Category.assoc, F.map_comp, ← tensorHom_comp_tensorHom_assoc]
  dsimp only [actionAlong]
  rw [hc, uncurry_comp]
  calc
    _ = (relationShuffle K L (F.obj x) ≫ (β_ (K ⊗ L) (F.obj x)).hom ≫
          (α_ (F.obj x) K L).inv) ≫
        MonoidalClosed.uncurry (h ≫ F.map x y) ▷ L ≫
          MonoidalClosed.uncurry (k ≫ F.map y z) := by
      simp only [relationShuffle, Category.assoc]
    _ = (L ◁ (β_ K (F.obj x)).hom ≫ (β_ L (F.obj x ⊗ K)).hom) ≫
        MonoidalClosed.uncurry (h ≫ F.map x y) ▷ L ≫
          MonoidalClosed.uncurry (k ≫ F.map y z) :=
      congrArg (fun f => f ≫ MonoidalClosed.uncurry (h ≫ F.map x y) ▷ L ≫
        MonoidalClosed.uncurry (k ≫ F.map y z)) (relationShuffle_braiding K L (F.obj x))
    _ = _ := by
      rw [Category.assoc, ← braiding_naturality_right_assoc]
      simp only [whiskerLeft_comp, Category.assoc]

/-- The contravariant weight action composes in the enriched opposite order. -/
@[reassoc]
theorem weightAlong_comp (W : EnrichedFunctor V Cᵒᵖ V)
    {x y z : C} {K L : V} (h : K ⟶ (x ⟶[V] y)) (k : L ⟶ (y ⟶[V] z)) :
    W.obj (op z) ◁ (β_ L K).hom ≫
        MonoidalClosed.uncurry (((h ⊗ₘ k) ≫ eComp V x y z) ≫ W.map (op z) (op x)) =
      (α_ (W.obj (op z)) L K).inv ≫
        MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)) ▷ K ≫
          MonoidalClosed.uncurry (h ≫ W.map (op y) (op x)) := by
  have hc : (β_ L K).hom ≫ (h ⊗ₘ k) ≫ eComp V x y z ≫ W.map (op z) (op x) =
      ((k ≫ W.map (op z) (op y)) ⊗ₘ (h ≫ W.map (op y) (op x))) ≫
        eComp V (W.obj (op z)) (W.obj (op y)) (W.obj (op x)) := by
    rw [← tensorHom_eComp_op_eq_assoc V k h]
    rw [W.map_comp, tensorHom_comp_tensorHom_assoc]
  have hu := congrArg MonoidalClosed.uncurry hc
  rw [MonoidalClosed.uncurry_natural_left, uncurry_comp] at hu
  simpa only [Category.assoc] using hu

omit [BraidedCategory V] [MonoidalClosed V] [EnrichedCategory V C] in
private theorem reassociate_weight {U U' U'' H K X : V}
    (r : U ⊗ H ⟶ U') (s : U' ⊗ K ⟶ U'') :
    U ◁ (α_ H K X).inv ≫ (α_ U (H ⊗ K) X).inv ≫
        (α_ U H K).inv ▷ X ≫ (r ▷ K) ▷ X ≫ s ▷ X =
      (α_ U H (K ⊗ X)).inv ≫ r ▷ (K ⊗ X) ≫
        (α_ U' K X).inv ≫ s ▷ X := by
  have hp : U ◁ (α_ H K X).inv ≫ (α_ U (H ⊗ K) X).inv ≫
      (α_ U H K).inv ▷ X =
        (α_ U H (K ⊗ X)).inv ≫ (α_ (U ⊗ H) K X).inv := by
    monoidal
  calc
    _ = (U ◁ (α_ H K X).inv ≫ (α_ U (H ⊗ K) X).inv ≫
          (α_ U H K).inv ▷ X) ≫ (r ▷ K) ▷ X ≫ s ▷ X := by
      simp only [Category.assoc]
    _ = ((α_ U H (K ⊗ X)).inv ≫ (α_ (U ⊗ H) K X).inv) ≫
        (r ▷ K) ▷ X ≫ s ▷ X :=
      congrArg (fun f => f ≫ (r ▷ K) ▷ X ≫ s ▷ X) hp
    _ = _ := by
      rw [Category.assoc, ← associator_inv_naturality_left_assoc]

omit [MonoidalClosed V] [EnrichedCategory V C] in
private theorem face0_comp_of_weight {U U' U'' K L X : V}
    (p : U ⊗ (K ⊗ L) ⟶ U'') (r : U ⊗ L ⟶ U') (t : U' ⊗ K ⟶ U'')
    (hp : U ◁ (β_ L K).hom ≫ p = (α_ U L K).inv ≫ r ▷ K ≫ t) :
    U ◁ relationShuffle K L X ≫ (α_ U (K ⊗ L) X).inv ≫ p ▷ X =
      (α_ U L (K ⊗ X)).inv ≫ r ▷ (K ⊗ X) ≫ (α_ U' K X).inv ≫ t ▷ X := by
  dsimp only [relationShuffle]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc]
  rw [← comp_whiskerRight, hp]
  simp only [comp_whiskerRight]
  exact reassociate_weight r t

/-- The weight face of a composite factors through its two full parameter faces. -/
@[reassoc]
theorem face0Along_comp (W : EnrichedFunctor V Cᵒᵖ V)
    (F : EnrichedFunctor V C V) {x y z : C} {K L : V}
    (h : K ⟶ (x ⟶[V] y)) (k : L ⟶ (y ⟶[V] z)) :
    W.obj (op z) ◁ relationShuffle K L (F.obj x) ≫
        face0Along W F ((h ⊗ₘ k) ≫ eComp V x y z) =
      (α_ (W.obj (op z)) L (K ⊗ F.obj x)).inv ≫
        (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)) ⊗ₘ
          𝟙 (K ⊗ F.obj x)) ≫ face0Along W F h := by
  dsimp only [face0Along]
  simp only [tensorHom_id]
  exact face0_comp_of_weight
    (MonoidalClosed.uncurry (((h ⊗ₘ k) ≫ eComp V x y z) ≫ W.map (op z) (op x)))
    (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)))
    (MonoidalClosed.uncurry (h ≫ W.map (op y) (op x)))
    (weightAlong_comp W h k)

omit [BraidedCategory V] [MonoidalClosed V] [EnrichedCategory V C] in
/-- A weight action commutes with the independent diagram map. -/
@[reassoc]
theorem weight_diagram_exchange {U U' L X Y : V}
    (r : U ⊗ L ⟶ U') (s : X ⟶ Y) :
    (α_ U L X).inv ≫ (r ⊗ₘ 𝟙 X) ≫ U' ◁ s =
      U ◁ (L ◁ s) ≫ (α_ U L Y).inv ≫ (r ⊗ₘ 𝟙 Y) := by
  simp only [tensorHom_id]
  rw [← whisker_exchange]
  rw [← associator_inv_naturality_right_assoc]

/-- Balancing at two arbitrary Hom parameters implies balancing at their composite. -/
theorem balancedAlong_comp (W : EnrichedFunctor V Cᵒᵖ V)
    (F : EnrichedFunctor V C V) {x y z : C} {K L X : V}
    (h : K ⟶ (x ⟶[V] y)) (k : L ⟶ (y ⟶[V] z))
    (qx : objects W F x ⟶ X) (qy : objects W F y ⟶ X) (qz : objects W F z ⟶ X)
    (hh : face0Along W F h ≫ qx = face1Along W F h ≫ qy)
    (hk : face0Along W F k ≫ qy = face1Along W F k ≫ qz) :
    face0Along W F ((h ⊗ₘ k) ≫ eComp V x y z) ≫ qx =
      face1Along W F ((h ⊗ₘ k) ≫ eComp V x y z) ≫ qz := by
  let P : W.obj (op z) ⊗ (L ⊗ (K ⊗ F.obj x)) ⟶
      W.obj (op y) ⊗ (K ⊗ F.obj x) :=
    (α_ (W.obj (op z)) L (K ⊗ F.obj x)).inv ≫
      (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)) ⊗ₘ 𝟙 (K ⊗ F.obj x))
  let Q : W.obj (op z) ⊗ (L ⊗ (K ⊗ F.obj x)) ⟶
      W.obj (op z) ⊗ (L ⊗ F.obj y) :=
    W.obj (op z) ◁ (L ◁ actionAlong F h)
  let c : K ⊗ L ⟶ (x ⟶[V] z) := (h ⊗ₘ k) ≫ eComp V x y z
  let pre := W.obj (op z) ◁ relationShuffle K L (F.obj x)
  have hp : pre ≫ face0Along W F c = P ≫ face0Along W F h :=
    (face0Along_comp W F h k).trans
      (Category.assoc
        (α_ (W.obj (op z)) L (K ⊗ F.obj x)).inv
        (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)) ⊗ₘ 𝟙 (K ⊗ F.obj x))
        (face0Along W F h)).symm
  have he : P ≫ face1Along W F h = Q ≫ face0Along W F k :=
    (Category.assoc
      (α_ (W.obj (op z)) L (K ⊗ F.obj x)).inv
      (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y)) ⊗ₘ 𝟙 (K ⊗ F.obj x))
      (W.obj (op y) ◁ actionAlong F h)).trans
      (weight_diagram_exchange
        (MonoidalClosed.uncurry (k ≫ W.map (op z) (op y))) (actionAlong F h))
  have hd : Q ≫ face1Along W F k = pre ≫ face1Along W F c := by
    change W.obj (op z) ◁ (L ◁ actionAlong F h) ≫ W.obj (op z) ◁ actionAlong F k =
      W.obj (op z) ◁ relationShuffle K L (F.obj x) ≫ W.obj (op z) ◁ actionAlong F c
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    exact congrArg (fun f => W.obj (op z) ◁ f) (actionAlong_comp F h k).symm
  apply (cancel_epi pre).1
  calc
    pre ≫ (face0Along W F c ≫ qx) = (pre ≫ face0Along W F c) ≫ qx :=
      (Category.assoc _ _ _).symm
    _ = (P ≫ face0Along W F h) ≫ qx := congrArg (fun f => f ≫ qx) hp
    _ = P ≫ (face0Along W F h ≫ qx) := Category.assoc _ _ _
    _ = P ≫ (face1Along W F h ≫ qy) := congrArg (fun f => P ≫ f) hh
    _ = (P ≫ face1Along W F h) ≫ qy := (Category.assoc _ _ _).symm
    _ = (Q ≫ face0Along W F k) ≫ qy := congrArg (fun f => f ≫ qy) he
    _ = Q ≫ (face0Along W F k ≫ qy) := Category.assoc _ _ _
    _ = Q ≫ (face1Along W F k ≫ qz) := congrArg (fun f => Q ≫ f) hk
    _ = (Q ≫ face1Along W F k) ≫ qz := (Category.assoc _ _ _).symm
    _ = (pre ≫ face1Along W F c) ≫ qz := congrArg (fun f => f ≫ qz) hd
    _ = pre ≫ (face1Along W F c ≫ qz) := Category.assoc _ _ _

end CategoryTheory.Enriched.weightedCoend
