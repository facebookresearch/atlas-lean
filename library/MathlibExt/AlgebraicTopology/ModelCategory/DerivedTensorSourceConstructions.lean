/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCriteria
public import Mathlib.CategoryTheory.Localization.Bifunctor

/-!
# Tensor on the homotopy category

Let `C` be a model category with a monoidal structure, and let `d` be functorial cofibrant
replacement with natural trivial-fibration counit `q`. The tensor criteria require tensor
cofibrancy and preservation of weak equivalences between cofibrant objects in each variable,
together with a two-sided unit-replacement witness.

The bifunctor `(X,Y) ↦ π(QX ⊗ QY)` inverts weak equivalences in both variables and therefore
descends to the canonical localization `Ho`. When `X` and `Y` are cofibrant, the tensor of their
replacement counits gives an isomorphism from the derived tensor to `π(X ⊗ Y)`.

See Hovey, *Model Categories*, Proposition 4.3.1 and Theorem 4.3.2.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor
open scoped MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

omit [TensorCriteria C] in
/-- The bifunctor sending `(X,Y)` to `QX ⊗ QY`, with `Q` applied to each input map. -/
def replacedTensor (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ C :=
  d.Q ⋙ curriedTensor C ⋙ (whiskeringLeft C C C).obj d.Q

omit [TensorCriteria C] in
/-- The bifunctor `(X,Y) ↦ π(QX ⊗ QY)` in the weak-equivalence localization. -/
def raw (d : CofibrantReplacementData (C := C)) : C ⥤ C ⥤ Ho :=
  replacedTensor d ⋙ (whiskeringRight C C Ho).obj π

omit [TensorCriteria C] in
/-- The value of the projected replacement tensor is `π(QX ⊗ QY)`. -/
theorem raw_obj (d : CofibrantReplacementData (C := C)) (X Y : C) :
    ((raw d).obj X).obj Y = (π).obj (d.Q.obj X ⊗ d.Q.obj Y) := rfl

omit [TensorCriteria C] in
/-- The first-variable map induced by `f` is `π(Qf ▷ QY)`. -/
theorem raw_map_left (d : CofibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) :
    ((raw d).map f).app Y = (π).map (d.Q.map f ▷ d.Q.obj Y) := rfl

omit [TensorCriteria C] in
/-- The second-variable map induced by `g` is `π(QX ◁ Qg)`. -/
theorem raw_map_right (d : CofibrantReplacementData (C := C))
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((raw d).obj X).map g = (π).map (d.Q.obj X ◁ d.Q.map g) := rfl

/-- Tensor criteria and cofibrant replacement make the projected replacement tensor invert weak
equivalences in both variables. -/
theorem raw_inverts (d : CofibrantReplacementData (C := C)) :
    MorphismProperty.IsInvertedBy₂ (weakEquivalences C) (weakEquivalences C) (raw d) := by
  rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩ ⟨hf, hg⟩
  let _ : IsCofibrant (d.Q.obj X) := d.q_cofibrant X
  let _ : IsCofibrant (d.Q.obj X') := d.q_cofibrant X'
  let _ : IsCofibrant (d.Q.obj Y) := d.q_cofibrant Y
  let _ : IsCofibrant (d.Q.obj Y') := d.q_cofibrant Y'
  let _ : WeakEquivalence (d.Q.map f) := (weakEquivalence_iff _).mpr (d.q_map_weak f hf)
  let _ : WeakEquivalence (d.Q.map g) := (weakEquivalence_iff _).mpr (d.q_map_weak g hg)
  let pp := (inferInstance : TensorCriteria C)
  let _ : WeakEquivalence (d.Q.map f ▷ d.Q.obj Y) :=
    pp.whiskerRight_weakEquivalence_of_cofibrant (d.Q.map f) (d.Q.obj Y)
  let _ : WeakEquivalence (d.Q.obj X' ◁ d.Q.map g) :=
    pp.whiskerLeft_weakEquivalence_of_cofibrant (d.Q.obj X') (d.Q.map g)
  change IsIso ((π).map (d.Q.map f ▷ d.Q.obj Y) ≫ (π).map (d.Q.obj X' ◁ d.Q.map g))
  rw [← (π).map_comp]
  exact Localization.inverts (π) (weakEquivalences C) _ WeakEquivalence.mem

/-- The tensor bifunctor on `Ho` obtained by localizing `π(QX ⊗ QY)` in both variables. -/
def tensor (d : CofibrantReplacementData (C := C)) : Ho ⥤ Ho ⥤ Ho :=
  Localization.lift₂ (raw d) (raw_inverts d) π π

/-- The descended tensor and projected replacement tensor satisfy the two-variable localization
lifting property. -/
instance tensorLifting (d : CofibrantReplacementData (C := C)) :
    Localization.Lifting₂ π π (weakEquivalences C) (weakEquivalences C) (raw d) (tensor d) :=
  inferInstanceAs (Localization.Lifting₂ π π _ _ _ (Localization.lift₂ (raw d) (raw_inverts d) π π))

/-- The natural isomorphism identifying the derived tensor after both localization projections
with `π(QX ⊗ QY)`. -/
def projectionIso (d : CofibrantReplacementData (C := C)) :
    (((whiskeringLeft₂ Ho).obj π).obj π).obj (tensor d) ≅ raw d :=
  Localization.Lifting₂.iso π π (weakEquivalences C) (weakEquivalences C) (raw d) (tensor d)

/-- The component isomorphism from the derived tensor of `πX,πY` to `π(QX ⊗ QY)`. -/
def comparison (d : CofibrantReplacementData (C := C)) (X Y : C) :
    ((tensor d).obj ((π).obj X)).obj ((π).obj Y) ≅ (π).obj (d.Q.obj X ⊗ d.Q.obj Y) :=
  ((evaluation C Ho).obj Y).mapIso ((projectionIso d).app X)

/-- The derived-to-replacement comparison is natural in an arbitrary first-variable map `f`. -/
theorem comparison_naturality_left (d : CofibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) :
    ((tensor d).map ((π).map f)).app ((π).obj Y) ≫ (comparison d X' Y).hom =
      (comparison d X Y).hom ≫ (π).map (d.Q.map f ▷ d.Q.obj Y) :=
  congrArg (fun a => a.app Y) ((projectionIso d).hom.naturality f)

/-- The derived-to-replacement comparison is natural in an arbitrary second-variable map `g`. -/
theorem comparison_naturality_right (d : CofibrantReplacementData (C := C))
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((tensor d).obj ((π).obj X)).map ((π).map g) ≫ (comparison d X Y').hom =
      (comparison d X Y).hom ≫ (π).map (d.Q.obj X ◁ d.Q.map g) :=
  ((projectionIso d).hom.app X).naturality g

/-- The inverse derived-to-replacement comparison is natural in the first variable. -/
theorem comparison_inv_naturality_left (d : CofibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) :
    (π).map (d.Q.map f ▷ d.Q.obj Y) ≫ (comparison d X' Y).inv =
      (comparison d X Y).inv ≫ ((tensor d).map ((π).map f)).app ((π).obj Y) :=
  congrArg (fun a => a.app Y) ((projectionIso d).inv.naturality f)

/-- The inverse derived-to-replacement comparison is natural in the second variable. -/
theorem comparison_inv_naturality_right (d : CofibrantReplacementData (C := C))
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (π).map (d.Q.obj X ◁ d.Q.map g) ≫ (comparison d X Y').inv =
      (comparison d X Y).inv ≫ ((tensor d).obj ((π).obj X)).map ((π).map g) :=
  ((projectionIso d).inv.app X).naturality g

omit [TensorCriteria C] in
/-- The projected tensor of replacement counits `π(qX ⊗ qY)`. Under `TensorCriteria C`,
this map is invertible when both `X` and `Y` are cofibrant
(`cofibrantComparisonMap_isIso`). -/
def cofibrantComparisonMap (d : CofibrantReplacementData (C := C)) (X Y : C) :
    (π).obj (d.Q.obj X ⊗ d.Q.obj Y) ⟶ (π).obj (X ⊗ Y) :=
  (π).map (d.q.app X ⊗ₘ d.q.app Y)

/-- For cofibrant `X` and `Y`, tensor criteria make `qX ⊗ qY` a weak equivalence, so its image
in `Ho` is invertible. -/
theorem cofibrantComparisonMap_isIso (d : CofibrantReplacementData (C := C))
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] : IsIso (cofibrantComparisonMap d X Y) := by
  let _ : IsCofibrant (d.Q.obj X) := d.q_cofibrant X
  let _ : IsCofibrant (d.Q.obj Y) := d.q_cofibrant Y
  let qX : d.Q.obj X ⟶ X := d.q.app X
  let qY : d.Q.obj Y ⟶ Y := d.q.app Y
  let _ : WeakEquivalence qX := (weakEquivalence_iff _).mpr (d.q_trivialFibration X).2
  let _ : WeakEquivalence qY := (weakEquivalence_iff _).mpr (d.q_trivialFibration Y).2
  let pp := (inferInstance : TensorCriteria C)
  let _ : WeakEquivalence (qX ▷ d.Q.obj Y) :=
    pp.whiskerRight_weakEquivalence_of_cofibrant qX (d.Q.obj Y)
  let _ : WeakEquivalence (X ◁ qY) := pp.whiskerLeft_weakEquivalence_of_cofibrant X qY
  change IsIso ((π).map (qX ⊗ₘ qY))
  rw [tensorHom_def]
  exact Localization.inverts (π) (weakEquivalences C) _ WeakEquivalence.mem

/-- For cofibrant `X` and `Y`, the derived tensor of `πX,πY` is isomorphic to `π(X ⊗ Y)` via the
replacement counits. -/
def cofibrantComparison (d : CofibrantReplacementData (C := C))
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    ((tensor d).obj ((π).obj X)).obj ((π).obj Y) ≅ (π).obj (X ⊗ Y) := by
  let _ : IsIso (cofibrantComparisonMap d X Y) := cofibrantComparisonMap_isIso d X Y
  exact comparison d X Y ≪≫ asIso (cofibrantComparisonMap d X Y)

/-- For cofibrant `X` and `Y`, the computation isomorphism is the replacement-tensor comparison
followed by `π(qX ⊗ qY)`. -/
theorem cofibrantComparison_hom (d : CofibrantReplacementData (C := C))
    (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    (cofibrantComparison d X Y).hom =
      (comparison d X Y).hom ≫ (π).map (d.q.app X ⊗ₘ d.q.app Y) := rfl

omit [TensorCriteria C] in
/-- The projected counit-tensor map commutes with arbitrary maps in both variables. -/
theorem cofibrantComparisonMap_naturality (d : CofibrantReplacementData (C := C))
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (π).map (d.Q.map f ⊗ₘ d.Q.map g) ≫ cofibrantComparisonMap d X' Y' =
      cofibrantComparisonMap d X Y ≫ (π).map (f ⊗ₘ g) := by
  unfold cofibrantComparisonMap
  rw [← (π).map_comp, ← (π).map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  exact (π).congr_map (congrArg₂ (fun a b => a ⊗ₘ b) (d.q.naturality f) (d.q.naturality g))

end HomotopicalAlgebra.DerivedTensorSource
