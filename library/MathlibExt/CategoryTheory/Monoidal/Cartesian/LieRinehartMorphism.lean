/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehart

/-!
# Morphisms of internal Lie–Rinehart algebras

Fix an internal ring map `i : R ⟶ A` into a commutative ring object in a braided cartesian
monoidal category. An arrow of `LieRinehartObjCat i` is an internal `A`-linear map that preserves
the bracket and acts over the identity on the functions in the anchor square. The squares are
equivalent to the corresponding laws at every parameter object: projections recover the
squares, and pairing gives substitution into them. The functor forgetting to internal
`A`-modules and the functor forgetting to ambient carriers are both faithful.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A]

/-- A bundled internal Lie–Rinehart algebra over a fixed internal ring map `i : R ⟶ A` into a
commutative ring object: an internal `A`-module, a bracket and an anchor satisfying
`IsLieRinehartAlgebra i`. -/
structure LieRinehartObjCat (i : R ⟶ A) [IsRingHom i] where
  /-- The underlying internal `A`-module. -/
  carrier : ModuleObjCat A
  /-- The internal bracket on pairs of sections. -/
  bracket : carrier.X ⊗ carrier.X ⟶ carrier.X
  /-- The action of a section on a function. -/
  anchor : carrier.X ⊗ A ⟶ A
  /-- The Lie–Rinehart laws, including the vanishing of the anchor on the image of `R`. -/
  laws : IsLieRinehartAlgebra i carrier.X bracket anchor

namespace LieRinehartObjCat

variable {i : R ⟶ A} [IsRingHom i] {L M N : LieRinehartObjCat i}

/-- Construct an internal Lie–Rinehart algebra from the ten ring equations and the equation
saying that the anchor vanishes on the image of `R`. The module, bracket and anchor are
unchanged. -/
def ofEquations (carrier : ModuleObjCat A) (bracket : carrier.X ⊗ carrier.X ⟶ carrier.X)
    (anchor : carrier.X ⊗ A ⟶ A) (laws : LieRinehartEquations carrier.X bracket anchor)
    (anchor_scalars : lift (fst carrier.X R) (snd carrier.X R ≫ i) ≫ anchor = 0) :
    LieRinehartObjCat i where
  carrier := carrier
  bracket := bracket
  anchor := anchor
  laws := (isLieRinehartAlgebra_iff i _ _ _).2 ⟨laws, anchor_scalars⟩

/-- A morphism over fixed `i : R ⟶ A` is an internal `A`-linear map `f` satisfying the bracket
square `[−,−]_L ≫ f = (f ⊗ₘ f) ≫ [−,−]_M` and the anchor square
`anchor_L = (f ⊗ₘ 𝟙 A) ≫ anchor_M`. -/
structure Hom (L M : LieRinehartObjCat i) where
  /-- The underlying internal `A`-linear map. -/
  linear : L.carrier ⟶ M.carrier
  /-- Preservation of the bracket as a square of internal morphisms. -/
  map_bracket : L.bracket ≫ linear.hom = (linear.hom ⊗ₘ linear.hom) ≫ M.bracket
  /-- Preservation of the anchor with the identity map on `A`. -/
  map_anchor : L.anchor = (linear.hom ⊗ₘ 𝟙 A) ≫ M.anchor

/-- For an internal `A`-linear map `f` between internal Lie–Rinehart algebras over the same
`i : R ⟶ A`, the bracket and anchor squares hold iff postcomposition with `f` preserves the
bracket and the action on functions at every common parameter object `T`. -/
theorem hom_squares_iff_pointLaws (f : L.carrier ⟶ M.carrier) :
    (L.bracket ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ M.bracket ∧
      L.anchor = (f.hom ⊗ₘ 𝟙 A) ≫ M.anchor) ↔
    (∀ (T : C) (x y : T ⟶ L.carrier.X),
      lift x y ≫ L.bracket ≫ f.hom = lift (x ≫ f.hom) (y ≫ f.hom) ≫ M.bracket) ∧
    (∀ (T : C) (x : T ⟶ L.carrier.X) (a : T ⟶ A),
      lift x a ≫ L.anchor = lift (x ≫ f.hom) a ≫ M.anchor) := by
  constructor
  · rintro ⟨bracketSquare, anchorSquare⟩
    constructor
    · intro T x y
      simpa only [lift_map_assoc] using lift x y ≫= bracketSquare
    · intro T x a
      simpa only [lift_map_assoc, Category.comp_id] using lift x a ≫= anchorSquare
  · rintro ⟨mapBracket, mapAnchor⟩
    constructor
    · simpa only [lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] using
        mapBracket _ (fst _ _) (snd _ _)
    · simpa only [lift_fst_snd, Category.id_comp, ← lift_fst_comp_snd_comp, Category.comp_id] using
        mapAnchor _ (fst _ _) (snd _ _)

namespace Hom

/-- Equip an internal `A`-linear map with its bracket and anchor squares by checking the two
preservation laws at every parameter object. -/
def ofPointLaws (f : L.carrier ⟶ M.carrier)
    (mapBracket : ∀ (T : C) (x y : T ⟶ L.carrier.X),
      lift x y ≫ L.bracket ≫ f.hom = lift (x ≫ f.hom) (y ≫ f.hom) ≫ M.bracket)
    (mapAnchor : ∀ (T : C) (x : T ⟶ L.carrier.X) (a : T ⟶ A),
      lift x a ≫ L.anchor = lift (x ≫ f.hom) a ≫ M.anchor) : Hom L M :=
  let squares := (hom_squares_iff_pointLaws f).2 ⟨mapBracket, mapAnchor⟩
  ⟨f, squares.1, squares.2⟩

/-- A morphism preserves the bracket of generalized sections at every parameter object. -/
lemma map_bracket_apply (f : Hom L M) {T : C} (x y : T ⟶ L.carrier.X) :
    lift x y ≫ L.bracket ≫ f.linear.hom =
      lift (x ≫ f.linear.hom) (y ≫ f.linear.hom) ≫ M.bracket :=
  (hom_squares_iff_pointLaws f.linear).1 ⟨f.map_bracket, f.map_anchor⟩ |>.1 T x y

/-- A morphism preserves the action of generalized sections on generalized functions at every
parameter object, without changing the function. -/
lemma map_anchor_apply (f : Hom L M) {T : C} (x : T ⟶ L.carrier.X) (a : T ⟶ A) :
    lift x a ≫ L.anchor = lift (x ≫ f.linear.hom) a ≫ M.anchor :=
  (hom_squares_iff_pointLaws f.linear).1 ⟨f.map_bracket, f.map_anchor⟩ |>.2 T x a

/-- The identity internal `A`-linear map preserves the bracket and anchor. -/
def id (L : LieRinehartObjCat i) : Hom L L where
  linear := 𝟙 L.carrier
  map_bracket := by simp
  map_anchor := by simp

/-- Compose the underlying internal `A`-linear maps and paste their bracket and anchor squares. -/
def comp (f : Hom L M) (g : Hom M N) : Hom L N where
  linear := f.linear ≫ g.linear
  map_bracket := by
    rw [ModuleObjCat.comp_hom, ← Category.assoc, f.map_bracket, Category.assoc, g.map_bracket,
      ← Category.assoc, tensorHom_comp_tensorHom]
  map_anchor := by
    rw [ModuleObjCat.comp_hom, f.map_anchor, g.map_anchor, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.comp_id]

/-- Two internal Lie–Rinehart morphisms with the same underlying internal linear map are equal. -/
lemma ext_linear {f g : Hom L M} (h : f.linear = g.linear) : f = g := by
  cases f
  cases g
  cases h
  rfl

end Hom

/-- Internal Lie–Rinehart algebras over `i : R ⟶ A` form a category with identities and
composition inherited from internal `A`-modules. -/
instance : Category (LieRinehartObjCat i) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext_linear (Category.id_comp f.linear)
  comp_id f := Hom.ext_linear (Category.comp_id f.linear)
  assoc f g h := Hom.ext_linear (Category.assoc f.linear g.linear h.linear)

@[simp]
lemma id_linear (L : LieRinehartObjCat i) : (𝟙 L : L ⟶ L).linear = 𝟙 L.carrier := rfl

@[simp]
lemma comp_linear (f : L ⟶ M) (g : M ⟶ N) : (f ≫ g).linear = f.linear ≫ g.linear := rfl

/-- Internal Lie–Rinehart morphisms are determined by their underlying ambient maps. -/
@[ext]
lemma hom_ext {f g : L ⟶ M} (h : f.linear.hom = g.linear.hom) : f = g :=
  Hom.ext_linear (ModuleObjCat.hom_ext h)

/-- Forget the bracket and anchor, retaining the internal `A`-module and internal `A`-linear map. -/
@[simps]
def forgetToModule (i : R ⟶ A) [IsRingHom i] : LieRinehartObjCat i ⥤ ModuleObjCat A where
  obj L := L.carrier
  map f := f.linear
  map_id := id_linear
  map_comp := comp_linear

instance : (forgetToModule i).Faithful where
  map_injective := Hom.ext_linear

/-- Forget an internal Lie–Rinehart algebra to its ambient carrier and a morphism to its ambient
map. -/
def forget (i : R ⟶ A) [IsRingHom i] : LieRinehartObjCat i ⥤ C :=
  forgetToModule i ⋙ ModuleObjCat.forget A

instance : (forget i).Faithful := by
  unfold forget
  infer_instance

end LieRinehartObjCat

end CategoryTheory
