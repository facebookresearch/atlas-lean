/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFanDescent
import MathlibExt.CategoryTheory.LocallyCartesianClosed.DiskJetFan
import MathlibExt.CategoryTheory.LocallyCartesianClosed.DiskJetRestriction
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Element-level clients of disk and jet functors in types

The fixture gives, for any function `p : Y → X`, a chosen pullback of types along `↾p` (pairs
`(s, y)` with `S.hom s = p y`, over `Y`) and a dependent product along `↾p` (sections over the
fibers of `p`, over `X`). With them:

* a jet along `Bool ⟶ Unit` that takes different values at the two points of its disk is
  uncurried pointwise;
* its restriction along `𝟙 Bool ≫ collapse = collapse`, with the fixture's models along `𝟙 Bool`
  instead of Mathlib's identity choice, is its value at the center, and the inverse of the
  comparison `jetBundle (𝟙 Bool) ≅ 𝟭` is the explicit constant-section map;
* restriction along the factorization `Fin 3 ⟶ Bool ⟶ Unit` keeps the values on a fiber of
  `Fin 3 ⟶ Bool` and lies over the image point;
* for the fan `Bool ← Bool × Bool → Bool`, the section transpose takes the value of the section
  at the second coordinate; comparisons between the fixture and Mathlib's cartesian chosen
  pullbacks are evaluated on elements in both directions; and restriction along the diagonal
  morphism of fans evaluates at the center.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetTypeTests

/-! ## Chosen pullbacks and dependent products of types -/

section Fixture

variable {X Y : Type} (p : Y → X)

/-- Points of the chosen pullback of `S` along `p`. -/
abbrev PB (S : Over X) : Type := {q : S.left × Y // S.hom q.1 = p q.2}

/-- Pullback along `p`: `S` goes to `PB p S` over `Y` by the second coordinate. -/
@[simps]
def pullbackFunctor : Over X ⥤ Over Y where
  obj S := Over.mk (↾(fun q : PB p S => q.1.2))
  map {S T} f := Over.homMk (↾(fun q : PB p S =>
    (⟨(f.left q.1.1, q.1.2), (types_congr_hom (Over.w f) q.1.1).trans q.2⟩ : PB p T))) rfl

/-- The adjunction `Over.map (↾p) ⊣ pullbackFunctor p`. -/
def mapPullbackAdj : Over.map (↾p) ⊣ pullbackFunctor p :=
  Adjunction.mkOfHomEquiv
    { homEquiv T S :=
        { toFun u := Over.homMk (↾(fun t =>
            (⟨(u.left t, T.hom t), types_congr_hom (Over.w u) t⟩ : PB p S))) rfl
          invFun v := Over.homMk (↾(fun t => (v.left t).1.1)) (by
            ext t
            exact (v.left t).2.trans (congrArg p (types_congr_hom (Over.w v) t)))
          left_inv u := by ext; rfl
          right_inv v := by
            ext t
            exact Subtype.ext (Prod.ext rfl (types_congr_hom (Over.w v) t).symm) }
      homEquiv_naturality_left_symm := by intros; ext; rfl
      homEquiv_naturality_right := by intros; ext; rfl }

/-- Sections of `E` over the fiber of `p` at `x`. -/
abbrev Sec (E : Over Y) (x : X) : Type :=
  {s : (y : Y) → p y = x → E.left // ∀ y h, E.hom (s y h) = y}

theorem sigma_sec_ext {E : Over Y} {r r' : Σ x, Sec p E x} (h₁ : r.1 = r'.1)
    (h₂ : ∀ y h h', r.2.1 y h = r'.2.1 y h') : r = r' := by
  rcases r with ⟨x, s, hs⟩
  rcases r' with ⟨x', s', hs'⟩
  obtain rfl : x = x' := h₁
  congr
  funext y h
  exact h₂ y h h

/-- The dependent product along `p`: `E` goes to the type of pairs of `x : X` and a section of
`E` over the fiber of `p` at `x`, over `X` by the first component. -/
@[simps]
def pushforwardFunctor : Over Y ⥤ Over X where
  obj E := Over.mk (↾(fun r : Σ x, Sec p E x => r.1))
  map {E F} g := Over.homMk (↾(fun r : Σ x, Sec p E x =>
    (⟨r.1, ⟨fun y h => g.left (r.2.1 y h),
      fun y h => (types_congr_hom (Over.w g) (r.2.1 y h)).trans (r.2.2 y h)⟩⟩ :
        Σ x, Sec p F x))) rfl

/-- The adjunction `pullbackFunctor p ⊣ pushforwardFunctor p`. -/
def pullbackPushforwardAdj : pullbackFunctor p ⊣ pushforwardFunctor p :=
  Adjunction.mkOfHomEquiv
    { homEquiv S E :=
        { toFun u := Over.homMk (↾(fun s =>
            (⟨S.hom s, ⟨fun y h => u.left ⟨(s, y), h.symm⟩,
              fun y h => types_congr_hom (Over.w u) ⟨(s, y), h.symm⟩⟩⟩ : Σ x, Sec p E x))) rfl
          invFun v := Over.homMk (↾(fun q : PB p S => (v.left q.1.1).2.1 q.1.2
              (q.2.symm.trans (types_congr_hom (Over.w v) q.1.1).symm))) (by
            ext q
            exact (v.left q.1.1).2.2 _ _)
          left_inv u := by ext; rfl
          right_inv v := by
            ext s
            exact sigma_sec_ext p (types_congr_hom (Over.w v) s).symm fun _ _ _ => rfl }
      homEquiv_naturality_left_symm := by intros; ext; rfl
      homEquiv_naturality_right := by intros; ext; rfl }

/-- The subtype model of chosen pullbacks along `↾p`. -/
@[instance_reducible]
def chosenPullbacks : ChosenPullbacksAlong (↾p : Y ⟶ X) :=
  ⟨pullbackFunctor p, mapPullbackAdj p⟩

/-- The section model of the pushforward along `↾p`. -/
@[instance_reducible]
def exponentiable : @ExponentiableMorphism Type _ Y X (↾p) (chosenPullbacks p) :=
  @ExponentiableMorphism.mk Type _ Y X (↾p) (chosenPullbacks p) (pushforwardFunctor p)
    (pullbackPushforwardAdj p)

end Fixture

/-- The subtype model of chosen pullbacks along `𝟙 Bool`, not Mathlib's identity choice. -/
@[instance_reducible]
def idPullbacks : ChosenPullbacksAlong (𝟙 (Bool : Type)) :=
  chosenPullbacks id

/-- The section model of the pushforward along `𝟙 Bool`. -/
@[instance_reducible]
def idExponentiable : @ExponentiableMorphism _ _ _ _ (𝟙 (Bool : Type)) idPullbacks :=
  exponentiable id

/-- `Bool × Bool` over `Bool` by the first projection: every fiber has two points. -/
abbrev E : Over (Bool : Type) := Over.mk (↾(Prod.fst : Bool × Bool → Bool))

/-- The point `true` of `Bool`, as an object over `Bool`. -/
abbrev S : Over (Bool : Type) := Over.mk (↾(fun _ : Unit => true))

/-! ## Jets along a morphism -/

section Slice

open DiskJet

attribute [local instance] chosenPullbacks exponentiable idPullbacks idExponentiable

/-- The map `Bool ⟶ Unit`. -/
abbrev collapse : Bool ⟶ Unit := ↾(fun _ => ())

/-- The section `y ↦ (y, !y)` of `E` over the single fiber of `collapse`. -/
def sec : Sec (fun _ : Bool => ()) E () := ⟨fun y _ => (y, !y), fun _ _ => rfl⟩

/-- The jet at `true` given by `sec`. -/
def jet : S ⟶ (jetBundle collapse).obj E :=
  Over.homMk (↾(fun _ => (⟨(⟨(), sec⟩, true), rfl⟩ :
    PB (fun _ : Bool => ()) ((pushforwardFunctor (fun _ : Bool => ())).obj E)))) rfl

-- The uncurried jet takes different values at the two points of the disk at `true`.
example : (((diskJetAdjunction collapse).homEquiv S E).symm jet).left ⟨((), false), rfl⟩ =
    (false, true) :=
  rfl

example : (((diskJetAdjunction collapse).homEquiv S E).symm jet).left ⟨((), true), rfl⟩ =
    (true, false) :=
  rfl

-- The counit evaluates the jet at its base point.
example : ((jet ≫ (ExponentiableMorphism.pullbackPushforwardAdj collapse).counit.app E).left ()) =
    (true, false) :=
  rfl

-- Order zero: the restricted jet lies over `true` and its value at the center is `(true, false)`.
example : ((jet ≫ (jetRestrictionOfFactorization (𝟙 Bool) collapse collapse
    (Category.id_comp _)).app E).left ()).1.1.1 = true :=
  rfl

example (h) : ((jet ≫ (jetRestrictionOfFactorization (𝟙 Bool) collapse collapse
    (Category.id_comp _)).app E).left ()).1.1.2.1 true h = (true, false) :=
  rfl

/-- The constant section at `e` over the fiber `{G.hom e}` of `𝟙 Bool`. -/
def idJetInv (G : Over (Bool : Type)) : G ⟶ (jetBundle (𝟙 (Bool : Type))).obj G :=
  Over.homMk (↾(fun e => (⟨(⟨G.hom e, ⟨fun _ _ => e, fun _ h => h.symm⟩⟩, G.hom e), rfl⟩ :
    PB id ((pushforwardFunctor id).obj G)))) rfl

-- The inverse comparison of order zero is the constant-section map.
theorem jetBundleIsoId_inv_app (G : Over (Bool : Type)) :
    (jetBundleIsoId (𝟙 (Bool : Type))).inv.app G = idJetInv G := by
  have h := (Iso.comp_inv_eq ((jetBundleIsoId (𝟙 (Bool : Type))).app G) (f := 𝟙 G)
    (g := idJetInv G)).mpr (by ext; rfl)
  simpa using h

-- So the order-zero restriction of `jet` is the constant section at its center value.
example : jet ≫ (jetRestrictionOfFactorization (𝟙 Bool) collapse collapse
    (Category.id_comp _)).app E = Over.homMk (↾(fun _ => (idJetInv E).left (true, false))) rfl := by
  rw [jetRestrictionOfFactorization_id_comp, NatTrans.comp_app, jetBundleIsoId_inv_app]
  rfl

/-- The map `Fin 3 ⟶ Bool` with fibers `{0, 1}` and `{2}`. -/
abbrev ηK : Fin 3 ⟶ Bool := ↾(fun i => decide (i = 2))

/-- The map `Fin 3 ⟶ Unit`. -/
abbrev η3 : Fin 3 ⟶ Unit := ↾(fun _ => ())

/-- `Fin 3 × Bool` over `Fin 3` by the first projection. -/
abbrev E3 : Over (Fin 3) := Over.mk (↾(Prod.fst : Fin 3 × Bool → Fin 3))

/-- The point `0` of `Fin 3`, as an object over `Fin 3`. -/
abbrev S3 : Over (Fin 3) := Over.mk (↾(fun _ : Unit => (0 : Fin 3)))

/-- The section `y ↦ (y, y = 1)` of `E3` over the single fiber of `η3`. -/
def sec3 : Sec (fun _ : Fin 3 => ()) E3 () := ⟨fun y _ => (y, decide (y = 1)), fun _ _ => rfl⟩

/-- The jet at `0` given by `sec3`. -/
def jet3 : S3 ⟶ (jetBundle η3).obj E3 :=
  Over.homMk (↾(fun _ => (⟨(⟨(), sec3⟩, 0), rfl⟩ :
    PB (fun _ : Fin 3 => ()) ((pushforwardFunctor (fun _ : Fin 3 => ())).obj E3)))) rfl

-- Restriction along `ηK ≫ collapse = η3` keeps the values at `0` and `1` and lies over `false`;
-- `2` is not in that fiber.
example : ((jet3 ≫ (jetRestrictionOfFactorization ηK collapse η3 rfl).app E3).left ()).1.1.1 =
    false :=
  rfl

example (h) : ((jet3 ≫ (jetRestrictionOfFactorization ηK collapse η3 rfl).app E3).left
    ()).1.1.2.1 1 h = (1, true) :=
  rfl

example (h) : ((jet3 ≫ (jetRestrictionOfFactorization ηK collapse η3 rfl).app E3).left
    ()).1.1.2.1 0 h = (0, false) :=
  rfl

example : ηK 2 ≠ false := by decide

end Slice

/-! ## Jets of a binary fan -/

section Fan

open DiskJetFan

/-- The fan `Bool ← Bool × Bool → Bool` by the two projections. -/
def pairFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (↾Prod.fst) (↾Prod.snd)

/-- The subtype model of chosen pullbacks along the first projection. -/
@[instance_reducible]
def fstSubtype : ChosenPullbacksAlong pairFan.fst :=
  chosenPullbacks Prod.fst

/-- The section model of the pushforward along the first projection. -/
@[instance_reducible]
def fstSections : @ExponentiableMorphism _ _ _ _ pairFan.fst fstSubtype :=
  exponentiable Prod.fst

/-- The subtype model of chosen pullbacks along the second projection. -/
@[instance_reducible]
def sndSubtype : ChosenPullbacksAlong pairFan.snd :=
  chosenPullbacks Prod.snd

/-- Mathlib's cartesian chosen pullbacks along the first projection. -/
@[instance_reducible]
def fstCartesian : ChosenPullbacksAlong pairFan.fst :=
  ChosenPullbacksAlong.cartesianMonoidalCategoryFst Bool Bool

/-- Mathlib's cartesian chosen pullbacks along the second projection. -/
@[instance_reducible]
def sndCartesian : ChosenPullbacksAlong pairFan.snd :=
  ChosenPullbacksAlong.cartesianMonoidalCategorySnd Bool Bool

/-- The section `b ↦ (b, b)` of `E`. -/
def σ : Over.mk (𝟙 (Bool : Type)) ⟶ E :=
  Over.homMk (↾(fun b => (b, b))) rfl

/-- The section transpose of `σ` at `S`, in the subtype models. -/
abbrev transposeSubtype :=
  @sectionTranspose _ _ _ pairFan fstSubtype fstSections sndSubtype E σ S

-- At the disk point `(true, false)` the transpose takes the value `σ false`, given by the second
-- coordinate.
example (h) : ((transposeSubtype.left ()).2.1 (true, false) h).1 =
    ((false, false), (true, false)) :=
  rfl

example (h) : ((transposeSubtype.left ()).2.1 (true, true) h).1 =
    ((true, true), (true, true)) :=
  rfl

-- Disk comparison between Mathlib's cartesian model and the subtype model, in both directions.
example : (((@diskIso _ _ _ pairFan pairFan fstSubtype fstCartesian (Iso.refl pairFan)).inv.app
    S).left ((), false)).1 = ((), (true, false)) :=
  rfl

example : ((@diskIso _ _ _ pairFan pairFan fstSubtype fstCartesian (Iso.refl pairFan)).hom.app
    S).left ⟨((), (true, false)), rfl⟩ = ((), false) :=
  rfl

/-- The jet comparison between the cartesian and subtype models along the second projection. -/
abbrev jetComparison :=
  @jetIso _ _ _ pairFan pairFan fstSubtype fstSections sndSubtype fstSubtype fstSections
    sndCartesian (Iso.refl pairFan)

-- The inverse component repackages the value `((false, false), (true, false))` of the subtype
-- model as the pair `(true, (false, false))` of the cartesian model.
example (h) : (((jetComparison.inv.app E).left (transposeSubtype.left ())).2.1 (true, false) h) =
    (true, (false, false)) :=
  rfl

-- The forward component takes it back.
example (h) : (((jetComparison.hom.app E).left ((jetComparison.inv.app E).left
    (transposeSubtype.left ()))).2.1 (true, false) h).1 = ((false, false), (true, false)) :=
  rfl

/-- The fan `Bool ← Bool → Bool` with both projections `𝟙 Bool`. -/
def diagFan : BinaryFan (Bool : Type) Bool :=
  BinaryFan.mk (𝟙 Bool) (𝟙 Bool)

/-- The diagonal `b ↦ (b, b)` as a morphism of fans `diagFan ⟶ pairFan`. -/
def diagHom : diagFan ⟶ pairFan :=
  BinaryFan.homMk (↾(fun b => (b, b))) rfl rfl

-- Restriction along the diagonal evaluates the transpose at the center `(true, true)`.
example (h) : ((((@jetMap _ _ _ diagFan pairFan idPullbacks idExponentiable idPullbacks
    fstSubtype fstSections sndSubtype diagHom).app E).left (transposeSubtype.left ())).2.1
      true h).1 = ((true, true), true) :=
  rfl

end Fan

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.DiskJetTypeTests
