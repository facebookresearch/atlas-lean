/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteRootTowers

/-!
# Compatible families in finite stack fibres

A fibre of the tower can be described in stack coordinates or in root coordinates.
Both descriptions use the same category of families, with one comparison along each
divisibility relation. Its morphisms are componentwise commuting squares.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

open _root_.CategoryTheory FiniteRootTowers

universe v u

/-- The fibre categories and the comparisons appearing in the equations for a family. -/
structure FamilyDiagram where
  /-- The category at the positive exponent `n`. -/
  cat : Exponent → Cat.{v, u}
  /-- Restriction from degree `m` to a divisor `n`. -/
  res : ∀ {n m : Exponent}, n.val ∣ m.val → cat m ⥤ cat n
  /-- Comparison of self-restriction with the identity. -/
  unit : ∀ n : Exponent, res (dvd_refl n.val) ≅ 𝟭 (cat n)
  /-- Comparison of two successive restrictions with their composite restriction. -/
  comp : ∀ {n m k : Exponent} (h : n.val ∣ m.val) (j : m.val ∣ k.val),
    res j ⋙ res h ≅ res (dvd_trans h j)

namespace FamilyDiagram

variable (B : FamilyDiagram.{v, u})

/-- A family together with its comparison maps, satisfying the unit and composition laws. -/
structure Family where
  /-- The object at each exponent. -/
  obj : ∀ n, B.cat n
  /-- Comparison with the restriction of a higher-degree object. -/
  link : ∀ {n m : Exponent} (h : n.val ∣ m.val), obj n ⟶ (B.res h).obj (obj m)
  /-- Self-comparison agrees with the unit of the diagram. -/
  unit : ∀ n, link (dvd_refl n.val) ≫ (B.unit n).hom.app (obj n) = 𝟙 _
  /-- Direct and two-step comparison agree after the diagram's compositor. -/
  comp : ∀ {n m k : Exponent} (h : n.val ∣ m.val) (j : m.val ∣ k.val),
    link h ≫ (B.res h).map (link j) ≫ (B.comp h j).hom.app (obj k) = link (dvd_trans h j)

variable {B}

/-- Maps of families commute with every transition. -/
structure Arrow (P Q : B.Family) where
  /-- The map at each exponent. -/
  app : ∀ n, P.obj n ⟶ Q.obj n
  /-- Each link commutes with the component maps. -/
  comm : ∀ {n m : Exponent} (h : n.val ∣ m.val),
    app n ≫ Q.link h = P.link h ≫ (B.res h).map (app m)

/-- A morphism of families is determined by its component maps. -/
theorem Arrow.ext {P Q : B.Family} {f g : Arrow P Q} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance familyCategory : Category.{v} B.Family where
  Hom := Arrow
  id P := ⟨fun n ↦ 𝟙 (P.obj n), by intros; simp⟩
  comp f g := ⟨fun n ↦ f.app n ≫ g.app n, by
    intro n m h
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc, Functor.map_comp]⟩
  id_comp f := Arrow.ext (funext fun _ ↦ Category.id_comp _)
  comp_id f := Arrow.ext (funext fun _ ↦ Category.comp_id _)
  assoc f g h := Arrow.ext (funext fun _ ↦ Category.assoc _ _ _)

/-- Reading off one level of a compatible family. -/
def eval (n : Exponent) : B.Family ⥤ B.cat n where
  obj P := P.obj n
  map f := f.app n

/-- Component isomorphisms assemble to an isomorphism of families when the forward
components commute with transitions. -/
def familyIso {P Q : B.Family} (e : ∀ n, P.obj n ≅ Q.obj n)
    (w : ∀ {n m : Exponent} (h : n.val ∣ m.val),
      (e n).hom ≫ Q.link h = P.link h ≫ (B.res h).map (e m).hom) : P ≅ Q where
  hom := ⟨fun n ↦ (e n).hom, w⟩
  inv := ⟨fun n ↦ (e n).inv, by
    intro n m h
    apply (cancel_epi (e n).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, w, Category.assoc, ← Functor.map_comp]
    simp⟩
  hom_inv_id := Arrow.ext (funext fun n ↦ (e n).hom_inv_id)
  inv_hom_id := Arrow.ext (funext fun n ↦ (e n).inv_hom_id)

/-- If every finite fibre is a groupoid, componentwise inversion makes families a groupoid. -/
instance familyIsGroupoid [∀ n, IsGroupoid (B.cat n)] : IsGroupoid B.Family where
  all_isIso f := (familyIso (fun n ↦ asIso (f.app n)) (fun h ↦ f.comm h)).isIso_hom

universe v' u'

/-- A map of fibre diagrams: the functors on levels commute with the transition functors
up to isomorphism, compatibly with the two equations imposed on families. -/
structure Change (B : FamilyDiagram.{v, u}) (C : FamilyDiagram.{v', u'}) where
  /-- The functor at each degree. -/
  app : ∀ n, B.cat n ⥤ C.cat n
  /-- Comparison between the two ways of changing coordinates and restricting. -/
  square : ∀ {n m : Exponent} (h : n.val ∣ m.val), B.res h ⋙ app n ≅ app m ⋙ C.res h
  /-- The square for a self-restriction respects the unit comparisons. -/
  unit : ∀ n (x : B.cat n),
    (square (dvd_refl n.val)).hom.app x ≫ (C.unit n).hom.app ((app n).obj x) =
      (app n).map ((B.unit n).hom.app x)
  /-- The composite square agrees with the two successive squares, up to the compositors. -/
  comp : ∀ {n m k : Exponent} (h : n.val ∣ m.val) (j : m.val ∣ k.val) (x : B.cat k),
    (square h).hom.app ((B.res j).obj x) ≫ (C.res h).map ((square j).hom.app x) ≫
      (C.comp h j).hom.app ((app k).obj x) =
    (app n).map ((B.comp h j).hom.app x) ≫ (square (dvd_trans h j)).hom.app x

namespace Change

variable {C : FamilyDiagram.{v', u'}} (L : Change B C)

/-- The image of a compatible family pastes the naturality square onto each link. -/
def send (P : B.Family) : C.Family where
  obj n := (L.app n).obj (P.obj n)
  link h := (L.app _).map (P.link h) ≫ (L.square h).hom.app _
  unit n := by
    rw [Category.assoc, L.unit, ← Functor.map_comp, P.unit, CategoryTheory.Functor.map_id]
  comp {n m k} h j := by
    have nat := (L.square h).hom.naturality (P.link j)
    dsimp only [Functor.comp_map] at nat
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% nat, L.comp, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, P.comp]

/-- Levelwise action of a change of coordinates or a change of base. -/
def mapFamily : B.Family ⥤ C.Family where
  obj := L.send
  map f := ⟨fun n ↦ (L.app n).map (f.app n), by
    intro n m h
    dsimp only [send]
    rw [← Functor.map_comp_assoc, f.comm, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((L.square h).hom.naturality (f.app m))⟩
  map_id P := Arrow.ext (funext fun n ↦ (L.app n).map_id _)
  map_comp f g := Arrow.ext (funext fun n ↦ (L.app n).map_comp _ _)

end Change
end FamilyDiagram
end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
