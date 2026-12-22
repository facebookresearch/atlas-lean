/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Comonad.Cobar
public import MathlibExt.CategoryTheory.Monad.PowerOpposite
public import Mathlib.CategoryTheory.Monad.Types

/-!
# Labelled cobar, coalgebra transport and opposite structure clients

For G(X)=N×X, the counit forgets the label and comultiplication duplicates it. The identity
functor has right and left coactions inserting 100 and 7. Distinct labels detect all four
cofaces and both codegeneracies in degree two. The low-degree cosimplicial identities are
checked as equalities of actual functions. Doubling labels transports a coalgebra with label
7 to one with label 14; opposite structure maps retain their reversed directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Comonad CategoryTheory.Monad

namespace MathlibExtTest.CategoryTheory.Comonad.CobarClients

/-- Product with the label set. -/
def labelFunctor : Type ⥤ Type where
  obj X := ℕ × X
  map f := ↾fun p => (p.1, f p.2)
  map_id X := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- The product comonad whose comultiplication repeats its label. -/
def G : Comonad Type where
  toFunctor := labelFunctor
  ε := { app X := ↾Prod.snd, naturality X Y f := by ext p; rfl }
  δ := { app X := ↾fun p => (p.1, p), naturality X Y f := by ext p; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

/-- The right identity comodule inserts label 100. -/
def R : RightComodule G Type :=
  RightComodule.mk (𝟭 Type)
    { app X := ↾fun x => (100, x), naturality X Y f := by ext x; rfl }
    (fun X => by ext x; rfl) (fun X => by ext x; rfl)

/-- The left identity comodule inserts label 7. -/
def L : LeftComodule Type G :=
  LeftComodule.mk (𝟭 Type)
    { app X := ↾fun x => (7, x), naturality X Y f := by ext x; rfl }
    (fun X => by ext x; rfl) (fun X => by ext x; rfl)

/-- Cobar degree n evaluated at Bool. -/
abbrev X (n : ℕ) : Type := (cobarObj G R L n).obj Bool

/-- The actual coface evaluated at Bool. -/
noncomputable abbrev d (n : ℕ) (i : Fin (n + 2)) : X n ⟶ X (n + 1) :=
  cobarCofaceApp (G := G) (R := R) (L := L) n i Bool

/-- The actual codegeneracy evaluated at Bool. -/
noncomputable abbrev s (n : ℕ) (i : Fin (n + 1)) : X (n + 1) ⟶ X n :=
  (cobarCodegeneracy (G := G) (R := R) (L := L) n i).app Bool

example : d 2 0 (5, 6, true) = (100, 5, 6, true) := rfl
example : d 2 1 (5, 6, true) = (5, 5, 6, true) := rfl
example : d 2 2 (5, 6, true) = (5, 6, 6, true) := rfl
example : d 2 3 (5, 6, true) = (5, 6, 7, true) := rfl
example : s 1 0 (5, 6, true) = (6, true) := rfl
example : s 1 1 (5, 6, true) = (5, true) := rfl
example : d 2 1 (5, 6, true) ≠ (5, 6, 6, true) := by
  change ((5, 5, 6, true) : ℕ × (ℕ × (ℕ × Bool))) ≠ (5, 6, 6, true)
  decide

-- All coface–coface identities out of degrees zero and one.
example : d 0 0 ≫ d 1 1 = d 0 0 ≫ d 1 0 := rfl
example : d 0 0 ≫ d 1 2 = d 0 1 ≫ d 1 0 := rfl
example : d 0 1 ≫ d 1 2 = d 0 1 ≫ d 1 1 := rfl
example : d 1 0 ≫ d 2 1 = d 1 0 ≫ d 2 0 := rfl
example : d 1 0 ≫ d 2 2 = d 1 1 ≫ d 2 0 := rfl
example : d 1 0 ≫ d 2 3 = d 1 2 ≫ d 2 0 := rfl
example : d 1 1 ≫ d 2 2 = d 1 1 ≫ d 2 1 := rfl
example : d 1 1 ≫ d 2 3 = d 1 2 ≫ d 2 1 := rfl
example : d 1 2 ≫ d 2 3 = d 1 2 ≫ d 2 2 := rfl

-- All codegeneracy–coface identities in degrees zero and one.
example : d 0 0 ≫ s 0 0 = 𝟙 (X 0) := rfl
example : d 0 1 ≫ s 0 0 = 𝟙 (X 0) := rfl
example : d 1 0 ≫ s 1 0 = 𝟙 (X 1) := rfl
example : d 1 1 ≫ s 1 0 = 𝟙 (X 1) := rfl
example : d 1 2 ≫ s 1 0 = s 0 0 ≫ d 0 1 := rfl
example : d 1 0 ≫ s 1 1 = s 0 0 ≫ d 0 0 := rfl
example : d 1 1 ≫ s 1 1 = 𝟙 (X 1) := rfl
example : d 1 2 ≫ s 1 1 = 𝟙 (X 1) := rfl
example : s 1 0 ≫ s 0 0 = s 1 1 ≫ s 0 0 := rfl

/-- A comonad morphism that doubles each label. -/
def doubleLabel : G ⟶ G where
  toNatTrans :=
    { app X := ↾fun p => (2 * p.1, p.2), naturality X Y f := by ext p; rfl }
  app_ε X := by ext p; rfl
  app_δ X := by ext p; rfl

/-- The coalgebra with constant coaction label 7. -/
def seven : Coalgebra G where
  A := Bool
  a := ↾fun b => (7, b)
  counit := by ext b; rfl
  coassoc := by ext b; rfl

/-- Negation is a nonidentity morphism of the labelled coalgebra. -/
def flip : seven ⟶ seven where
  f := ↾not
  h := by ext b; rfl

example : ((coalgebraFunctorOfComonadHom doubleLabel).obj seven).a true =
    (14, true) := rfl
example : ((coalgebraFunctorOfComonadHom doubleLabel).map flip).f false = true := rfl
example : doubleLabel.app Bool (1, true) ≠ (1, true) := by
  change ((2, true) : ℕ × Bool) ≠ (1, true)
  decide

/-- The option monad supplies a nontrivial monad-side opposite client. -/
abbrev T : Monad Type := ofTypeMonad Option

example : ((Monad.op T).ε.app (Opposite.op Bool)).unop true = some true := rfl
example : ((Monad.op T).δ.app (Opposite.op Bool)).unop
    (some none : Option (Option Bool)) = none := rfl
example : ((Comonad.op G).η.app (Opposite.op Bool)).unop (5, true) = true := rfl
example : ((Comonad.op G).μ.app (Opposite.op Bool)).unop (5, true) = (5, 5, true) := rfl

example : (monadPowOpIso T 2).hom.app Bool
    (some none : Option (Option Bool)) = some none := rfl
example :
    (Comonad.cobarEpsilonAtPos (Monad.op T) 1 0 (Opposite.op Bool)).unop ≫
        (monadPowOpIso T 2).hom.app Bool =
      (monadPowOpIso T 1).hom.app Bool ≫ barEtaAtPos T 1 0 Bool :=
  cobarEpsilonAtPos_op T 1 0 Bool

end MathlibExtTest.CategoryTheory.Comonad.CobarClients
