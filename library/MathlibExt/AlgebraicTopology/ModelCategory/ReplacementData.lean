/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Cofibrant and fibrant replacement data

A cofibrant replacement consists of a functor `Q`, a natural trivial-fibration
map `Q ⟶ 𝟭`, and cofibrancy of its values. Fibrant replacement is the dual
structure, recorded independently. Naturality and two-out-of-three imply
that each replacement preserves weak equivalences.

Restricting a supplied functorial factorization to initial or terminal
arrows constructs the respective record without changing its maps.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe uC vC

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

/-- A functorial cofibrant replacement with a natural trivial-fibration counit. -/
structure CofibrantReplacementData where
  /-- The cofibrant replacement functor. -/
  Q : C ⥤ C
  /-- Its natural map to the identity functor. -/
  q : Q ⟶ 𝟭 C
  /-- Each replacement object is cofibrant. -/
  q_cofibrant (X : C) : IsCofibrant (Q.obj X)
  /-- Each component of the counit is a trivial fibration. -/
  q_trivialFibration (X : C) : trivialFibrations C (q.app X)

/-- A functorial fibrant replacement with a natural trivial-cofibration unit. -/
structure FibrantReplacementData where
  /-- The fibrant replacement functor. -/
  R : C ⥤ C
  /-- Its natural map from the identity functor. -/
  r : 𝟭 C ⟶ R
  /-- Each replacement object is fibrant. -/
  r_fibrant (X : C) : IsFibrant (R.obj X)
  /-- Each component of the unit is a trivial cofibration. -/
  r_trivialCofibration (X : C) : trivialCofibrations C (r.app X)

namespace CofibrantReplacementData

/-- The natural transformation whose component is the map from the initial object. -/
def initialMap : (Functor.const C).obj (⊥_ C) ⟶ 𝟭 C where
  app X := initial.to X
  naturality _ _ f := by simp

variable (Fc : FunctorialFactorizationData (cofibrations C) (trivialFibrations C))

/-- Factor the natural initial map using the supplied functorial factorization. -/
def initialFactory :
    MapFactorizationData ((cofibrations C).functorCategory C)
      ((trivialFibrations C).functorCategory C) (initialMap (C := C)) :=
  (Fc.functorCategory C).factorizationData initialMap

/-- Restriction of a supplied cofibration–trivial-fibration factory to initial arrows. -/
def ofFunctorialFactorization : CofibrantReplacementData (C := C) where
  Q := (initialFactory Fc).Z
  q := (initialFactory Fc).p
  q_cofibrant X :=
    (isCofibrant_iff_of_isInitial ((initialFactory Fc).i.app X) initialIsInitial).mpr
      ((cofibration_iff _).mpr ((initialFactory Fc).hi X))
  q_trivialFibration := (initialFactory Fc).hp

variable (d : CofibrantReplacementData (C := C))

/-- Cofibrant replacement preserves weak equivalences by counit naturality and two-out-of-three. -/
theorem q_map_weak {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C (d.Q.map f) := by
  apply (weakEquivalences C).of_postcomp _ (d.q.app Y) (d.q_trivialFibration Y).2
  rw [d.q.naturality]
  exact (weakEquivalences C).comp_mem _ _ (d.q_trivialFibration X).2 hf

end CofibrantReplacementData

namespace FibrantReplacementData

/-- The natural transformation whose component is the map to the terminal object. -/
def terminalMap : 𝟭 C ⟶ (Functor.const C).obj (⊤_ C) where
  app X := terminal.from X
  naturality _ _ f := by simp

variable (Ff : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

/-- Factor the natural terminal map using the supplied functorial factorization. -/
def terminalFactory :
    MapFactorizationData ((trivialCofibrations C).functorCategory C)
      ((fibrations C).functorCategory C) (terminalMap (C := C)) :=
  (Ff.functorCategory C).factorizationData terminalMap

/-- Restriction of a supplied trivial-cofibration–fibration factory to terminal arrows. -/
def ofFunctorialFactorization : FibrantReplacementData (C := C) where
  R := (terminalFactory Ff).Z
  r := (terminalFactory Ff).i
  r_fibrant X :=
    (isFibrant_iff_of_isTerminal ((terminalFactory Ff).p.app X) terminalIsTerminal).mpr
      ((fibration_iff _).mpr ((terminalFactory Ff).hp X))
  r_trivialCofibration := (terminalFactory Ff).hi

variable (d : FibrantReplacementData (C := C))

/-- Fibrant replacement preserves weak equivalences by unit naturality and two-out-of-three. -/
theorem r_map_weak {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C (d.R.map f) := by
  apply (weakEquivalences C).of_precomp (d.r.app X) _ (d.r_trivialCofibration X).2
  rw [← d.r.naturality]
  exact (weakEquivalences C).comp_mem _ _ hf (d.r_trivialCofibration Y).2

end FibrantReplacementData
end HomotopicalAlgebra
