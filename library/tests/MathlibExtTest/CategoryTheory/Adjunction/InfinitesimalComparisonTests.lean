/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Adjunction.InfinitesimalComparison
import MathlibExtTest.CategoryTheory.Adjunction.InfinitesimalModalitiesTests

/-!
# Tests for comparing composite adjunctions along an adjunction

The abstract examples keep independent object and morphism universes and state the transport,
uniqueness, component and factorization equations. On the chain `Fin 3`, the Galois adjunctions
`![0, 2, 2] ⊣ ![0, 0, 2] ⊣ ![1, 1, 2]` have no fully faithful functor, so they are not the
pieces–discrete–global-sections string of any cohesive structure, and the comparisons still
apply. In the one-object category of `Multiplicative ℤ`, with pieces unit `z` and pieces
comparison `z`, the shape comparison is `z`, the canonical discrete comparison has components
`z⁻¹` and `z`, and the Gamma comparison along it has components `z` and `z⁻¹`; along the unitor
instead of the discrete comparison the Gamma comparison is the identity, and the counit
factorization holds for both.
-/


noncomputable section

open CategoryTheory Functor Adjunction.InfinitesimalComparison

namespace MathlibExtTest.InfinitesimalComparison

section IndependentUniverses

universe vC vR vB uC uR uB

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Category.{vR} R]
  {B : Type uB} [Category.{vB} B] {U V : C ⥤ R} {I : R ⥤ C}
  {P : R ⥤ B} {D : B ⥤ R} {G : R ⥤ B} {P' : C ⥤ B} {D' : B ⥤ C} {G' : C ⥤ B}
  (a : U ⊣ I) (b : I ⊣ V) (aR : P ⊣ D) (aA : P' ⊣ D') (bR : D ⊣ G) (bA : D' ⊣ G')
  (p : U ⋙ P ≅ P') (δ : D ⋙ I ≅ D')

example : discreteComparison a aR aA p = ((a.comp aR).ofNatIsoLeft p).rightAdjointUniq aA := rfl

example (Z : B) :
    (discreteComparison a aR aA p).hom.app Z =
        aA.homEquiv ((D ⋙ I).obj Z) Z (((a.comp aR).ofNatIsoLeft p).counit.app Z) ∧
      (discreteComparison a aR aA p).inv.app Z =
        ((a.comp aR).ofNatIsoLeft p).homEquiv (D'.obj Z) Z (aA.counit.app Z) :=
  ⟨discreteComparison_hom_app a aR aA p Z, discreteComparison_inv_app a aR aA p Z⟩

example (X : C) :
    (shapeComparisonIso a aR aA p).hom.app X =
        (D ⋙ I).map (p.hom.app X) ≫ (discreteComparison a aR aA p).hom.app (P'.obj X) ∧
      (shapeComparisonIso a aR aA p).inv.app X =
        (discreteComparison a aR aA p).inv.app (P'.obj X) ≫ (D ⋙ I).map (p.inv.app X) :=
  ⟨shapeComparisonIso_hom_app a aR aA p X, shapeComparisonIso_inv_app a aR aA p X⟩

example (X : C) : (embeddedShapeUnit a aR).app X = I.map (aR.unit.app (U.obj X)) := rfl

example : a.toMonad.η ≫ embeddedShapeUnit a aR = (a.comp aR).toMonad.η ∧
    (a.comp aR).toMonad.η ≫ (shapeComparisonIso a aR aA p).hom = aA.toMonad.η :=
  ⟨unit_comp_embeddedShapeUnit a aR, unit_comp_shapeComparisonIso a aR aA p⟩

example (X : C) : a.unit.app X ≫ (infinitesimalToShape a aR aA p).app X = aA.unit.app X :=
  congr_app (unit_infinitesimalToShape a aR aA p) X

example (X : C) :
    (infinitesimalToShape a aR aA p).app X = I.map (aR.unit.app (U.obj X)) ≫
      (D ⋙ I).map (p.hom.app X) ≫ (discreteComparison a aR aA p).hom.app (P'.obj X) :=
  infinitesimalToShape_app a aR aA p X

example {X Y : C} (f : X ⟶ Y) :
    a.toMonad.map f ≫ (infinitesimalToShape a aR aA p).app Y =
      (infinitesimalToShape a aR aA p).app X ≫ aA.toMonad.map f :=
  (infinitesimalToShape a aR aA p).naturality f

example : gammaComparison b bR bA δ = ((bR.comp b).ofNatIsoLeft δ).rightAdjointUniq bA := rfl

example (X : C) :
    (gammaComparison b bR bA δ).hom.app X =
        bA.homEquiv ((V ⋙ G).obj X) X (((bR.comp b).ofNatIsoLeft δ).counit.app X) ∧
      (gammaComparison b bR bA δ).inv.app X =
        ((bR.comp b).ofNatIsoLeft δ).homEquiv (G'.obj X) X (bA.counit.app X) :=
  ⟨gammaComparison_hom_app b bR bA δ X, gammaComparison_inv_app b bR bA δ X⟩

example (X : C) :
    (flatComparisonIso b bR bA δ).hom.app X =
        (D ⋙ I).map ((gammaComparison b bR bA δ).hom.app X) ≫ δ.hom.app (G'.obj X) ∧
      (flatComparisonIso b bR bA δ).inv.app X =
        δ.inv.app (G'.obj X) ≫ (D ⋙ I).map ((gammaComparison b bR bA δ).inv.app X) :=
  ⟨flatComparisonIso_hom_app b bR bA δ X, flatComparisonIso_inv_app b bR bA δ X⟩

example (X : C) : (embeddedFlatCounit b bR).app X = I.map (bR.counit.app (V.obj X)) := rfl

example : embeddedFlatCounit b bR ≫ b.toComonad.ε = (bR.comp b).toComonad.ε ∧
    (flatComparisonIso b bR bA δ).hom ≫ bA.toComonad.ε = (bR.comp b).toComonad.ε ∧
      (flatComparisonIso b bR bA δ).inv ≫ (bR.comp b).toComonad.ε = bA.toComonad.ε :=
  ⟨embeddedFlatCounit_comp_counit b bR, flatComparisonIso_hom_comp_counit b bR bA δ,
    flatComparisonIso_inv_comp_counit b bR bA δ⟩

example (X : C) :
    (flatToInfinitesimal b bR bA δ).app X =
        (flatComparisonIso b bR bA δ).inv.app X ≫ I.map (bR.counit.app (V.obj X)) ∧
      (flatToInfinitesimal b bR bA δ).app X ≫ b.counit.app X = bA.counit.app X :=
  ⟨flatToInfinitesimal_app b bR bA δ X, congr_app (flatToInfinitesimal_comp_counit b bR bA δ) X⟩

-- Along the canonical discrete comparison.
example : flatToInfinitesimal b bR bA (discreteComparison a aR aA p) ≫ b.toComonad.ε =
    bA.toComonad.ε :=
  flatToInfinitesimal_comp_counit b bR bA _

end IndependentUniverses

namespace NotFullyFaithful

def lFn : Fin 3 → Fin 3 := ![0, 2, 2]
def uFn : Fin 3 → Fin 3 := ![0, 0, 2]
def rFn : Fin 3 → Fin 3 := ![1, 1, 2]

theorem l_u : GaloisConnection lFn uFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem u_r : GaloisConnection uFn rFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

abbrev l : Fin 3 ⥤ Fin 3 := l_u.monotone_l.functor
abbrev u : Fin 3 ⥤ Fin 3 := l_u.monotone_u.functor
abbrev r : Fin 3 ⥤ Fin 3 := u_r.monotone_u.functor

def lu : l ⊣ u := l_u.adjunction
def ur : u ⊣ r := u_r.adjunction

-- The middle functor `u` identifies `0` and `1`, so it is not full: it cannot be the discrete
-- functor of a cohesive structure, and neither `l` nor `r` is fully faithful either.
example : ¬ u.Full := fun _ ↦
  absurd (leOfHom (u.preimage (homOfLE (by decide : u.obj 1 ≤ u.obj 0)))) (by decide)

example : ¬ l.Full := fun _ ↦
  absurd (leOfHom (l.preimage (homOfLE (by decide : l.obj 2 ≤ l.obj 1)))) (by decide)

-- The comparisons along `𝟭 ⊣ 𝟭` with `P = P' = l`, `D = D' = u`, `G = G' = r`.
abbrev pieces : 𝟭 (Fin 3) ⋙ l ≅ l := Functor.leftUnitor l

example : Adjunction.id.toMonad.η ≫ infinitesimalToShape Adjunction.id lu lu pieces =
    lu.toMonad.η :=
  unit_infinitesimalToShape _ _ _ _

example : flatToInfinitesimal Adjunction.id ur ur
    (discreteComparison Adjunction.id lu lu pieces) ≫ Adjunction.id.toComonad.ε =
      ur.toComonad.ε :=
  flatToInfinitesimal_comp_counit _ _ _ _

-- The two monads move the middle object: `u ∘ l` sends `1` to `2` and `u ∘ r` sends `1` to `0`.
example : lu.toMonad.obj (1 : Fin 3) = 2 := rfl
example : ur.toComonad.obj (1 : Fin 3) = 0 := rfl

end NotFullyFaithful

namespace Twisted

open MathlibExtTest.InfinitesimalModalities.Twisted

/-- The pieces comparison `𝟭 ⋙ 𝟭 ≅ 𝟭` with component `z`. -/
def pieces : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C :=
  Functor.rightUnitor (𝟭 C) ≪≫ zIso

theorem pieces_hom : pieces.hom.app object = (z : object ⟶ object) := by
  change z * 1 = z
  exact mul_one _

/-- The discrete comparison of `𝟭 ⊣ 𝟭` against the twisted adjunction on both sides. -/
abbrev disc : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C :=
  discreteComparison (Adjunction.id (C := C)) twistedAdjunction twistedAdjunction pieces

theorem toShape_eq_z :
    (infinitesimalToShape (Adjunction.id (C := C)) twistedAdjunction twistedAdjunction
      pieces).app object = (z : object ⟶ object) := by
  have h := congr_app (unit_infinitesimalToShape (Adjunction.id (C := C)) twistedAdjunction
    twistedAdjunction pieces) object
  change 𝟙 object ≫ _ = twistedAdjunction.unit.app object at h
  exact (Category.id_comp _).symm.trans (h.trans twisted_unit)

-- The canonical discrete comparison is `z⁻¹`, with inverse `z`.
theorem disc_hom : disc.hom.app object = (zinv : object ⟶ object) := by
  have h := toShape_eq_z
  rw [infinitesimalToShape_app] at h
  change ((show G from disc.hom.app object) * (show G from pieces.hom.app object)) *
      (show G from twistedAdjunction.unit.app object) = z at h
  rw [pieces_hom, twisted_unit, mul_assoc] at h
  change (show G from disc.hom.app object) = z⁻¹
  rw [eq_mul_inv_of_mul_eq h, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

theorem disc_inv : disc.inv.app object = (z : object ⟶ object) := by
  have h := disc.hom_inv_id_app object
  have hd := disc_hom
  change (show G from disc.inv.app object) * (show G from disc.hom.app object) = 1 at h
  change (show G from disc.hom.app object) = zinv at hd
  change (show G from disc.inv.app object) = z
  rw [hd] at h
  exact (eq_inv_of_mul_eq_one_left h).trans (inv_inv (z : G))

example : disc.hom.app object ≠ 𝟙 object ∧ disc.inv.app object ≠ 𝟙 object := by
  rw [disc_hom, disc_inv]
  constructor
  · change zinv ≠ (1 : G)
    decide
  · change (z : G) ≠ (1 : G)
    decide

/-- The Gamma comparison of `𝟭 ⊣ 𝟭` against `𝟭 ⊣ 𝟭` on both sides, along `δ`. -/
abbrev gamma (δ : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C) : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C :=
  gammaComparison (Adjunction.id (C := C)) Adjunction.id Adjunction.id δ

/-- For any `δ`, the Gamma comparison is the inverse of `δ` at `object`. -/
theorem gamma_hom (δ : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C) :
    (show G from (gamma δ).hom.app object) = (show G from δ.hom.app object)⁻¹ := by
  have h := congr_app (flatComparisonIso_hom_comp_counit (Adjunction.id (C := C))
    Adjunction.id Adjunction.id δ) object
  rw [NatTrans.comp_app, flatComparisonIso_hom_app] at h
  change (1 : G) * ((show G from δ.hom.app object) * (show G from (gamma δ).hom.app object)) =
    (1 : G) * 1 at h
  rw [one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

-- Along the canonical discrete comparison, the Gamma comparison is `z`, with inverse `z⁻¹`.
theorem gamma_disc_hom : (gamma disc).hom.app object = (z : object ⟶ object) := by
  have h := gamma_hom disc
  have hd := disc_hom
  change (show G from disc.hom.app object) = zinv at hd
  rw [hd] at h
  exact h.trans (inv_inv (z : G))

example : (gamma disc).inv.app object = (zinv : object ⟶ object) := by
  have h := (gamma disc).hom_inv_id_app object
  have hg := gamma_disc_hom
  change (show G from (gamma disc).inv.app object) * (show G from (gamma disc).hom.app object) =
    1 at h
  change (show G from (gamma disc).hom.app object) = z at hg
  change (show G from (gamma disc).inv.app object) = z⁻¹
  rw [hg] at h
  exact eq_inv_of_mul_eq_one_left h

-- Along the unitor instead, the Gamma comparison is the identity; the counit factorization
-- holds for both choices of `δ`.
example : (gamma (Functor.rightUnitor (𝟭 C))).hom.app object = 𝟙 object := by
  have h := gamma_hom (Functor.rightUnitor (𝟭 C))
  exact h.trans inv_one

example (δ : 𝟭 C ⋙ 𝟭 C ≅ 𝟭 C) :
    flatToInfinitesimal (Adjunction.id (C := C)) Adjunction.id Adjunction.id δ ≫
      (Adjunction.id (C := C)).toComonad.ε = (Adjunction.id (C := C)).toComonad.ε :=
  flatToInfinitesimal_comp_counit _ _ _ δ

end Twisted

end MathlibExtTest.InfinitesimalComparison
