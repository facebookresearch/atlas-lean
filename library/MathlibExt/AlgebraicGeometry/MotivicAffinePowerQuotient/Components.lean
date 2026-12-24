/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Actions specified on constant components

Base change preserves the coproduct of finitely many copies of the base scheme. For a finite
split monoid scheme, the component endomorphisms `a h : Y ⟶ Y` specify a left action on `Y`
when `a 1 = 𝟙 Y` and `a (h * g) = a g ≫ a h`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
variable {S : Scheme.{u}} {H : Type u} [Finite H] {G : Over S}
  (point : H → (𝟙_ (Over S) ⟶ G))

/-- The constant point with label `h` on the test scheme `T`. -/
def constPoint (T : Over S) (h : H) := toUnit T ≫ point h

/-- Inclusion of the component with label `h` into the product with `T`. -/
def part (T : Over S) (h : H) := lift (constPoint point T h) (𝟙 T)

/-- The cofan of the specified component points. -/
abbrev pointsFan := Cofan.mk G.left fun h => (point h).left

/-- The cofan of the components after product with a test scheme. -/
abbrev partsFan (T : Over S) := Cofan.mk (G ⊗ T).left fun h => (part point T h).left

variable (c : IsColimit (pointsFan point))

include c in
/-- Products with the components of a finite split scheme form a coproduct. -/
def partsColimit (T : Over S) : IsColimit (partsFan point T) := by
  apply Classical.choice
  have universal := FinitaryPreExtensive.isUniversal_finiteCoproducts c
  refine universal.nonempty_isColimit_of_isPullback_right
    (fun _ => 𝟙 S) G.hom T.hom (fun _ => T.hom) (fun _ => 𝟙 T.left)
    (fun _ => IsPullback.of_id_snd) (IsPullback.of_hasPullback G.hom T.hom) _ (Iso.refl _) ?_ ?_ ?_
  · exact fun i => Over.w (point i)
  · intro i
    change (part point T i).left ≫ 𝟙 _ ≫ pullback.fst _ _ = _
    simp [part, constPoint, pointsFan]
  · intro i
    change (part point T i).left ≫ 𝟙 _ ≫ pullback.snd _ _ = _
    simp [part]

include c in
/-- Maps from the product with a finite split scheme agree if they agree on every component. -/
theorem partsExt {T Z : Over S} {f g : G ⊗ T ⟶ Z}
    (e : ∀ h, part point T h ≫ f = part point T h ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  exact Cofan.IsColimit.hom_ext (partsColimit point c T) _ _
    (fun h => congrArg Over.Hom.left (e h))

/-- Glue a family of morphisms on the components of a finite split scheme times `T`. -/
def assemble {T Z : Over S} (a : H → (T ⟶ Z)) : G ⊗ T ⟶ Z := by
  let col := partsColimit point c T
  refine Over.homMk (Cofan.IsColimit.desc col (fun h => (a h).left)) ?_
  apply Cofan.IsColimit.hom_ext col
  intro h
  rw [← Category.assoc, Cofan.IsColimit.fac, Over.w]
  exact (Over.w (part point T h)).symm

/-- Restricting the glued morphism to a component recovers that component’s map. -/
@[reassoc (attr := simp)]
theorem part_assemble {T Z : Over S} (a : H → (T ⟶ Z)) (h : H) :
    part point T h ≫ assemble point c a = a h := by
  apply Over.OverMorphism.ext
  exact Cofan.IsColimit.fac (partsColimit point c T) (fun i => (a i).left) h

omit [Finite H] in
@[reassoc (attr := simp)]
private theorem comp_part {T Z : Over S} (f : T ⟶ Z) (h : H) :
    f ≫ part point Z h = lift (constPoint point T h) f := by
  rw [part, comp_lift, Category.comp_id]
  congr 1
  exact congrArg (· ≫ point h) (toUnit_unique (f ≫ toUnit Z) (toUnit T))

/-- Evaluating the glued morphism at a constant group point uses its specified map. -/
@[reassoc (attr := simp)]
theorem lift_assemble {T Y Z : Over S} (f : T ⟶ Y) (a : H → (Y ⟶ Z)) (h : H) :
    lift (constPoint point T h) f ≫ assemble point c a = f ≫ a h := by
  rw [← comp_part, Category.assoc, part_assemble]

variable [Monoid H] [MonObj G]

omit [Finite H] in
private theorem const_mul (hm : ∀ h g, point (h * g) = point h * point g)
    (T : Over S) (h g : H) :
    lift (constPoint point T h) (constPoint point T g) ≫ μ[G] = constPoint point T (h * g) := by
  change _ = toUnit T ≫ point (h * g)
  rw [hm, Hom.mul_def, comp_lift_assoc]
  rfl

/-- When the component points preserve the unit and multiplication, a left action of the
finite monoid of labels on `Y` gives an internal action of `G` on `Y`. -/
@[instance_reducible]
def assembleAction {Y : Over S} (a : H → (Y ⟶ Y)) (aone : a 1 = 𝟙 Y)
    (amul : ∀ h g, a (h * g) = a g ≫ a h) (pone : point 1 = η[G])
    (pmul : ∀ h g, point (h * g) = point h * point g) : ModObj G Y where
  smul := assemble point c a
  one_smul := by
    apply (cancel_epi (λ_ Y).inv).mp
    change (λ_ Y).inv ≫ (η[G] ▷ Y) ≫ assemble point c a = (λ_ Y).inv ≫ (λ_ Y).hom
    have eqPart : (λ_ Y).inv ≫ (η[G] ▷ Y) = part point Y 1 := by
      ext1 <;> simp [part, constPoint, pone]
    rw [← Category.assoc, eqPart, part_assemble, aone, Iso.inv_hom_id]
  mul_smul := by
    apply (cancel_epi (α_ G G Y).inv).mp
    apply partsExt point c
    intro h
    apply partsExt point c
    intro g
    change part point Y g ≫ part point (G ⊗ Y) h ≫ (α_ G G Y).inv ≫
      (μ[G] ▷ Y) ≫ assemble point c a = part point Y g ≫ part point (G ⊗ Y) h ≫
      (α_ G G Y).inv ≫ (α_ G G Y).hom ≫ (G ◁ assemble point c a) ≫ assemble point c a
    simp only [Iso.inv_hom_id_assoc, comp_part_assoc]
    simp only [part, lift_lift_associator_inv_assoc, lift_whiskerRight_assoc, const_mul point pmul,
      lift_assemble, Category.id_comp, lift_whiskerLeft_assoc, amul]

end MathlibExt.AlgebraicGeometry.MotivicAffinePowerQuotient
