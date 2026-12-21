/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.KleisliTriple

/-!
# Kleisli triples correspond to monads

Over any category, Kleisli triples are in one-to-one correspondence with monads.
The forward map `CategoryTheory.KleisliTriple.toMonad` sends a triple to its monad, while
the inverse `CategoryTheory.KleisliTriple.ofMonad` sends a monad `(T, η, μ)` to the triple
with the same object map and unit and with extension `f* = T.map f ≫ μ`. The private
extensionality lemmas `CategoryTheory.KleisliTriple.kleisliTriple_ext` and
`CategoryTheory.KleisliTriple.monad_ext` reduce equality of triples and of monads to
pointwise equalities of their data, proved for the two round trips by
`CategoryTheory.KleisliTriple.ofMonad_toMonad_extend`,
`CategoryTheory.KleisliTriple.toMonad_ofMonad_map` and
`CategoryTheory.KleisliTriple.toMonad_ofMonad_mu`.

## Main results

* `CategoryTheory.kleisliTriple_monad_correspondence`: the forward construction
  `CategoryTheory.KleisliTriple.toMonad` has the two-sided inverse
  `CategoryTheory.KleisliTriple.ofMonad`, which preserves the object map and the unit
  and has extension `f* = T.map f ≫ μ`.

## References

* Eugenio Moggi, *Notions of computation and monads*, Information and Computation
  93(1):55–92 (1991), Section 1, Definition 1.5 and Proposition 1.6.
  <https://doi.org/10.1016/0890-5401(91)90052-4>
-/

@[expose] public section

set_option autoImplicit false

namespace CategoryTheory

universe v u

namespace KleisliTriple

/-- **Triple of a monad.** `CategoryTheory.KleisliTriple.ofMonad` sends a monad `(T, η, μ)`
to the Kleisli triple with object map `T.obj`, unit `η` and extension `f* = T.map f ≫ μ`
for `f : X ⟶ T.obj Y`. This is the backward construction of Moggi, *Notions of computation
and monads*, Proposition 1.6. -/
private def ofMonad {C : Type u} [Category.{v} C] (M : Monad C) : KleisliTriple C where
  obj := M.toFunctor.obj
  unit := fun X => M.η.app X
  extend := fun {X Y} (f : X ⟶ M.toFunctor.obj Y) => M.toFunctor.map f ≫ M.μ.app Y
  extend_unit := fun X => M.right_unit X
  unit_extend := fun {X Y} (f : X ⟶ M.toFunctor.obj Y) => by
    change M.η.app X ≫ (M.toFunctor.map f ≫ M.μ.app Y) = f
    rw [← Category.assoc, ← M.unit_naturality, Category.assoc, M.left_unit, Category.comp_id]
  extend_comp := fun {X Y Z} (f : X ⟶ M.toFunctor.obj Y) (g : Y ⟶ M.toFunctor.obj Z) => by
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    have htail : M.μ.app Y ≫ (M.toFunctor.map g ≫ M.μ.app Z) =
        M.toFunctor.map (M.toFunctor.map g) ≫ (M.toFunctor.map (M.μ.app Z) ≫ M.μ.app Z) := by
      rw [← Category.assoc _ _ (M.μ.app Z), ← M.mu_naturality, Category.assoc, ← M.assoc]
    rw [htail]

/-- **Extensionality for triples.** `CategoryTheory.KleisliTriple.kleisliTriple_ext` shows that
two Kleisli triples with the same object map, pointwise heterogeneously equal units and
pointwise heterogeneously equal extensions are equal. -/
private lemma kleisliTriple_ext {C : Type u} [Category.{v} C] {S T : KleisliTriple C}
    (hobj : S.obj = T.obj) (hunit : ∀ X, HEq (S.unit X) (T.unit X))
    (hext : ∀ {X Y} (f : X ⟶ S.obj Y) (g : X ⟶ T.obj Y),
      HEq f g → HEq (S.extend f) (T.extend g)) : S = T := by
  obtain ⟨sObj, sUnit, sExtend, _, _, _⟩ := S
  obtain ⟨tObj, tUnit, tExtend, _, _, _⟩ := T
  change sObj = tObj at hobj
  subst hobj
  have hunit' : sUnit = tUnit := by
    funext X
    exact eq_of_heq (hunit X)
  subst hunit'
  congr
  · funext X Y f
    exact eq_of_heq (hext f f HEq.rfl)

/-- **Extensionality for monads.** `CategoryTheory.KleisliTriple.monad_ext` shows that two
monads with the same functor and pointwise heterogeneously equal units and multiplications
are equal. -/
private lemma monad_ext {C : Type u} [Category.{v} C] {M N : Monad C}
    (hF : M.toFunctor = N.toFunctor) (hη : ∀ X, HEq (M.η.app X) (N.η.app X))
    (hμ : ∀ X, HEq (M.μ.app X) (N.μ.app X)) : M = N := by
  obtain ⟨F₁, η₁, μ₁, _, _, _⟩ := M
  obtain ⟨F₂, η₂, μ₂, _, _, _⟩ := N
  change F₁ = F₂ at hF
  subst hF
  have hη' : η₁ = η₂ := by
    ext X
    exact eq_of_heq (hη X)
  subst hη'
  have hμ' : μ₁ = μ₂ := by
    ext X
    exact eq_of_heq (hμ X)
  subst hμ'
  rfl

/-- **Round trip on extensions.** `CategoryTheory.KleisliTriple.ofMonad_toMonad_extend` shows
that extending with `CategoryTheory.KleisliTriple.ofMonad` after
`CategoryTheory.KleisliTriple.toMonad` recovers the original extension. -/
private lemma ofMonad_toMonad_extend {C : Type u} [Category.{v} C] (T : KleisliTriple C)
    {X Y : C} (f : X ⟶ T.obj Y) :
    (ofMonad (toMonad T)).extend f = T.extend f := by
  change T.extend (f ≫ T.unit (T.obj Y)) ≫ T.extend (𝟙 (T.obj Y)) = T.extend f
  rw [T.extend_comp, Category.assoc, T.unit_extend, Category.comp_id]

/-- **Round trip on arrows.** `CategoryTheory.KleisliTriple.toMonad_ofMonad_map` shows that the
arrow map of `CategoryTheory.KleisliTriple.toMonad` after
`CategoryTheory.KleisliTriple.ofMonad` agrees with the original arrow map. -/
private lemma toMonad_ofMonad_map {C : Type u} [Category.{v} C] (M : Monad C)
    {X Y : C} (f : X ⟶ Y) :
    (toMonad (ofMonad M)).toFunctor.map f = M.toFunctor.map f := by
  change M.toFunctor.map (f ≫ M.η.app Y) ≫ M.μ.app Y = M.toFunctor.map f
  rw [Functor.map_comp, Category.assoc, M.right_unit, Category.comp_id]

/-- **Round trip on multiplication.** `CategoryTheory.KleisliTriple.toMonad_ofMonad_mu` shows
that the multiplication of `CategoryTheory.KleisliTriple.toMonad` after
`CategoryTheory.KleisliTriple.ofMonad` agrees with the original multiplication. -/
private lemma toMonad_ofMonad_mu {C : Type u} [Category.{v} C] (M : Monad C) (X : C) :
    HEq ((toMonad (ofMonad M)).μ.app X) (M.μ.app X) := by
  have h : (toMonad (ofMonad M)).μ.app X = M.μ.app X := by
    change M.toFunctor.map (𝟙 (M.toFunctor.obj X)) ≫ M.μ.app X = M.μ.app X
    rw [Functor.map_id, Category.id_comp]
  exact h.heq

end KleisliTriple

/-- **Kleisli triples correspond to monads.** Over any category `C`, the forward construction
`KleisliTriple.toMonad` — sending a triple `(T, η, (-)*)` to the monad with arrow map
`f ↦ (f ≫ η)*` and multiplication `(𝟙 (T.obj X))*` — has a two-sided inverse `ofMonad`:
every monad `(T, η, μ)` arises uniquely as the image of the triple with the same object map,
unit `η`, and extension `f* = T.map f ≫ μ` for `f : X ⟶ T.obj Y`.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 1, Definition 1.5 and Proposition 1.6,
<https://doi.org/10.1016/0890-5401(91)90052-4>. -/
public theorem kleisliTriple_monad_correspondence (C : Type u) [Category.{v} C] :
    ∃ (ofMonad : Monad C → KleisliTriple C),
      Function.LeftInverse ofMonad (KleisliTriple.toMonad (C := C)) ∧
      Function.RightInverse ofMonad (KleisliTriple.toMonad (C := C)) ∧
      (∀ (M : Monad C) (X : C), (ofMonad M).obj X = M.toFunctor.obj X) ∧
      (∀ (M : Monad C) (X : C), HEq ((ofMonad M).unit X) (M.η.app X)) ∧
      ∀ (M : Monad C) {X Y : C} (f : X ⟶ (ofMonad M).obj Y)
        (g : X ⟶ M.toFunctor.obj Y), HEq f g →
        HEq ((ofMonad M).extend f) (M.toFunctor.map g ≫ M.μ.app Y) := by
  refine ⟨KleisliTriple.ofMonad, ?_, ?_, ?_, ?_, ?_⟩
  · intro T
    refine KleisliTriple.kleisliTriple_ext rfl (fun X => HEq.rfl) ?_
    intro X Y f g hfg
    have hfg' : f = g := eq_of_heq hfg
    subst hfg'
    exact (KleisliTriple.ofMonad_toMonad_extend T f).heq
  · intro M
    refine KleisliTriple.monad_ext ?_ (fun X => HEq.rfl) ?_
    · refine Functor.hext (fun X => rfl) ?_
      intro X Y f
      exact (KleisliTriple.toMonad_ofMonad_map M f).heq
    · intro X
      exact KleisliTriple.toMonad_ofMonad_mu M X
  · intro M X
    rfl
  · intro M X
    exact HEq.rfl
  · intro M X Y f g hfg
    cases hfg
    rfl

end CategoryTheory
