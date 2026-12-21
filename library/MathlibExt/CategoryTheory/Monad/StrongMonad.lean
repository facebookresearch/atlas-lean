/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Strong monads

A strong monad over a category with chosen finite products is a monad equipped with a
tensorial strength `t A B : A ⨯ T.obj B ⟶ T.obj (A ⨯ B)`, natural in both arguments and
satisfying Moggi's four laws for the terminal unit, associativity, monad unit, and
multiplication. The strength lets a computation use a value from its context.

## Main definitions

* `CategoryTheory.IsStrongMonad`: the predicate on a monad and a family of morphisms that holds
  exactly when the family is natural and satisfies the four laws.

## Main results

* `CategoryTheory.isStrongMonad_iff_unique_of_enoughPoints`: over a category with finite products
  and enough points, a family is a strength exactly when it is the unique family given on points
  by $\langle a, b \rangle \mapsto b ; T(\langle\, !_B ; a,\ \mathrm{id}_B \rangle)$, so a
  monad has at most one strength.

## Implementation notes

* The predicate is defined as the conjunction of the five conditions, so its characterization
  holds by `Iff.rfl`.
* With enough points, a morphism out of a product is determined by its composites with the
  pairings of points. A strength satisfies the point formula by naturality in its first argument
  and the terminal unit law; conversely, each of the five conditions holds on points by the point
  formula and the naturality of the unit and multiplication.
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-- **Strong monad.** Over a category `C` with chosen finite products (terminal object `⊤_ C`
and binary products `A ⨯ B`), a monad `M = (T, η, μ)` with a family
`t A B : A ⨯ T.obj B ⟶ T.obj (A ⨯ B)` is strong when `t` is natural in `A` and `B` and
satisfies the four tensorial-strength laws. Naturality:
`prod.map f (T.map g) ≫ t A' B' = t A B ≫ T.map (prod.map f g)`. Terminal unit:
`t (⊤_ C) A ≫ T.map (leftUnitor A).hom = (leftUnitor (T.obj A)).hom`. Associativity:
`t (A ⨯ B) D ≫ T.map (associator A B D).hom =
(associator A B (T.obj D)).hom ≫ prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)`. Monad unit:
`prod.map (𝟙 A) (η.app B) ≫ t A B = η.app (A ⨯ B)`. Multiplication:
`prod.map (𝟙 A) (μ.app B) ≫ t A B =
t A (T.obj B) ≫ T.map (t A B) ≫ μ.app (A ⨯ B)`.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 3, Remark 3.1, Definition 3.2, Remark 3.3 and Example 3.5,
<https://doi.org/10.1016/0890-5401(91)90052-4>. -/
def IsStrongMonad (C : Type u) [Category.{v} C] [Limits.HasTerminal C]
    [Limits.HasBinaryProducts C] :
    { P : (M : Monad C) →
        (∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B)) → Prop //
      ∀ M t, P M t ↔
        (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
          Limits.prod.map f (M.toFunctor.map g) ≫ t A' B' =
            t A B ≫ M.toFunctor.map (Limits.prod.map f g)) ∧
        (∀ A : C, t (⊤_ C) A ≫ M.toFunctor.map (Limits.prod.leftUnitor A).hom =
          (Limits.prod.leftUnitor (M.toFunctor.obj A)).hom) ∧
        (∀ A B D : C, t (A ⨯ B) D ≫
            M.toFunctor.map (Limits.prod.associator A B D).hom =
          (Limits.prod.associator A B (M.toFunctor.obj D)).hom ≫
            Limits.prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)) ∧
        (∀ A B : C, Limits.prod.map (𝟙 A) (M.η.app B) ≫ t A B =
          M.η.app (A ⨯ B)) ∧
        ∀ A B : C, Limits.prod.map (𝟙 A) (M.μ.app B) ≫ t A B =
          t A (M.toFunctor.obj B) ≫ M.toFunctor.map (t A B) ≫ M.μ.app (A ⨯ B) } :=
  ⟨fun M t =>
    (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
      Limits.prod.map f (M.toFunctor.map g) ≫ t A' B' =
        t A B ≫ M.toFunctor.map (Limits.prod.map f g)) ∧
    (∀ A : C, t (⊤_ C) A ≫ M.toFunctor.map (Limits.prod.leftUnitor A).hom =
      (Limits.prod.leftUnitor (M.toFunctor.obj A)).hom) ∧
    (∀ A B D : C, t (A ⨯ B) D ≫ M.toFunctor.map (Limits.prod.associator A B D).hom =
      (Limits.prod.associator A B (M.toFunctor.obj D)).hom ≫
        Limits.prod.map (𝟙 A) (t B D) ≫ t A (B ⨯ D)) ∧
    (∀ A B : C, Limits.prod.map (𝟙 A) (M.η.app B) ≫ t A B = M.η.app (A ⨯ B)) ∧
    ∀ A B : C, Limits.prod.map (𝟙 A) (M.μ.app B) ≫ t A B =
      t A (M.toFunctor.obj B) ≫ M.toFunctor.map (t A B) ≫ M.μ.app (A ⨯ B),
    fun _ _ => Iff.rfl⟩

open Limits in
/-- **Uniqueness of tensorial strength.** Let $(T, \eta, \mu)$ be a monad over a category
$\mathcal{C}$ with finite products, given by a terminal object $1$ and binary products, and with
*enough points*: for $f, g : A \to B$, if $h ; f = h ; g$ for every $h : 1 \to A$, then $f = g$.
Then $(T, \eta, \mu, t)$ is a strong monad if and only if $t$ is the unique family of morphisms
$t_{A,B} : A \times TB \to T(A \times B)$ with

$$\langle a, b \rangle ; t_{A,B} = b ; T(\langle\, !_B ; a,\ \mathrm{id}_B \rangle)$$

for all points $a : 1 \to A$ and $b : 1 \to TB$, where $!_B : B \to 1$. So over such a category a
monad has at most one strength: any two strengths of $(T, \eta, \mu)$ are equal. Here $f ; g$ is
the composite of $f$ followed by $g$, and $\langle f, g \rangle$ is the pairing of $f$ and $g$ into
a product.

Source: E. Moggi, *Notions of computation and monads*, Information and Computation 93(1):55–92
(1991), <https://doi.org/10.1016/0890-5401(91)90052-4>: Section 3, Proposition 3.4 (uniqueness)
and its proof (not read; unverified). -/
theorem isStrongMonad_iff_unique_of_enoughPoints {C : Type u} [Category.{v} C] [HasTerminal C]
    [HasBinaryProducts C]
    (hpoints : ∀ {A B : C} (f g : A ⟶ B), (∀ h : ⊤_ C ⟶ A, h ≫ f = h ≫ g) → f = g)
    (M : Monad C) :
    (∀ t : ∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B),
      (IsStrongMonad C).1 M t ↔
        (∀ (A B : C) (a : ⊤_ C ⟶ A) (b : ⊤_ C ⟶ M.toFunctor.obj B),
          prod.lift a b ≫ t A B =
            b ≫ M.toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B))) ∧
        ∀ t' : ∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B),
          (∀ (A B : C) (a : ⊤_ C ⟶ A) (b : ⊤_ C ⟶ M.toFunctor.obj B),
            prod.lift a b ≫ t' A B =
              b ≫ M.toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B))) →
          t' = t) ∧
    ∀ t t' : ∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B),
      (IsStrongMonad C).1 M t → (IsStrongMonad C).1 M t' → t = t' := by
  -- The point formula for a family `t`.
  let P : (∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B)) → Prop := fun t =>
    ∀ (A B : C) (a : ⊤_ C ⟶ A) (b : ⊤_ C ⟶ M.toFunctor.obj B),
      prod.lift a b ≫ t A B = b ≫ M.toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B))
  have hone : terminal.from (⊤_ C) = 𝟙 (⊤_ C) := terminal.hom_ext _ _
  -- Every point of a product is the pairing of its components.
  have hpt : ∀ {X Y : C} (h : ⊤_ C ⟶ X ⨯ Y), ∃ x y, h = prod.lift x y :=
    fun h => ⟨h ≫ prod.fst, h ≫ prod.snd, by ext <;> simp⟩
  -- A strength satisfies the point formula.
  have h1 : ∀ t, (IsStrongMonad C).1 M t → P t := by
    intro t ht A B a b
    obtain ⟨hnat, hterm, -, -, -⟩ := ((IsStrongMonad C).2 M t).1 ht
    have ht1 : (Limits.prod.leftUnitor (M.toFunctor.obj B)).inv ≫ t (⊤_ C) B =
        M.toFunctor.map (Limits.prod.leftUnitor B).inv := by
      rw [Iso.inv_comp_eq, ← hterm B, Category.assoc, ← M.toFunctor.map_comp, Iso.hom_inv_id,
        M.toFunctor.map_id, Category.comp_id]
    have hlift : prod.lift a b = b ≫ (Limits.prod.leftUnitor (M.toFunctor.obj B)).inv ≫
        prod.map a (M.toFunctor.map (𝟙 B)) := by
      ext <;> simp [hone]
    rw [hlift]
    simp only [Category.assoc]
    rw [hnat a (𝟙 B), reassoc_of% ht1, ← M.toFunctor.map_comp]
    congr 2
    ext <;> simp
  -- Under enough points, the point formula determines the family.
  have h2 : ∀ t t', P t → P t' → t' = t := by
    intro t t' ht ht'
    funext A B
    refine hpoints _ _ fun h => ?_
    obtain ⟨a, b, rfl⟩ := hpt h
    rw [ht', ht]
  -- Under enough points, a family with the point formula is a strength.
  have h3 : ∀ t, P t → (IsStrongMonad C).1 M t := by
    intro t ht
    have htr : ∀ (A B : C) (a : ⊤_ C ⟶ A) (b : ⊤_ C ⟶ M.toFunctor.obj B) {Z : C}
        (k : M.toFunctor.obj (A ⨯ B) ⟶ Z), prod.lift a b ≫ t A B ≫ k =
          b ≫ M.toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B)) ≫ k := by
      intro A B a b Z k
      rw [← Category.assoc, ht, Category.assoc]
    have hG : ∀ (A B : C) (a : ⊤_ C ⟶ A), prod.lift (terminal.from (M.toFunctor.obj B) ≫ a)
        (𝟙 (M.toFunctor.obj B)) ≫ t A B =
          M.toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B)) := by
      intro A B a
      refine hpoints _ _ fun b => ?_
      have hb : b ≫ prod.lift (terminal.from (M.toFunctor.obj B) ≫ a) (𝟙 _) = prod.lift a b := by
        ext <;> simp [hone]
      rw [← Category.assoc, hb, ht]
    refine ((IsStrongMonad C).2 M t).2 ⟨fun {A A' B B'} f g => ?_, fun A => ?_, fun A B D => ?_,
      fun A B => ?_, fun A B => ?_⟩
    · -- Naturality.
      refine hpoints _ _ fun h => ?_
      obtain ⟨a, b, rfl⟩ := hpt h
      rw [prod.lift_map_assoc, ht, htr, Category.assoc, ← M.toFunctor.map_comp,
        ← M.toFunctor.map_comp]
      congr 2
      ext <;> simp
    · -- Terminal unit.
      refine hpoints _ _ fun h => ?_
      obtain ⟨u, b, rfl⟩ := hpt h
      rw [htr, ← M.toFunctor.map_comp]
      simp
    · -- Associativity.
      refine hpoints _ _ fun h => ?_
      obtain ⟨x, d, rfl⟩ := hpt h
      obtain ⟨a, b, rfl⟩ := hpt x
      rw [htr]
      have hα : prod.lift (prod.lift a b) d ≫ (Limits.prod.associator A B (M.toFunctor.obj D)).hom =
          prod.lift a (prod.lift b d) := by
        ext <;> simp
      rw [reassoc_of% hα, prod.lift_map_assoc, ht, Category.comp_id, ht, ← M.toFunctor.map_comp,
        Category.assoc, ← M.toFunctor.map_comp]
      congr 2
      ext <;> simp
    · -- Monad unit.
      refine hpoints _ _ fun h => ?_
      obtain ⟨a, b, rfl⟩ := hpt h
      rw [prod.lift_map_assoc, ht, Category.comp_id, Category.assoc, ← M.unit_naturality,
        ← Category.assoc]
      congr 1
      ext <;> simp [hone]
    · -- Multiplication.
      refine hpoints _ _ fun h => ?_
      obtain ⟨a, c, rfl⟩ := hpt h
      rw [prod.lift_map_assoc, ht, Category.comp_id, Category.assoc, ← M.mu_naturality, htr,
        ← M.toFunctor.map_comp_assoc, hG]
  exact ⟨fun t => ⟨fun ht => ⟨h1 t ht, fun t' ht' => h2 t t' (h1 t ht) ht'⟩,
    fun ⟨hP, _⟩ => h3 t hP⟩, fun t t' ht ht' => (h2 t t' (h1 t ht) (h1 t' ht')).symm⟩

end CategoryTheory
