/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Functors interpolating between the ends of a natural transformation

Let `α : G₀ ⟶ G₁` be a natural transformation between functors on a category `𝓙`, and let
`χ : 𝓙 → {0, 1}` be a function which does not decrease along morphisms. The functor `mix α χ` agrees
with `G₀` where `χ` is zero and with `G₁` where `χ` is one, and `α` factors through it.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FunctorMix

variable {𝓔 : Type u} [Category.{v} 𝓔]

/-- The first of two objects if the index is zero, and the second if it is one. -/
def pick (c : Fin 2) (a b : 𝓔) : 𝓔 := match c with
  | 0 => a
  | 1 => b

/-- The map between two chosen objects given by a map between the first objects, a map from the
first object to the second one, and a map between the second objects. -/
def pickMap {c d : Fin 2} (h : c ≤ d) {a a' b b' : 𝓔} (f : a ⟶ b) (g : a ⟶ b') (f' : a' ⟶ b') :
    pick c a a' ⟶ pick d b b' := match c, d, h with
  | 0, 0, _ => f
  | 0, 1, _ => g
  | 1, 1, _ => f'
  | 1, 0, h => absurd h (by decide)

private lemma pickMap_id (c : Fin 2) (h : c ≤ c) {a a' : 𝓔} (g : a ⟶ a') :
    pickMap h (𝟙 a) g (𝟙 a') = 𝟙 (pick c a a') := match c, h with
  | 0, _ => rfl
  | 1, _ => rfl

private lemma pickMap_comp {c d e : Fin 2} (h : c ≤ d) (h' : d ≤ e) (h'' : c ≤ e)
    {a a' b b' x x' : 𝓔}
    (f : a ⟶ b) (g : a ⟶ b') (f' : a' ⟶ b') (f₂ : b ⟶ x) (g₂ : b ⟶ x') (f₂' : b' ⟶ x')
    {g₃ : a ⟶ x'} (e₁ : f ≫ g₂ = g₃) (e₂ : g ≫ f₂' = g₃) :
    pickMap h f g f' ≫ pickMap h' f₂ g₂ f₂' = pickMap h'' (f ≫ f₂) g₃ (f' ≫ f₂') :=
  match c, d, e, h, h', h'' with
  | 0, 0, 0, _, _, _ => rfl
  | 0, 0, 1, _, _, _ => e₁
  | 0, 1, 1, _, _, _ => e₂
  | 1, 1, 1, _, _, _ => rfl
  | 1, 0, 0, h, _, _ => absurd h (by decide)
  | 1, 0, 1, h, _, _ => absurd h (by decide)
  | 0, 1, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _ => absurd h (by decide)

variable {𝓙 : Type*} [Category 𝓙]

/-- The functor equal to `G₀` where `χ` is zero and to `G₁` where `χ` is one, for a natural
transformation `α : G₀ ⟶ G₁` and a function `χ` to `{0, 1}` which does not decrease along
morphisms. -/
def mix {G₀ G₁ : 𝓙 ⥤ 𝓔} (α : G₀ ⟶ G₁) (χ : 𝓙 → Fin 2)
    (hχ : ∀ {i j}, (i ⟶ j) → χ i ≤ χ j) : 𝓙 ⥤ 𝓔 where
  obj j := pick (χ j) (G₀.obj j) (G₁.obj j)
  map {i j} f := pickMap (hχ f) (G₀.map f) (G₀.map f ≫ α.app j) (G₁.map f)
  map_id j := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact pickMap_id _ _ _
  map_comp {i j k} f g := by
    rw [Functor.map_comp, Functor.map_comp]
    refine (pickMap_comp _ _ _ _ _ _ _ _ _ ?_ ?_).symm
    · rw [Category.assoc]
    · rw [Category.assoc, Category.assoc, α.naturality]

variable {G₀ G₁ : 𝓙 ⥤ 𝓔} (α : G₀ ⟶ G₁) (χ : 𝓙 → Fin 2) (hχ : ∀ {i j}, (i ⟶ j) → χ i ≤ χ j)

/-- The natural transformation from `G₀` to the functor `mix α χ`, equal to the identity where `χ`
is zero and to `α` where `χ` is one. -/
def fromSource : G₀ ⟶ mix α χ hχ where
  app j := pickMap (c := 0) (Fin.zero_le (χ j)) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j))
  naturality i j f := by
    have h (c d : Fin 2) (hc : c ≤ d) : G₀.map f ≫ pickMap (c := 0) (Fin.zero_le d)
        (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) = pickMap (c := 0) (Fin.zero_le c)
        (𝟙 (G₀.obj i)) (α.app i) (𝟙 (G₁.obj i)) ≫
          pickMap hc (G₀.map f) (G₀.map f ≫ α.app j) (G₁.map f) :=
      match c, d, hc with
      | 0, 0, _ => (Category.comp_id _).trans (Category.id_comp _).symm
      | 0, 1, _ => (Category.id_comp _).symm
      | 1, 1, _ => α.naturality f
      | 1, 0, h => absurd h (by decide)
    exact h _ _ _

/-- Where `χ` is zero, the natural transformation from `G₀` to `mix α χ` is the identity. -/
lemma fromSource_app_zero {j : 𝓙} (h : χ j = 0) (e : G₀.obj j = (mix α χ hχ).obj j) :
    (fromSource α χ hχ).app j = eqToHom e := by
  have key (c : Fin 2) (h : c = 0) (e : G₀.obj j = pick c (G₀.obj j) (G₁.obj j)) :
      pickMap (c := 0) (Fin.zero_le c) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) = eqToHom e := by
    subst h; rfl
  exact key _ h e

/-- The natural transformation from the functor `mix α χ` to `G₁`, equal to `α` where `χ` is zero
and to the identity where `χ` is one. -/
def toTarget : mix α χ hχ ⟶ G₁ where
  app j := pickMap (d := 1) (Fin.le_last (χ j)) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j))
  naturality i j f := by
    have h (c d : Fin 2) (hc : c ≤ d) : pickMap hc (G₀.map f) (G₀.map f ≫ α.app j) (G₁.map f) ≫
        pickMap (d := 1) (Fin.le_last d) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) =
          pickMap (d := 1) (Fin.le_last c) (𝟙 (G₀.obj i)) (α.app i) (𝟙 (G₁.obj i)) ≫ G₁.map f :=
      match c, d, hc with
      | 0, 0, _ => α.naturality f
      | 0, 1, _ => (Category.comp_id _).trans (α.naturality f)
      | 1, 1, _ => (Category.comp_id _).trans (Category.id_comp _).symm
      | 1, 0, h => absurd h (by decide)
    exact h _ _ _

/-- Where `χ` is one, the natural transformation from `mix α χ` to `G₁` is the identity. -/
lemma toTarget_app_one {j : 𝓙} (h : χ j = 1) (e : (mix α χ hχ).obj j = G₁.obj j) :
    (toTarget α χ hχ).app j = eqToHom e := by
  have key (c : Fin 2) (h : c = 1) (e : pick c (G₀.obj j) (G₁.obj j) = G₁.obj j) :
      pickMap (d := 1) (Fin.le_last c) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) = eqToHom e := by
    subst h; rfl
  exact key _ h e

/-- Where `χ` is one, the natural transformation from `G₀` to `mix α χ` is `α`. -/
lemma fromSource_app_one {j : 𝓙} (h : χ j = 1) (e : G₁.obj j = (mix α χ hχ).obj j) :
    (fromSource α χ hχ).app j = α.app j ≫ eqToHom e := by
  have key (c : Fin 2) (h : c = 1) (e : G₁.obj j = pick c (G₀.obj j) (G₁.obj j)) :
      pickMap (c := 0) (Fin.zero_le c) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) =
        α.app j ≫ eqToHom e := by
    subst h; exact (Category.comp_id _).symm
  exact key _ h e

/-- Where `χ` is zero, the natural transformation from `mix α χ` to `G₁` is `α`. -/
lemma toTarget_app_zero {j : 𝓙} (h : χ j = 0) (e : (mix α χ hχ).obj j = G₀.obj j) :
    (toTarget α χ hχ).app j = eqToHom e ≫ α.app j := by
  have key (c : Fin 2) (h : c = 0) (e : pick c (G₀.obj j) (G₁.obj j) = G₀.obj j) :
      pickMap (d := 1) (Fin.le_last c) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j)) =
        eqToHom e ≫ α.app j := by
    subst h; exact (Category.id_comp _).symm
  exact key _ h e

/-- The composite of the natural transformations from `G₀` to `mix α χ` and from `mix α χ` to `G₁`
is `α`. -/
@[simp] lemma fromSource_toTarget :
    fromSource α χ hχ ≫ toTarget α χ hχ = α := by
  ext j
  have h (c : Fin 2) : pickMap (c := 0) (Fin.zero_le c) (𝟙 (G₀.obj j)) (α.app j)
      (𝟙 (G₁.obj j)) ≫ pickMap (d := 1) (Fin.le_last c) (𝟙 (G₀.obj j)) (α.app j)
        (𝟙 (G₁.obj j)) = α.app j :=
    match c with
    | 0 => Category.id_comp _
    | 1 => Category.comp_id _
  exact h _

/-- If `α` is an isomorphism where `χ` is one, then the natural transformation from `G₀` to
`mix α χ` is an isomorphism. -/
lemma isIso_fromSource (h : ∀ j, χ j = 1 → IsIso (α.app j)) : IsIso (fromSource α χ hχ) := by
  have : ∀ j, IsIso ((fromSource α χ hχ).app j) := fun j => by
    have key (c : Fin 2) (h : c = 1 → IsIso (α.app j)) :
        IsIso (pickMap (c := 0) (Fin.zero_le c) (𝟙 (G₀.obj j)) (α.app j) (𝟙 (G₁.obj j))) :=
      match c, h with
      | 0, _ => IsIso.id _
      | 1, h => h rfl
    exact key _ (h j)
  exact NatIso.isIso_of_isIso_app _

omit [Category.{v} 𝓔] in
/-- The object `pick c a b` is `a` if the index `c` is zero. -/
lemma pick_of_eq_zero {c : Fin 2} (h : c = 0) (a b : 𝓔) : pick c a b = a := by subst h; rfl

omit [Category.{v} 𝓔] in
/-- The object `pick c a b` is `b` if the index `c` is one. -/
lemma pick_of_eq_one {c : Fin 2} (h : c = 1) (a b : 𝓔) : pick c a b = b := by subst h; rfl

/-- For a map `f : a ⟶ b`, the map from `a` equal to `f` if the index is zero and to the identity if
it is one. -/
def pickTo (c : Fin 2) {a b : 𝓔} (f : a ⟶ b) : a ⟶ pick c b a := match c with
  | 0 => f
  | 1 => 𝟙 a

/-- A functor `G` sends `pick c b a` to `pick c (G b) (G a)`, and the map `pickTo c f` to
`pickTo c (G f)` along this equality. -/
lemma pickTo_map {𝓔' : Type*} [Category 𝓔'] (G : 𝓔 ⥤ 𝓔') (c : Fin 2) {a b : 𝓔} (f : a ⟶ b) :
    ∃ e : G.obj (pick c b a) = pick c (G.obj b) (G.obj a),
      G.map (pickTo c f) ≫ eqToHom e = pickTo c (G.map f) := match c with
  | 0 => ⟨rfl, Category.comp_id _⟩
  | 1 => ⟨rfl, (Category.comp_id _).trans (G.map_id a)⟩

end CategoryTheory.FunctorMix
