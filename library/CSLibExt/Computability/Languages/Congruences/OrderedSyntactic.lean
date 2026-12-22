/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.Congruences.Recognition
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Algebra.Group.Subsemigroup.Operations

/-!
# Ordered syntactic recognition of words

Pin's convention uses lower sets: a smaller syntactic class is accepted in every context
accepting a larger one. For nonempty words the same contexts must still allow an empty prefix
or suffix. We obtain the syntactic semigroup as the image of the nonempty words, rather than
assuming that the syntactic class of the empty word has a nonempty representative.
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability

/-- For a language `L` on words over any alphabet, the syntactic order on its syntactic monoid
satisfies `s ≤ t` when every two-sided context accepting `t` also accepts `s`.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2, Proposition 3.5. -/
@[instance_reducible] def syntacticOrder {α : Type*} (L : Language α) :
    PartialOrder (SyntacticMonoid L) where
  le s t := ∀ u v : SyntacticMonoid L, u * t * v ∈ syntacticAccept L → u * s * v ∈ syntacticAccept L
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ u v ht := h₁ u v (h₂ u v ht)
  le_antisymm s t hst hts := by
    obtain ⟨x, rfl⟩ := syntacticMorphism_surjective L s
    obtain ⟨y, rfl⟩ := syntacticMorphism_surjective L t
    apply (syntacticMorphism_eq_iff L x y).mpr
    intro u v
    rw [recognizes_syntacticMorphism L (u * x * v), recognizes_syntacticMorphism L (u * y * v)]
    simpa only [map_mul] using
      (Iff.intro (hts (syntacticMorphism L u) (syntacticMorphism L v))
        (hst (syntacticMorphism L u) (syntacticMorphism L v)))

/-- For every language `L`, multiplication in its syntactic monoid preserves its syntactic
order in both arguments simultaneously.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2, Proposition 3.5. -/
theorem syntacticOrder_mul {α : Type*} (L : Language α) {s t x y : SyntacticMonoid L}
    (hst : (syntacticOrder L).le s t) (hxy : (syntacticOrder L).le x y) :
    (syntacticOrder L).le (s * x) (t * y) := by
  intro u v h
  have h₁ := hst u (y * v) (by simpa only [mul_assoc] using h)
  simpa only [mul_assoc] using hxy (u * s) v (by simpa only [mul_assoc] using h₁)

/-- For a language over any alphabet, the accepting set of its syntactic monoid is a lower
set for its syntactic order.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2, Proposition 3.5. -/
theorem syntacticOrder_accept_lower {α : Type*} (L : Language α) {s t : SyntacticMonoid L}
    (hst : (syntacticOrder L).le s t) (ht : t ∈ syntacticAccept L) : s ∈ syntacticAccept L := by
  simpa using hst 1 1 (by simpa using ht)

/-- For a language `L` of nonempty words over any alphabet, its extension to all words contains
exactly the nonempty words in `L` and never contains the empty word.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.5, 4.2. -/
def extendNonemptyLanguage {α : Type*} (L : Set (FreeSemigroup α)) : Language α :=
  FreeMonoid.toList '' (FreeSemigroup.toFreeMonoid '' L)

/-- For any language `L` of nonempty words, extending it to all words without accepting the empty
word leaves membership of every nonempty word unchanged.

Sources: J.-É. Pin, “Syntactic semigroups”, §2.5; derived here. -/
@[simp] theorem mem_extendNonemptyLanguage {α : Type*} (L : Set (FreeSemigroup α))
    (w : FreeSemigroup α) : (FreeSemigroup.toFreeMonoid w).toList ∈ extendNonemptyLanguage L ↔
      w ∈ L := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    exact FreeSemigroup.toFreeMonoid_injective (FreeMonoid.toListEquiv.injective h) ▸ hv
  · intro hw
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- For a language `L` of nonempty words, its syntactic semigroup is the subsemigroup of the
syntactic monoid of the extension rejecting the empty word consisting of the classes of nonempty
words. Its multiplication is induced by concatenation.

Sources: J.-É. Pin, “Syntactic semigroups”, §§2.5, 3.2. -/
def syntacticSemigroup {α : Type*} (L : Set (FreeSemigroup α)) :
    Subsemigroup (SyntacticMonoid (extendNonemptyLanguage L)) :=
  MulHom.srange ((syntacticMorphism (extendNonemptyLanguage L)).toMulHom.comp
    FreeSemigroup.toFreeMonoid)

/-- For any language `L` of nonempty words, the canonical syntactic morphism sends a nonempty
word to its syntactic class, with codomain the syntactic semigroup of `L`.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2. -/
def syntacticSemigroupMorphism {α : Type*} (L : Set (FreeSemigroup α)) :
    FreeSemigroup α →ₙ* syntacticSemigroup L :=
  ((syntacticMorphism (extendNonemptyLanguage L)).toMulHom.comp
    FreeSemigroup.toFreeMonoid).srangeRestrict

/-- For every language `L` of nonempty words, every element of its syntactic semigroup is the
image of a nonempty word under the canonical morphism.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2. -/
theorem syntacticSemigroupMorphism_surjective {α : Type*} (L : Set (FreeSemigroup α)) :
    Function.Surjective (syntacticSemigroupMorphism L) := by
  rintro ⟨_, w, rfl⟩
  exact ⟨w, rfl⟩

/-- For a language `L` of nonempty words, two nonempty words have equal syntactic images exactly
when every two-sided word context accepts both or neither. Both contexts may be empty.

Sources: J.-É. Pin, “Syntactic semigroups”, §3.2, Proposition 3.5. -/
theorem syntacticSemigroupMorphism_eq_iff {α : Type*} (L : Set (FreeSemigroup α))
    (x y : FreeSemigroup α) : syntacticSemigroupMorphism L x = syntacticSemigroupMorphism L y ↔
      ∀ u v : FreeMonoid α,
        (u * FreeSemigroup.toFreeMonoid x * v).toList ∈ extendNonemptyLanguage L ↔
        (u * FreeSemigroup.toFreeMonoid y * v).toList ∈ extendNonemptyLanguage L := by
  rw [Subtype.ext_iff]
  exact syntacticMorphism_eq_iff _ _ _

end Cslib.Language
