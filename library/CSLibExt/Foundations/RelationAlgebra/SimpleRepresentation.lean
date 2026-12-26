/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.RelationAlgebra.Representation

/-! # Simple relation algebras and representations on one base -/

@[expose] public section

namespace Cslib.RelationAlgebra

open scoped Cslib.RelationAlgebra

universe u v

/-- **Simple relation algebra.** A relation algebra is simple if it is nontrivial and every
relation-algebra homomorphism from it is injective or has a one-element image. The target
carriers in this predicate are taken in the same universe as the source.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(§3, authors' preprint p. 5)][hirsch2002modal]. -/
def IsSimple (A : Type u) [RelationAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ (B : Type u) [RelationAlgebra B] (f : RelationAlgebraHom A B),
    Function.Injective f ∨ Subsingleton (Set.range f)

/-- **Representation with a specified base.** The base `U` is nonempty and the algebra `A`
admits an injective relation-algebra homomorphism into the full algebra of binary relations
on `U`. The definition works for any relation algebra, in particular for a simple one.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(§3, authors' preprint p. 5)][hirsch2002modal]. -/
def RepresentableOn (A : Type u) [RelationAlgebra A] (U : Type v) : Prop :=
  Nonempty U ∧ ∃ f : RelationAlgebraHom A (SetRel U U), Function.Injective f

/-- **Representability on a single base.** The algebra admits a representation on one
nonempty base in the carrier universe, rather than into a product of relation algebras.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(§3, authors' preprint p. 5)][hirsch2002modal]. -/
def RepresentableOnSingleBase (A : Type u) [RelationAlgebra A] : Prop :=
  ∃ U : Type u, RepresentableOn A U

/-- **Representability with a finite base.** The algebra admits a representation on one
nonempty finite base in the carrier universe.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(Lemma 6, authors' preprint p. 3, and §3, p. 5)][hirsch2002modal]. -/
def RepresentableOnFiniteBase (A : Type u) [RelationAlgebra A] : Prop :=
  ∃ U : Type u, Finite U ∧ RepresentableOn A U

variable {A : Type u} [RelationAlgebra A]

private theorem inf_mul_eq_bot_of_cycle (x y z : A) (h : z ⊓ (star y * x) = ⊥) :
    x ⊓ (y * z) = ⊥ := by
  apply eq_bot_mono ((inf_comm x (y * z)).le.trans (left_modular y z x))
  rw [h, HasMulResidual.mul_bot]

private theorem inf_mul_eq_bot_iff_cycle_right (x y z : A) :
    x ⊓ (y * z) = ⊥ ↔ z ⊓ (star y * x) = ⊥ := by
  refine ⟨fun h ↦ ?_, inf_mul_eq_bot_of_cycle x y z⟩
  exact inf_mul_eq_bot_of_cycle z (star y) x (by simpa only [star_star] using h)

private theorem inf_mul_eq_bot_iff_star (x y z : A) :
    x ⊓ (y * z) = ⊥ ↔ star x ⊓ (star z * star y) = ⊥ := by
  rw [← star_mul, ← star_inf]
  constructor
  · intro h
    rw [h, star_bot]
  · intro h
    exact star_injective (h.trans star_bot.symm)

/-- **The cycle law for relation algebras.** The meet of $x$ with $y;z$ is zero exactly
when the meet of $y$ with $x;z^\smile$ is zero, and exactly when the meet of $z$ with
$y^\smile;x$ is zero. The elements need not be atoms.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(§3, cycle law, authors' preprint p. 4)][hirsch2002modal]. -/
theorem cycleLaw (x y z : A) :
    (x ⊓ (y * z) = ⊥ ↔ y ⊓ (x * star z) = ⊥) ∧
    (x ⊓ (y * z) = ⊥ ↔ z ⊓ (star y * x) = ⊥) := by
  refine ⟨?_, inf_mul_eq_bot_iff_cycle_right x y z⟩
  calc
    x ⊓ (y * z) = ⊥ ↔ star x ⊓ (star z * star y) = ⊥ := inf_mul_eq_bot_iff_star x y z
    _ ↔ star y ⊓ (z * star x) = ⊥ := by
      simpa only [star_star] using inf_mul_eq_bot_iff_cycle_right (star x) (star z) (star y)
    _ ↔ y ⊓ (x * star z) = ⊥ := by
      simpa only [star_star] using (inf_mul_eq_bot_iff_star y x (star z)).symm

private theorem isSimple_of_sandwich [Nontrivial A]
    (hA : ∀ a : A, a ≠ ⊥ → ⊤ * a * ⊤ = ⊤) : IsSimple A := by
  refine ⟨inferInstance, fun B _ f ↦ ?_⟩
  by_cases hB : (⊤ : B) = ⊥
  · let := subsingleton_of_top_le_bot hB.le
    exact Or.inr ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
  · have hle {a b : A} (h : f a = f b) : a ≤ b := by
      by_contra hn
      have hdiff : a \ b ≠ ⊥ := fun h' ↦ hn (sdiff_eq_bot_iff.mp h')
      have hbot : f (a \ b) = ⊥ := by rw [map_sdiff' f, h, sdiff_self]
      apply hB
      have h' := congrArg f (hA (a \ b) hdiff)
      simp only [map_mul, map_top, hbot, HasMulResidual.mul_bot] at h'
      have hz : (⊥ : B) * ⊤ = ⊥ := by
        apply star_injective
        rw [star_mul, star_bot, HasMulResidual.mul_bot]
      exact h'.symm.trans hz
    exact Or.inl fun _ _ h ↦ le_antisymm (hle h) (hle h.symm)

/-- **The full relation algebra on a nonempty base is simple.** This uses the scoped CSLib
relation algebra on `SetRel U U`, not a second algebra structure.

Source: [R. Hirsch, I. Hodkinson and A. Kurucz,
*On modal logics between K × K × K and S5 × S5 × S5*
(§3, authors' preprint p. 5)][hirsch2002modal]. -/
theorem setRel_isSimple (U : Type u) [Nonempty U] : IsSimple (SetRel U U) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hne : (⊤ : SetRel U U) ≠ ⊥ := by
    intro h
    have hm : (u, u) ∈ (⊤ : SetRel U U) := Set.mem_univ _
    rw [h] at hm
    exact hm
  let := nontrivial_of_ne _ _ hne
  apply isSimple_of_sandwich
  intro R hR
  obtain ⟨⟨p, q⟩, hpq⟩ := Set.nonempty_iff_ne_empty.mpr hR
  ext ⟨a, b⟩
  change (a, b) ∈ (⊤ : SetRel U U) * R * ⊤ ↔ (a, b) ∈ (⊤ : SetRel U U)
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  exact SetRel.mem_mul.mpr ⟨q, SetRel.mem_mul.mpr ⟨p, Set.mem_univ _, hpq⟩, Set.mem_univ _⟩

end Cslib.RelationAlgebra
