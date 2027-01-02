/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.CoordinateDifference
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Connecting homomorphisms for coordinate differences

The action of a group element on an abelian group's representations is a
natural endomorphism of the identity functor. It consequently acts through
either argument of Ext. For trivial source, subtracting the identity gives
zero, so the connecting homomorphism of the coordinate sequence is injective.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ThompsonHomology

universe w

variable {G : Type} [CommGroup G] [HasExt.{w} (Rep.{0} ℤ G)]

private def actionNat (z : G) : 𝟭 (Rep.{0} ℤ G) ⟶ 𝟭 _ where
  app A := A.applyAsHom z
  naturality _ _ f := (Rep.applyAsHom_comm f z).symm

private theorem comp_apply_eq {B : Rep.{0} ℤ G} {n : ℕ}
    (e : Ext.{w} (Rep.trivial ℤ G ℤ) B n) (z : G) :
    e.comp (Ext.mk₀ (B.applyAsHom z)) (add_zero n) = e := by
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp.{w,w} e (actionNat z)
  have ht : (actionNat z).app (Rep.trivial ℤ G ℤ) = 𝟙 _ := rfl
  simp only [Ext.id_mapExactFunctor, ht, Ext.mk₀_id_comp] at h
  exact h

private theorem comp_difference_zero (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) (z : G) {n : ℕ}
    (e : Ext.{w} (Rep.trivial ℤ G ℤ) (sequenceRep χ A) n) :
    e.comp (Ext.mk₀ (difference χ A z)) (add_zero n) = 0 := by
  rw [difference, sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg,
    comp_apply_eq, Ext.comp_mk₀_id, add_neg_cancel]

/-- Suppose `G` is abelian, `(χ z).toAdd = 1`, and `z` acts trivially on `A`. With the
trivial integers as source, the connecting map sends a nonzero degree-`n` Ext class with
coefficients in `sequenceRep χ A` to a nonzero degree-`n + 1` class with coefficients in `A`. -/
theorem coordinate_connecting_ne_zero (χ : G →* Multiplicative ℤ) (A : Rep.{0} ℤ G) (z : G)
    (hχ : (χ z).toAdd = 1) (hA : ∀ x, A.ρ z x = x) {n : ℕ}
    (e : Ext.{w} (Rep.trivial ℤ G ℤ) (sequenceRep χ A) n) (he : e ≠ 0) :
    ∃ y : Ext.{w} (Rep.trivial ℤ G ℤ) A (n + 1), y ≠ 0 := by
  have hs := differenceSequence_shortExact χ A z hχ hA
  refine ⟨e.comp hs.extClass rfl, ?_⟩
  intro hy
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hs e rfl hy
  exact he (hx.symm.trans (comp_difference_zero χ A z x))

end ThompsonHomology
