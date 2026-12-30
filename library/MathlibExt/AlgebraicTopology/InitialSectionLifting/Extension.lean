/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.StarPairing
public import MathlibExt.AlgebraicTopology.InitialSectionLifting.Parameters

/-!
# Extending a parameter family from an initial vertex

The regular pairing on the lifted nerve attaches chains by zero horns.
The projected edges needed for the one-dimensional attachments all start
at the initial vertex.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open Subcomplex.PairingCore CategoricalCocartesianSections

variable {C : Type u} [Category.{v} C] {E A : SSet.{max w v u}}
    (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C)) [Quasicategory E] [InnerFibration p]
    {m n : ℕ}

private lemma step (q : A ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    (b : A ⊗ ∂Δ[n].toSSet ⟶ E) (hb : b ≫ p = fst _ _ ≫ q) (hh : Horizontal p b)
    (c : Δ[m + 1] ⟶ A)
    (hl : m = 0 → n = 0 → Transports p ((c ≫ q).app _ (front m))) :
    CanFill (compatible p q b) 0 c := by
  intro a ha
  rw [related_iff] at ha
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := fill_relative p (c ≫ q) hl
    ((transpose _ _ _).symm a) (c ▷ _ ≫ b)
    (by rw [ha.over, Category.assoc])
    (by rw [Category.assoc, hb, whiskerRight_fst_assoc])
    (by rw [← Category.assoc, ← comp_whiskerRight, ha.boundary])
    ha.horizontal (fun r e ↦ hh r (c.app _ e))
  refine ⟨transpose _ _ _ d, ?_, ?_⟩
  · rw [← transpose_comp, h₁, Equiv.apply_symm_apply]
  · rw [related_iff, Equiv.symm_apply_apply]
    exact ⟨h₃, h₂.symm, h₄⟩

/-- For an inner fibration from a quasicategory to a lifted ordinary nerve,
extend a horizontal family on the boundary of a parameter simplex, preserving
a specified extension at an initial vertex of a small indexing category.
Only transports over the images of arrows out of that vertex are required. -/
public lemma extend_at_initial {J : Type} [Category.{0} J] {o : J} (ho : IsInitial o)
    (q : SSet.uliftFunctor.{max w v u}.obj (nerve J) ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    (hl : ∀ s : (SSet.uliftFunctor.{max w v u}.obj (nerve J)) _⦋1⦌, s.down.left = o →
      Transports p (q.app _ s))
    (b : SSet.uliftFunctor.{max w v u}.obj (nerve J) ⊗ ∂Δ[n].toSSet ⟶ E)
    (hb : b ≫ p = fst _ _ ≫ q) (hh : Horizontal p b)
    (a : (Subcomplex.ofSimplex (X := SSet.uliftFunctor.{max w v u}.obj (nerve J))
      (ULift.up (ComposableArrows.mk₀ o))).toSSet ⊗ Δ[n] ⟶ E)
    (ha : Extends p q b (Subcomplex.ι _) a) :
    ∃ d : SSet.uliftFunctor.{max w v u}.obj (nerve J) ⊗ Δ[n] ⟶ E,
      (Subcomplex.ι _) ▷ _ ≫ d = a ∧ Extends p q b (𝟙 _) d := by
  have hr : Related (compatible p q b) (Subcomplex.ι _) (transpose _ _ _ a) := by
    rw [related_iff, Equiv.symm_apply_apply]
    exact ha
  obtain ⟨d, hd, he⟩ := SSet.NerveInitial.extend ho hr (by
    intro m s hs _
    apply step p q b hb hh
    intro _ _
    exact hl _ hs)
  refine ⟨(transpose _ _ _).symm d, ?_, (related_iff _ _ _ _ _).mp he⟩
  apply (transpose _ _ _).injective
  rw [transpose_comp, Equiv.apply_symm_apply, hd]

end MathlibExt.AlgebraicTopology.InitialSectionLifting
