/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.Extension

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open scoped Simplicial

universe u

example {J C : Type} [Category.{0} J] [Category.{0} C] {o : J} (ho : IsInitial o)
    {E : SSet.{u}} [Quasicategory E] (p : E ⟶ SSet.uliftFunctor.{u}.obj (nerve C))
    [InnerFibration p] (q : SSet.uliftFunctor.{u}.obj (nerve J) ⟶
      SSet.uliftFunctor.{u}.obj (nerve C))
    (h : ∀ s : (SSet.uliftFunctor.{u}.obj (nerve J)) _⦋1⦌, s.down.left = o →
      Transports p (q.app _ s))
    (b : SSet.uliftFunctor.{u}.obj (nerve J) ⊗ ∂Δ[0].toSSet ⟶ E)
    (a : (Subcomplex.ofSimplex (X := SSet.uliftFunctor.{u}.obj (nerve J))
      (ULift.up (ComposableArrows.mk₀ o))).toSSet ⊗ Δ[0] ⟶ E)
    (ha : Extends p q b (Subcomplex.ι _) a) :
    ∃ d : SSet.uliftFunctor.{u}.obj (nerve J) ⊗ Δ[0] ⟶ E, Horizontal p d := by
  obtain ⟨d, _, hd⟩ := extend_at_initial p ho q h b
    (by ext i x; exact False.elim (boundary_zero.le i x.2.property))
    (fun r _ ↦ False.elim (boundary_zero.le _ r.property)) a ha
  exact ⟨d, hd.horizontal⟩
