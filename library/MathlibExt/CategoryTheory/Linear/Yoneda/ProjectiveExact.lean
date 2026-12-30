/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of linear co-Yoneda at projective objects

In an `R`-linear abelian category, linear co-Yoneda at a projective object
sends short exact sequences to short exact sequences of `R`-modules. The
kernel universal property gives exactness in the middle, monomorphism
cancellation gives injectivity, and projective lifting gives surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe r u v

namespace CategoryTheory

variable (R : Type r) [Ring R] (C : Type u) [Category.{v} C] [Abelian C] [Linear R C]

/-- A projective source represents an exact native linear Hom functor. -/
theorem linearCoyoneda_shortExact_of_projective (X : C) [Projective X]
    (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map ((linearCoyoneda R C).obj (op X))).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change x ≫ S.g = 0 ↔ ∃ y : X ⟶ S.X₁, y ≫ S.f = x
    constructor
    · intro hx
      refine ⟨hS.fIsKernel.lift (KernelFork.ofι x hx), ?_⟩
      exact hS.fIsKernel.fac (KernelFork.ofι x hx) WalkingParallelPair.zero
    · rintro ⟨y, rfl⟩
      rw [Category.assoc, S.zero, comp_zero]
  · intro x y h
    change x ≫ S.f = y ≫ S.f at h
    exact (cancel_mono S.f).mp h
  · intro x
    refine ⟨Projective.factorThru x S.g, ?_⟩
    exact Projective.factorThru_comp x S.g

end CategoryTheory

end
