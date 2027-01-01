/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua

Portions of this file are adapted from:

`LeanPool/GrothendieckVanishing/ClosedImmersionCohomology.lean` (LeanPool/lean-pool):
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Vasily Ilin, Brian Nugent

Copyright (c) 2026 @junekim623, Muse. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent, @junekim623, Muse

The cokernel comparison follows the short-exact-sequence argument in
Hartshorne, *Algebraic Geometry* (1977).
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exactness transport and universal cokernel comparisons

Let S be an exact short complex in a category with zero morphisms. An epimorphism on the first
object, an isomorphism on the middle object and a monomorphism on the third object, compatible
with two specified target arrows, transport both the zero composite and exactness to the target
complex. Three object isomorphisms are the special case.

In a preadditive balanced category, if S₁ → S₂ → S₃ is exact, S₁ → S₂ has a cokernel and the
second arrow is an epimorphism, then the universal map coker(S₁ → S₂) → S₃ is an isomorphism.
The abelian case (the short-exact-sequence argument in Hartshorne) is the special case.
-/

@[expose] public section

namespace CategoryTheory.ShortComplex

open Category Limits

/-- Let E have zero morphisms and let S be an exact short complex. Suppose the epimorphism
e₁ : S₁ → A, the isomorphism e₂ : S₂ ≅ B and the monomorphism e₃ : S₃ → D satisfy
e₂ ∘ S.f = f ∘ e₁ and e₃ ∘ S.g = g ∘ e₂ for f : A → B and g : B → D.
Then g ∘ f=0 and the resulting short complex A → B → D is exact. The case where e₁, e₂ and e₃
are all isomorphisms is the special case. -/
lemma exists_exact_of_iso {E : Type*} [Category E] [HasZeroMorphisms E]
    (S : ShortComplex E) (hS : S.Exact) {A B C : E}
    (e₁ : S.X₁ ⟶ A) [Epi e₁] (e₂ : S.X₂ ≅ B) (e₃ : S.X₃ ⟶ C) [Mono e₃]
    (f : A ⟶ B) (g : B ⟶ C)
    (hf : e₁ ≫ f = S.f ≫ e₂.hom)
    (hg : e₂.hom ≫ g = S.g ≫ e₃) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact := by
  have hw : f ≫ g = 0 := by
    apply (cancel_epi e₁).mp
    calc
      e₁ ≫ (f ≫ g) = S.f ≫ (e₂.hom ≫ g) := by
        rw [← Category.assoc, hf, Category.assoc]
      _ = S.f ≫ (S.g ≫ e₃) := by rw [hg]
      _ = 0 := by rw [← Category.assoc, S.zero, zero_comp]
      _ = e₁ ≫ 0 := (comp_zero).symm
  let φ : S ⟶ ShortComplex.mk f g hw := ShortComplex.homMk e₁ e₂.hom e₃ hf hg
  have : Epi φ.τ₁ := (inferInstance : Epi e₁)
  have : IsIso φ.τ₂ := (inferInstance : IsIso e₂.hom)
  have : Mono φ.τ₃ := (inferInstance : Mono e₃)
  exact ⟨hw, (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hS⟩

/-- Let E be preadditive and balanced, and let S₁ → S₂ → S₃ be exact with S₁ → S₂ having a
cokernel. If S₂ → S₃ is an epimorphism, the universal cokernel map coker(S₁ → S₂) → S₃ induced by
the second arrow is an isomorphism. The abelian case is the special case. -/
lemma Exact.isIso_cokernel_desc {E : Type*} [Category E] [Preadditive E] [Balanced E]
    {S : ShortComplex E} [HasCokernel S.f] (hS : S.Exact) [Epi S.g] :
    IsIso (cokernel.desc S.f S.g S.zero) := by
  exact (IsColimit.nonempty_isColimit_iff_isIso_desc (cokernelIsCokernel S.f)).mp
    ⟨hS.gIsCokernel⟩

/-- Let E be preadditive and balanced, and let S₁ → S₂ → S₃ be exact with S₁ → S₂ having a
cokernel and the second arrow an epimorphism. The canonical isomorphism coker(S₁ → S₂) ≅ S₃ is the
one induced by the universal cokernel factorization of S₂ → S₃. The abelian case is the special
case. -/
noncomputable def cokernelDescIsoOfExactOfEpi {E : Type*} [Category E]
    [Preadditive E] [Balanced E] {S : ShortComplex E} [HasCokernel S.f] (hS : S.Exact) [Epi S.g] :
    cokernel S.f ≅ S.X₃ :=
  @asIso _ _ _ _ (cokernel.desc S.f S.g S.zero) hS.isIso_cokernel_desc

@[simp]
theorem cokernelDescIsoOfExactOfEpi_hom {E : Type*} [Category E]
    [Preadditive E] [Balanced E] {S : ShortComplex E} [HasCokernel S.f] (hS : S.Exact) [Epi S.g] :
    (cokernelDescIsoOfExactOfEpi hS).hom =
      cokernel.desc S.f S.g S.zero :=
  rfl

end CategoryTheory.ShortComplex
