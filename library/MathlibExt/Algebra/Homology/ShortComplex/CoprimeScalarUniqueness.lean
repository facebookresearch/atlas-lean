/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSplitting

/-!
# Uniqueness of a splitting with coprime endpoint supports

Every cross map from the third endpoint to the first endpoint vanishes by the
original coprime annihilators. The native splitting identities then identify
any two sections and retractions. In particular, the exact splitting computed
from a Bezout equation is independent of the integer coefficients chosen for
that equation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (S : ShortComplex C) (n m a b : ℤ)

/-- The endpoint annihilators identify any two native splitting sections. -/
theorem coprimeScalarSplitting_section_eq (s t : S.Splitting)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
    (hbez : a * n + b * m = 1) : s.s = t.s := by
  have hz : s.s ≫ t.r = 0 :=
    hom_eq_zero_of_coprime_scalar_supports m n b a (s.s ≫ t.r) hm hn
      (by simpa only [mul_comm, add_comm] using hbez)
  calc
    s.s = s.s ≫ 𝟙 S.X₂ := (Category.comp_id _).symm
    _ = s.s ≫ (t.r ≫ S.f + S.g ≫ t.s) := by rw [t.id]
    _ = (s.s ≫ t.r) ≫ S.f + (s.s ≫ S.g) ≫ t.s := by
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
    _ = t.s := by
      rw [hz, Limits.zero_comp, s.s_g, Category.id_comp, zero_add]

/-- The endpoint annihilators identify any two native splitting retractions. -/
theorem coprimeScalarSplitting_retraction_eq (s t : S.Splitting)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
    (hbez : a * n + b * m = 1) : s.r = t.r := by
  have hz : s.s ≫ t.r = 0 :=
    hom_eq_zero_of_coprime_scalar_supports m n b a (s.s ≫ t.r) hm hn
      (by simpa only [mul_comm, add_comm] using hbez)
  symm
  calc
    t.r = 𝟙 S.X₂ ≫ t.r := (Category.id_comp _).symm
    _ = (s.r ≫ S.f + S.g ≫ s.s) ≫ t.r := by rw [s.id]
    _ = s.r ≫ (S.f ≫ t.r) + S.g ≫ (s.s ≫ t.r) := by
      rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = s.r := by
      rw [t.f_r, hz, Limits.comp_zero, Category.comp_id, add_zero]

/-- Original coprime endpoint data makes the native splitting data unique. -/
theorem coprimeScalarSplitting_eq (s t : S.Splitting)
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
    (hbez : a * n + b * m = 1) : s = t :=
  Splitting.ext_r s t (coprimeScalarSplitting_retraction_eq S n m a b s t hn hm hbez)

/-- Splitting uniqueness is available as an explicit subsingleton witness. -/
theorem coprimeScalarSplitting_subsingleton
    (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)
    (hbez : a * n + b * m = 1) : Subsingleton S.Splitting :=
  ⟨fun s t => coprimeScalarSplitting_eq S n m a b s t hn hm hbez⟩

end CategoryTheory.ShortComplex
