/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.UpperBound
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Actual short exact model maps under finite ordinary dimension

An actual short exact cochain sequence with termwise-injective first term
splits degreewise. Every additive coefficient functor therefore preserves
this short exact sequence, even when the cochain sequences are unbounded.
Finite ordinary dimension sends the actual acyclic injective outside term
to an acyclic complex; the native homology sequence then retains the
quasi-isomorphism of the corresponding actual model map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Category Limits HomologicalComplex
open ZeroObject

universe u v u' v'

namespace CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)

include hS in
/-- An actual acyclic last complex makes the first map of a short exact
cochain sequence a quasi-isomorphism, by the two adjacent native fragments. -/
lemma quasiIso_first_of_acyclic_last (h₃ : S.X₃.Acyclic) : QuasiIso S.f := by
  constructor
  intro i
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
  let T₁ := ShortComplex.mk (hS.δ (i - 1) i (by simp))
    (homologyMap S.f i) (hS.δ_comp (i - 1) i (by simp))
  have hT₁ : T₁.Exact := hS.homology_exact₁ (i - 1) i (by simp)
  have hδ : T₁.f = 0 := (h₃ (i - 1)).isZero_homology.eq_of_src _ _
  have hmono : Mono (homologyMap S.f i) :=
    (ShortComplex.exact_iff_mono (S := T₁) hδ).1 hT₁
  let T₂ := ShortComplex.mk (homologyMap S.f i) (homologyMap S.g i)
    (by rw [← HomologicalComplex.homologyMap_comp, S.zero,
      HomologicalComplex.homologyMap_zero])
  have hT₂ : T₂.Exact := hS.homology_exact₂ i
  have hg : T₂.g = 0 := (h₃ i).isZero_homology.eq_of_tgt _ _
  have hepi : Epi (homologyMap S.f i) :=
    (ShortComplex.exact_iff_epi (S := T₂) hg).1 hT₂
  letI := hmono
  letI := hepi
  exact isIso_of_mono_of_epi (homologyMap S.f i)

include hS in
/-- An actual acyclic first complex makes the last map of a short exact
cochain sequence a quasi-isomorphism, using the same native homology maps. -/
lemma quasiIso_last_of_acyclic_first (h₁ : S.X₁.Acyclic) : QuasiIso S.g := by
  constructor
  intro i
  rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
  let T₂ := ShortComplex.mk (homologyMap S.f i) (homologyMap S.g i)
    (by rw [← HomologicalComplex.homologyMap_comp, S.zero,
      HomologicalComplex.homologyMap_zero])
  have hT₂ : T₂.Exact := hS.homology_exact₂ i
  have hf : T₂.f = 0 := (h₁ i).isZero_homology.eq_of_src _ _
  have hmono : Mono (homologyMap S.g i) :=
    (ShortComplex.exact_iff_mono (S := T₂) hf).1 hT₂
  let T₃ := ShortComplex.mk (homologyMap S.g i) (hS.δ i (i + 1) (by simp))
    (hS.comp_δ i (i + 1) (by simp))
  have hT₃ : T₃.Exact := hS.homology_exact₃ i (i + 1) (by simp)
  have hδ : T₃.g = 0 := (h₁ (i + 1)).isZero_homology.eq_of_tgt _ _
  have hepi : Epi (homologyMap S.g i) :=
    (ShortComplex.exact_iff_epi (S := T₃) hδ).1 hT₃
  letI := hmono
  letI := hepi
  exact isIso_of_mono_of_epi (homologyMap S.g i)

end CochainComplex.OrdinaryRightDerivedAmplitude

namespace CategoryTheory.Functor

open CochainComplex.OrdinaryRightDerivedAmplitude

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Degreewise injectivity of the first term splits an actual short exact
cochain sequence. The additive coefficient functor preserves each actual
splitting, proving short exactness without a left-exactness hypothesis on it. -/
lemma mappedShortExact_of_termwise_injective_first
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    [∀ i : ℤ, Injective (S.X₁.X i)] :
    (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  let s := hSi.splittingOfInjective
  change ((S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).map F).ShortExact
  exact (s.map F).shortExact

/-- Finite ordinary dimension retains a quasi-isomorphism of the first
map of an actual short exact model sequence when its first and last terms
are termwise injective. No acyclicity of the mapped quotient is assumed. -/
lemma mappedQuasiIso_first_of_shortExact {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    [∀ i : ℤ, Injective (S.X₁.X i)] [∀ i : ℤ, Injective (S.X₃.X i)]
    [QuasiIso S.f] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map S.f) := by
  have h₃ : S.X₃.Acyclic := hS.acyclic_X₃ inferInstance
  exact quasiIso_first_of_acyclic_last _
    (F.mappedShortExact_of_termwise_injective_first S hS)
    (F.mappedInjectiveComplex_acyclic hF S.X₃ h₃)

/-- Finite ordinary dimension retains a quasi-isomorphism of the last
map of an actual short exact model sequence with termwise-injective kernel.
Its mapped kernel acyclicity is earned from the ordinary dimension bound. -/
lemma mappedQuasiIso_last_of_shortExact {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    [∀ i : ℤ, Injective (S.X₁.X i)] [QuasiIso S.g] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map S.g) := by
  have h₁ : S.X₁.Acyclic := hS.acyclic_X₁ inferInstance
  exact quasiIso_last_of_acyclic_first _
    (F.mappedShortExact_of_termwise_injective_first S hS)
    (F.mappedInjectiveComplex_acyclic hF S.X₁ h₁)

end CategoryTheory.Functor
