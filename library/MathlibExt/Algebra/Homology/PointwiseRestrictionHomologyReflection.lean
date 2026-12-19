/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyMorphisms

/-!
# Actual surjective object restriction reflects original homology criteria

Precomposition is the existing native whiskeringLeft functor. Its
evaluated original row map is the evaluation at the image object.
Surjectivity of that actual object map therefore reflects zero, mono,
epi and invertible original homology maps by the native pointwise
criteria. No restriction isomorphism or preservation outcome is given.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (L : K ⥤ J) {S T : ShortComplex (J ⥤ D)}

local notation "P" => (Functor.whiskeringLeft K J D).obj L

/-- Actual surjective object restriction reflects zero of the original homology map. -/
theorem homologyMap_restriction_zero_iff
    (hL : Function.Surjective L.obj) (a : S ⟶ T) :
    homologyMap (P.mapShortComplex.map a) = 0 ↔ homologyMap a = 0 := by
  constructor
  · intro h
    apply (homologyMap_eq_zero_iff_evaluations a).mpr
    intro j
    obtain ⟨k, rfl⟩ := hL j
    simpa only [] using
      (homologyMap_eq_zero_iff_evaluations (P.mapShortComplex.map a)).mp h k
  · intro h
    apply (homologyMap_eq_zero_iff_evaluations (P.mapShortComplex.map a)).mpr
    intro k
    simpa only [] using (homologyMap_eq_zero_iff_evaluations a).mp h (L.obj k)

/-- Actual surjective object restriction reflects monicity of the original homology map. -/
theorem homologyMap_restriction_mono_iff
    (hL : Function.Surjective L.obj) (a : S ⟶ T) :
    Mono (homologyMap (P.mapShortComplex.map a)) ↔ Mono (homologyMap a) := by
  constructor
  · intro h
    apply (mono_homologyMap_iff_evaluations a).mpr
    intro j
    obtain ⟨k, rfl⟩ := hL j
    simpa only [] using
      (mono_homologyMap_iff_evaluations (P.mapShortComplex.map a)).mp h k
  · intro h
    apply (mono_homologyMap_iff_evaluations (P.mapShortComplex.map a)).mpr
    intro k
    simpa only [] using (mono_homologyMap_iff_evaluations a).mp h (L.obj k)

/-- Actual surjective object restriction reflects epicity of original native homology. -/
theorem homologyMap_restriction_epi_iff
    (hL : Function.Surjective L.obj) (a : S ⟶ T) :
    Epi (homologyMap (P.mapShortComplex.map a)) ↔ Epi (homologyMap a) := by
  constructor
  · intro h
    apply (epi_homologyMap_iff_evaluations a).mpr
    intro j
    obtain ⟨k, rfl⟩ := hL j
    simpa only [] using
      (epi_homologyMap_iff_evaluations (P.mapShortComplex.map a)).mp h k
  · intro h
    apply (epi_homologyMap_iff_evaluations (P.mapShortComplex.map a)).mpr
    intro k
    simpa only [] using (epi_homologyMap_iff_evaluations a).mp h (L.obj k)

/-- Actual surjective object restriction reflects original native homology invertibility. -/
theorem homologyMap_restriction_isIso_iff
    (hL : Function.Surjective L.obj) (a : S ⟶ T) :
    IsIso (homologyMap (P.mapShortComplex.map a)) ↔ IsIso (homologyMap a) := by
  rw [← quasiIso_iff, ← quasiIso_iff]
  constructor
  · intro h
    apply (quasiIso_iff_evaluation a).mpr
    intro j
    obtain ⟨k, rfl⟩ := hL j
    simpa only [] using (quasiIso_iff_evaluation (P.mapShortComplex.map a)).mp h k
  · intro h
    apply (quasiIso_iff_evaluation (P.mapShortComplex.map a)).mpr
    intro k
    simpa only [] using (quasiIso_iff_evaluation a).mp h (L.obj k)

/-- Surjective restriction reflects exactness of the actual original diagram row. -/
theorem exact_restriction_iff (hL : Function.Surjective L.obj) (S : ShortComplex (J ⥤ D)) :
    (S.map P).Exact ↔ S.Exact := by
  constructor
  · intro h
    apply (exact_iff_evaluations S).mpr
    intro j
    obtain ⟨k, rfl⟩ := hL j
    simpa only [] using (exact_iff_evaluations (S.map P)).mp h k
  · intro h
    apply (exact_iff_evaluations (S.map P)).mpr
    intro k
    simpa only [] using (exact_iff_evaluations S).mp h (L.obj k)

end CategoryTheory.ShortComplex
