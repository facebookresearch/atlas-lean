/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DeltaFunctor

/-!
# Faithful observation of short exact sequences and derived boundaries

A faithful functor out of an abelian category reflects isomorphisms. If it
preserves kernels or cokernels, the comparison maps identify the kernel or
cokernel of an observed commuting square with the image of the corresponding
map. Thus invertibility can be checked on the observed square.

For a morphism of short exact sequences, observing invertible endpoint maps is
enough to recover an isomorphism of the whole sequence. An isomorphism of short
exact sequences conjugates every ordinary left- or right-derived connecting
map by its two endpoint maps.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uE vE uB vB uA vA

namespace CategoryTheory

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {B : Type uB} [Category.{vB} B]

namespace Limits

variable [Abelian B] (G : E ⥤ B) [G.Additive] [G.Faithful]
  {X Y X' Y' : E} (f : X ⟶ Y) (f' : X' ⟶ Y')
  (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f')

/-- A faithful additive functor preserving finite limits detects invertibility
of the kernel map of a commuting square on the kernel of the mapped square. -/
theorem kernel_map_isIso_iff_of_faithful [PreservesFiniteLimits G] :
    IsIso (kernel.map (G.map f) (G.map f') (G.map a) (G.map b)
      (by rw [← G.map_comp, h, G.map_comp])) ↔ IsIso (kernel.map f f' a b h) := by
  calc
    _ ↔ IsIso (kernelComparison f G ≫
        kernel.map (G.map f) (G.map f') (G.map a) (G.map b)
          (by rw [← G.map_comp, h, G.map_comp])) := by
      simp only [isIso_comp_left_iff]
    _ ↔ IsIso (G.map (kernel.map f f' a b h) ≫ kernelComparison f' G) := by
      rw [kernelComparison_comp_kernel_map]
    _ ↔ IsIso (G.map (kernel.map f f' a b h)) := by
      simp only [isIso_comp_right_iff]
    _ ↔ IsIso (kernel.map f f' a b h) := isIso_iff_of_reflects_iso _ G

/-- A faithful additive functor preserving finite colimits detects invertibility
of the cokernel map of a commuting square on the cokernel of the mapped square. -/
theorem cokernel_map_isIso_iff_of_faithful [PreservesFiniteColimits G] :
    IsIso (cokernel.map (G.map f) (G.map f') (G.map a) (G.map b)
      (by rw [← G.map_comp, h, G.map_comp])) ↔ IsIso (cokernel.map f f' a b h) := by
  calc
    _ ↔ IsIso (cokernel.map (G.map f) (G.map f') (G.map a) (G.map b)
        (by rw [← G.map_comp, h, G.map_comp]) ≫ cokernelComparison f' G) := by
      simp only [isIso_comp_right_iff]
    _ ↔ IsIso (cokernelComparison f G ≫ G.map (cokernel.map f f' a b h)) := by
      rw [cokernel_map_comp_cokernelComparison]
    _ ↔ IsIso (G.map (cokernel.map f f' a b h)) := by
      simp only [isIso_comp_left_iff]
    _ ↔ IsIso (cokernel.map f f' a b h) := isIso_iff_of_reflects_iso _ G

end Limits

namespace ShortComplex

/-- A morphism of short exact sequences is invertible exactly when a faithful
observer sees invertible first and third components. The middle component
follows from the short exact five lemma. -/
theorem isIso_iff_of_faithful_endpoints (G : E ⥤ B) [G.Faithful]
    {S S' : ShortExactSequences E} (φ : S ⟶ S') :
    IsIso φ ↔ IsIso (G.map φ.hom.τ₁) ∧ IsIso (G.map φ.hom.τ₃) := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₃⟩
    letI := h₁
    letI := h₃
    letI : IsIso φ.hom.τ₁ := isIso_of_reflects_iso _ G
    letI : IsIso φ.hom.τ₃ := isIso_of_reflects_iso _ G
    letI : IsIso φ.hom.τ₂ :=
      isIso₂_of_shortExact_of_isIso₁₃ φ.hom S.property S'.property
    exact (ObjectProperty.isIso_hom_iff φ).mp (isIso_of_isIso φ.hom)

variable {A : Type uA} [Category.{vA} A] [Abelian A]

/-- An isomorphism `e : S ≅ S'` of short exact sequences conjugates the ordinary
right-derived boundary in degree `q` by `R^q T(e₃⁻¹)` and `R^(q+1) T(e₁)`. -/
theorem rightDerivedConnecting_conjugate [HasInjectiveResolutions E]
    (T : E ⥤ A) [T.Additive] {S S' : ShortExactSequences E} (e : S ≅ S') (q : ℕ) :
    (Functor.rightDerivedConnecting T q).app S' =
      (T.rightDerived q).map e.inv.hom.τ₃ ≫
        (Functor.rightDerivedConnecting T q).app S ≫
          (T.rightDerived (q + 1)).map e.hom.hom.τ₁ := by
  have h₃ : e.hom.hom.τ₃ ≫ e.inv.hom.τ₃ = 𝟙 _ :=
    congrArg (fun φ : S ⟶ S => φ.hom.τ₃) e.hom_inv_id
  have h := (Functor.rightDerivedConnecting T q).naturality e.hom
  change (T.rightDerived q).map e.hom.hom.τ₃ ≫
      (Functor.rightDerivedConnecting T q).app S' =
    (Functor.rightDerivedConnecting T q).app S ≫
      (T.rightDerived (q + 1)).map e.hom.hom.τ₁ at h
  apply (cancel_epi ((T.rightDerived q).map e.hom.hom.τ₃)).mp
  simpa only [← Category.assoc, ← Functor.map_comp, h₃, Functor.map_id,
    Category.id_comp] using h

/-- An isomorphism `e : S ≅ S'` of short exact sequences conjugates the ordinary
left-derived boundary in degree `q` by `L_(q+1) T(e₃⁻¹)` and `L_q T(e₁)`. -/
theorem leftDerivedConnecting_conjugate [HasProjectiveResolutions E]
    (T : E ⥤ A) [T.Additive] {S S' : ShortExactSequences E} (e : S ≅ S') (q : ℕ) :
    LeftDerivedDelta.LDdelta T q S'.obj S'.property =
      (T.leftDerived (q + 1)).map e.inv.hom.τ₃ ≫
        LeftDerivedDelta.LDdelta T q S.obj S.property ≫
          (T.leftDerived q).map e.hom.hom.τ₁ := by
  have h₃ : e.hom.hom.τ₃ ≫ e.inv.hom.τ₃ = 𝟙 _ :=
    congrArg (fun φ : S ⟶ S => φ.hom.τ₃) e.hom_inv_id
  apply (cancel_epi ((T.leftDerived (q + 1)).map e.hom.hom.τ₃)).mp
  simpa only [← Category.assoc, ← Functor.map_comp, h₃, Functor.map_id,
    Category.id_comp] using
    LeftDerivedDelta.LDdelta_natural T q S'.obj S.obj e.hom.hom S'.property S.property

end ShortComplex

end CategoryTheory
