/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeComponentCharts

/-!
# The Snake boundary of an endomorphism's cokernel row

For a monic endomorphism a of an object M in an abelian category, the native
cokernel sequence M → M → coker(a) is short exact. The row endomorphism with
components a, a and zero has connecting map equal to the canonical kernel
inclusion of zero on coker(a). Its invertibility is therefore derived from the
actual row construction. Commuting endomorphism squares preserve this boundary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {M : C} (a : M ⟶ M) [Mono a]

/-- The native cokernel row of a monic endomorphism is short exact. -/
theorem cokernelEndomorphismRow_shortExact : (cokernelSequence a).ShortExact where
  exact := cokernelSequence_exact a
  mono_f := inferInstanceAs (Mono a)
  epi_g := inferInstanceAs (Epi (cokernel.π a))

/-- The endomorphism acts on both source terms and by zero on its own cokernel. -/
def cokernelSelfSnakeMorphism : cokernelSequence a ⟶ cokernelSequence a where
  τ₁ := a
  τ₂ := a
  τ₃ := 0
  comm₁₂ := rfl
  comm₂₃ := (cokernel.condition a).trans ((Limits.comp_zero _).symm)

/-- The right component of the cokernel self-action is zero. -/
@[simp] theorem cokernelSelfSnakeMorphism_τ₃ : (cokernelSelfSnakeMorphism a).τ₃ = 0 := rfl

/-- The original cokernel projection lifts into the actual kernel of the zero right component. -/
def cokernelSelfSnakeLift : M ⟶ kernel ((cokernelSelfSnakeMorphism a).τ₃) :=
  kernel.lift ((cokernelSelfSnakeMorphism a).τ₃) (cokernel.π a)
    (by rw [cokernelSelfSnakeMorphism_τ₃, Limits.comp_zero])

/-- The lift retains the original cokernel projection as its kernel characteristic. -/
@[reassoc] theorem cokernelSelfSnakeLift_ι :
    cokernelSelfSnakeLift a ≫ kernel.ι ((cokernelSelfSnakeMorphism a).τ₃) = cokernel.π a :=
  kernel.lift_ι _ _ _

/-- The original projection lift is epic, since the zero-kernel inclusion is invertible. -/
instance cokernelSelfSnakeLift_epi : Epi (cokernelSelfSnakeLift a) := by
  letI : Epi (cokernelSelfSnakeLift a ≫ kernel.ι ((cokernelSelfSnakeMorphism a).τ₃)) := by
    rw [cokernelSelfSnakeLift_ι]
    infer_instance
  exact epi_of_epi (cokernelSelfSnakeLift a) (kernel.ι ((cokernelSelfSnakeMorphism a).τ₃))

/-- The native connecting boundary of the actual cokernel-row self-action. -/
def cokernelSelfSnakeBoundary : kernel ((cokernelSelfSnakeMorphism a).τ₃) ⟶ cokernel a := by
  let hrow := cokernelEndomorphismRow_shortExact a
  letI := hrow.mono_f
  letI := hrow.epi_g
  exact morphismSnakeCanonicalδ (cokernelSelfSnakeMorphism a) hrow.exact hrow.exact

/-- Compatible identity lifts compute the connecting boundary on every original projection. -/
@[reassoc] theorem cokernelSelfSnakeLift_boundary :
    cokernelSelfSnakeLift a ≫ cokernelSelfSnakeBoundary a = cokernel.π a := by
  let hrow := cokernelEndomorphismRow_shortExact a
  letI := hrow.mono_f
  letI := hrow.epi_g
  have h₂ : (𝟙 M) ≫ (cokernelSequence a).g =
      cokernelSelfSnakeLift a ≫ kernel.ι ((cokernelSelfSnakeMorphism a).τ₃) := by
    change (𝟙 M) ≫ cokernel.π a = _
    simp only [Category.id_comp, cokernelSelfSnakeLift_ι]
  have h₁ : (𝟙 M) ≫ (cokernelSequence a).f =
      (𝟙 M) ≫ (cokernelSelfSnakeMorphism a).τ₂ := rfl
  simpa only [cokernelSelfSnakeBoundary, Category.id_comp] using
    (morphismSnakeCanonicalδ_eq (cokernelSelfSnakeMorphism a) hrow.exact hrow.exact
      (cokernelSelfSnakeLift a) (𝟙 M) (𝟙 M) h₂ h₁)

/-- The actual connecting boundary is the canonical zero-kernel inclusion, with positive sign. -/
theorem cokernelSelfSnakeBoundary_eq_ι :
    cokernelSelfSnakeBoundary a = kernel.ι ((cokernelSelfSnakeMorphism a).τ₃) := by
  apply (cancel_epi (cokernelSelfSnakeLift a)).1
  rw [cokernelSelfSnakeLift_boundary, cokernelSelfSnakeLift_ι]

/-- The connecting boundary is invertible because the original right component is zero. -/
instance cokernelSelfSnakeBoundary_isIso : IsIso (cokernelSelfSnakeBoundary a) := by
  rw [cokernelSelfSnakeBoundary_eq_ι]
  change IsIso (kernel.ι (0 : cokernel a ⟶ cokernel a))
  infer_instance

variable {N : C} (b : N ⟶ N) [Mono b] (u : M ⟶ N) (w : a ≫ u = u ≫ b)

/-- Commuting endomorphisms induce the native cokernel map between the two actual boundaries. -/
@[reassoc] theorem cokernelSelfSnakeBoundary_naturality :
    cokernelSelfSnakeBoundary a ≫ cokernel.map a b u u w =
      kernel.map ((cokernelSelfSnakeMorphism a).τ₃) ((cokernelSelfSnakeMorphism b).τ₃)
        (cokernel.map a b u u w) (cokernel.map a b u u w) (by simp) ≫
          cokernelSelfSnakeBoundary b := by
  rw [cokernelSelfSnakeBoundary_eq_ι, cokernelSelfSnakeBoundary_eq_ι]
  simp only [kernel.map, kernel.lift_ι]

end CategoryTheory.ShortComplex
