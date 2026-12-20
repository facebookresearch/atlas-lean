/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelDiagramTransformations
public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeCanonicalSequence

/-!
# Scalar torsion and coinvariant exact sequences

The existing scalar cokernel row functor supplies a scalar arrow functor via the
native first-arrow functor. Composing it with native kernel and cokernel functors
gives torsion and coinvariant functors. For each actual short exact row, its scalar
self-map supplies the native six-term exact sequence of torsion and coinvariants.
The three component formulas retain the original integer scalar on each row term.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (n : ℤ)

/-- The scalar arrow functor is the native first-arrow image of the existing scalar row functor. -/
def scalarArrowFunctor : C ⥤ Arrow C := scalarCokernelFunctor (C := C) n ⋙ fFunctor

/-- The scalar torsion functor uses the native kernel functor. -/
def scalarTorsionFunctor : C ⥤ C := scalarArrowFunctor (C := C) n ⋙ ker C

/-- The scalar coinvariant functor uses the native cokernel functor. -/
def scalarCoinvariantFunctor : C ⥤ C := scalarArrowFunctor (C := C) n ⋙ coker C

/-- At each original object, scalar torsion is the actual kernel of the scalar map. -/
theorem scalarTorsionFunctor_obj (M : C) :
    (scalarTorsionFunctor (C := C) n).obj M = kernel (n • 𝟙 M) := rfl

/-- At each original object, scalar coinvariants are the actual cokernel of the scalar map. -/
theorem scalarCoinvariantFunctor_obj (M : C) :
    (scalarCoinvariantFunctor (C := C) n).obj M = cokernel (n • 𝟙 M) := rfl

variable (S : ShortComplex C)

/-- The scalar acts on the entire original short complex by its native additive self-map. -/
abbrev scalarRowEndomorphism : S ⟶ S := n • 𝟙 S

/-- The first component retains the original scalar operator. -/
theorem scalarRowEndomorphism_first : (scalarRowEndomorphism n S).τ₁ = n • 𝟙 S.X₁ := by
  let p : (S ⟶ S) →+ (S.X₁ ⟶ S.X₁) :=
    AddMonoidHom.mk' ShortComplex.Hom.τ₁ (fun f g => ShortComplex.add_τ₁ f g)
  simpa only [p, ShortComplex.id_τ₁] using p.map_zsmul n (𝟙 S)

/-- The middle component retains the original scalar operator. -/
theorem scalarRowEndomorphism_middle : (scalarRowEndomorphism n S).τ₂ = n • 𝟙 S.X₂ := by
  let p : (S ⟶ S) →+ (S.X₂ ⟶ S.X₂) :=
    AddMonoidHom.mk' ShortComplex.Hom.τ₂ (fun f g => ShortComplex.add_τ₂ f g)
  simpa only [p, ShortComplex.id_τ₂] using p.map_zsmul n (𝟙 S)

/-- The third component retains the original scalar operator. -/
theorem scalarRowEndomorphism_third : (scalarRowEndomorphism n S).τ₃ = n • 𝟙 S.X₃ := by
  let p : (S ⟶ S) →+ (S.X₃ ⟶ S.X₃) :=
    AddMonoidHom.mk' ShortComplex.Hom.τ₃ (fun f g => ShortComplex.add_τ₃ f g)
  simpa only [p, ShortComplex.id_τ₃] using p.map_zsmul n (𝟙 S)

/-- An actual short exact row gives its native scalar-torsion/coinvariant defect sequence. -/
def scalarRowDefectSequence (hS : S.ShortExact) : ComposableArrows C 5 := by
  letI := hS.epi_g
  letI := hS.mono_f
  exact morphismSnakeCanonicalSequence (scalarRowEndomorphism n S) hS.exact hS.exact

/-- The complete scalar-torsion/coinvariant sequence is exact at all interior objects. -/
theorem scalarRowDefectSequence_exact (hS : S.ShortExact) :
    (scalarRowDefectSequence n S hS).Exact := by
  letI := hS.epi_g
  letI := hS.mono_f
  exact morphismSnakeCanonicalSequence_exact (scalarRowEndomorphism n S) hS.exact hS.exact

/-- The scalar connecting map joins actual torsion of the third term
to coinvariants of the first. -/
def scalarRowConnecting (hS : S.ShortExact) :
    kernel ((scalarRowEndomorphism n S).τ₃) ⟶ cokernel ((scalarRowEndomorphism n S).τ₁) := by
  letI := hS.epi_g
  letI := hS.mono_f
  exact morphismSnakeCanonicalδ (scalarRowEndomorphism n S) hS.exact hS.exact

/-- The connecting object types are the original scalar torsion and coinvariants. -/
theorem scalarRowConnecting_objects (hS : S.ShortExact) :
    kernel ((scalarRowEndomorphism n S).τ₃) = kernel (n • 𝟙 S.X₃) ∧
      cokernel ((scalarRowEndomorphism n S).τ₁) = cokernel (n • 𝟙 S.X₁) := by
  constructor
  · rw [scalarRowEndomorphism_third]
  · rw [scalarRowEndomorphism_first]

end CategoryTheory.ShortComplex
