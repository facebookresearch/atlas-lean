/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.Products
public import MathlibExt.Algebra.Homology.KInjective.Triangles
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# K-injective sequential homotopy limits and actual split limit sequences

The existing sequential difference is a map between products of the original
complexes. Native mapping-cone and shift closure therefore give K-injectivity
of its shifted cone. When the original limit short complex is degreewise split,
native first-term closure gives K-injectivity of its actual inverse limit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The native difference cone of a tower of K-injective complexes is K-injective. -/
theorem isKInjective_sequentialDifferenceCone (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    [∀ n : ℕ, (T.obj (Opposite.op n)).IsKInjective] :
    (mappingCone (sequentialDifference T)).IsKInjective := by
  letI : (sequentialProduct T).IsKInjective :=
    isKInjective_pi (fun n : ℕ => T.obj (Opposite.op n))
      (fun n => inferInstanceAs ((T.obj (Opposite.op n)).IsKInjective))
  exact isKInjective_mappingCone (sequentialDifference T)

/-- The native shifted difference cone, the sequential homotopy-limit model, is K-injective. -/
theorem isKInjective_sequentialHomotopyLimit (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    [∀ n : ℕ, (T.obj (Opposite.op n)).IsKInjective] :
    ((mappingCone (sequentialDifference T))⟦(-1 : ℤ)⟧).IsKInjective := by
  letI := isKInjective_sequentialDifferenceCone T
  infer_instance

/-- An actual degreewise-split native limit short complex has a K-injective first term. -/
theorem isKInjective_limit_of_degreewiseSplit (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) [HasLimit T]
    [∀ n : ℕ, (T.obj (Opposite.op n)).IsKInjective]
    (σ : ∀ q : ℤ, ((sequentialLimitShortComplex T).map
      (HomologicalComplex.eval C (.up ℤ) q)).Splitting) :
    (limit T).IsKInjective := by
  let S : ShortComplex (CochainComplex C ℤ) := sequentialLimitShortComplex T
  have productKInjective : (sequentialProduct T).IsKInjective :=
    isKInjective_pi (fun n : ℕ => T.obj (Opposite.op n))
      (fun n => inferInstanceAs ((T.obj (Opposite.op n)).IsKInjective))
  letI : S.X₂.IsKInjective := by
    change (sequentialProduct T).IsKInjective
    exact productKInjective
  letI : S.X₃.IsKInjective := by
    change (sequentialProduct T).IsKInjective
    exact productKInjective
  change S.X₁.IsKInjective
  exact isKInjective_first_of_degreewiseSplit S σ

end CochainComplex
