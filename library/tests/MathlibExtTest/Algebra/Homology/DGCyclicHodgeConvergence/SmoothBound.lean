/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.SmoothBound
import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Actions

/-!
# Reduction to one representable over the enveloping DG category of an algebra
-/

open CategoryTheory Limits
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels

universe u

variable {k : Type u} [Field k] (A : DGAlgebra k)

private noncomputable abbrev E := enveloping (algebraCategory A) (algebraCategory A)

example (D : EnvelopingModuleModel (diagonal (algebraCategory A)))
    (hs : IsHomologicallySmooth (algebraCategory A) D)
    (T : EnrichedFunctor (Cochains k) (RightModule k (E A)) (Cochains k))
    (hT : ∀ {V W : RightModule k (E A)} (f : V ⟶ W),
      moduleWeakEquivalences (fun x ↦ canonicalEvaluation x) f → QuasiIso (onClosed T f))
    (hb : ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj (freeModule k (point A))).homology n)) :
    ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj D.module).homology n) := by
  refine bounded_perfect T hT ?_ D.module hs
  rintro ⟨⟨⟨⟩⟩, ⟨⟩⟩
  exact hb
