/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Length

/-!
# Length descent for objectwise quasi-isomorphisms
-/

open CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
open MathlibExt.CategoryTheory.DGBarDiagonalModels

universe u

variable {k : Type u} [Field k] (A : DGAlgebra k) (V : Coeff A)

example (W : Coeff A) (f : V ⟶ W)
    (hf : ∀ x, QuasiIso (moduleComponent f x)) :
    QuasiIso (onClosed (traceFunctor A) f) :=
  trace_quasi A f hf

example (P : Columns k) : QuasiIso (𝟙 P.total) := by
  refine Columns.quasi_total (𝟙 P.total) (fun l ↦ 𝟙 (P.term l)) ?_ (fun _ ↦ inferInstance)
  intros
  rfl
