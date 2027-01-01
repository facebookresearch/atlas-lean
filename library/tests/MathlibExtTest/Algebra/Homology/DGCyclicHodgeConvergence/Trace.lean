/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Trace

/-!
# The trace on a closed map and on the diagonal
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

variable {k : Type u} [CommRing k] (A : DGAlgebra k) (V : Coeff A)

example (W : Coeff A) (f : V ⟶ W) (x : (block A V 1).X 1) :
    ((onClosed (traceFunctor A) f).f 0).hom ((bar A V).inc 0 1 rfl x) =
      (bar A W).inc 0 1 rfl (((blockMap A f 1).f 1).hom x) :=
  trace_inc A f 1 (p := 1) (q := 0) rfl x

example (D : EnvelopingModuleModel (diagonal (algebraCategory A))) (M : HochschildMixedModel A) :
    Nonempty ((traceFunctor A).obj D.module ≅ M.total.complex) :=
  ⟨diagonalTotalIso A D M.total⟩
