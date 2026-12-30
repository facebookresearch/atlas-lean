/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Images

/-!
# The graded piece in bidegree zero
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology
open DGCyclicMixedModels DGCyclicHodgeModels DGCyclicHodgeConvergence

universe u

variable {k : Type u} [Field k] {A : DGAlgebra k} (M : HochschildMixedModel A)

noncomputable example (C : PolynomialCyclicModel M) (H : HodgeFiltrationModel C) (b : ℤ)
    (hb : ∀ i : ℤ, b < i → IsZero (M.total.complex.homology i)) :
    ((hodgeSpectralSequence H).page (threshold 0 0 b) (threshold_pos _ _ _)).X (0, 0) ≅
      gradedCyclicHomology H 0 0 := by
  simpa using pageIso H hb 0 0 _ (threshold_pos 0 0 b) le_rfl
