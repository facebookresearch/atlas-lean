/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCategoryHochschildTrace

/-!
# Low bar degrees of the Hochschild trace
-/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] (C : DGCat k) (r : ℤ)

example : (dg_category_hochschild_trace k C).termIso r = Iso.refl _ := rfl

private lemma trace_d (n : ℕ) (x : TraceSummand C r n) :
    (dg_category_hochschild_trace k C).complex.d r (r + 1) (includeTrace C r n x) =
      (-1 : ℤ) ^ n • traceInternalBlock C r n x + traceFaceBlock C r n x := by
  simp only [dg_category_hochschild_trace, CochainComplex.of, CochainComplex.of_d]
  change traceDifferential C r (includeTrace C r n x) = _
  simp [traceDifferential, includeTrace]

-- There is no face out of bar degree zero.
example (x : TraceSummand C r 0) :
    (dg_category_hochschild_trace k C).complex.d r (r + 1) (includeTrace C r 0 x) =
      traceInternalBlock C r 0 x := by
  simpa [traceFaceBlock] using! trace_d C r 0 x

-- The first positive bar degree negates the internal differential but not the face block.
example (x : TraceSummand C r 1) :
    (dg_category_hochschild_trace k C).complex.d r (r + 1) (includeTrace C r 1 x) =
      -traceInternalBlock C r 1 x + traceFaceBlock C r 1 x := by
  simpa using! trace_d C r 1 x
