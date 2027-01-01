/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.EulerPoleCover

open NumberField MathlibExt.NumberTheory.SmoothNumberGaps

-- A single extension cannot supply two equal-norm lifts at almost all primes.
example {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    {P : {P : Ideal (𝓞 K) // Prime P} | ¬ HasNormLifts L 2 P}.Infinite := by
  simpa using infinite_few_lifts (K := K) (fun _ : Unit => L)
    (by simp : Fintype.card Unit < 2)
