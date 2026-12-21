/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UpperEnvelope

open MathlibExt.GameTheory Convexity LemkeHowsonWanted

-- A strictly lower line cannot be a best response, even if it crosses another line there.
example {M : Type*} [Fintype M] [Nonempty M] (A : M → Fin 2 → ℝ) (i : M)
    (y : StdSimplex ℝ (Fin 2))
    (h : (1 - y.weights 1) * A i 0 + y.weights 1 * A i 1 < UpperEnvelope.height A (y.weights 1)) :
    i ∉ bestResponses₁ A y := fun hb => h.ne ((UpperEnvelope.bestResponse_iff_touches A y i).mp hb)
