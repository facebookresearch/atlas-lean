/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicTraceZeroExplicitPreimage

open MetaMathlibExt Finset

example {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (σ : E ≃ₐ[K] E) (hs : Subgroup.zpowers σ = ⊤) (x u : E) (hx : Algebra.trace K E x = 0)
    (hu : Algebra.trace K E u = 1) :
    let w := ∑ j ∈ range (orderOf σ), (∑ i ∈ range j, (σ ^ i) x) * (σ ^ j) u
    w - σ w = x := by
  simpa [hu] using (cyclic_trace_zero_explicit_preimage σ hs x u hx (hu ▸ one_ne_zero)).1
