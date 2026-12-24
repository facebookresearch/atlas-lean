/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumIsClosedNLagrangeSpectrum

open Filter Topology MetaMathlibExt

namespace MathlibExtTest.NumberTheory.NLagrangeSpectrumIsClosedNLagrangeSpectrum

example {a : ℕ → ℝ} {x : ℝ} (ha : ∀ k, a k ∈ nLagrangeSpectrum 6)
    (hx : Tendsto a atTop (𝓝 x)) : x ∈ nLagrangeSpectrum 6 :=
  (isClosed_nLagrangeSpectrum 6 (by decide)).mem_of_tendsto hx (.of_forall ha)

end MathlibExtTest.NumberTheory.NLagrangeSpectrumIsClosedNLagrangeSpectrum
