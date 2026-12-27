/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticTendstoQuadPrimeNormSuccDiv

/-! # Simultaneous bounds for both orderings of prime norms -/

open Filter NumberField MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    [IsTotallyComplex K] {c : ℝ} (hc : 1 < c) :
    let r := fun m : ℕ => sInf {x : ℕ | m ≤
      Nat.card {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ x}}
    ∀ᶠ n : ℕ in atTop, (r (n + 2) : ℝ) / r (n + 1) < c ∧
      (quadPrimeNorm K (n + 2) : ℝ) / quadPrimeNorm K (n + 1) < c := by
  obtain ⟨hr, hq⟩ := tendsto_quadPrimeNorm_succ_div hK
  exact (hr.eventually (Iio_mem_nhds hc)).and (hq.eventually (Iio_mem_nhds hc))
