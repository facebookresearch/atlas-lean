/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.FiniteOccupancy

namespace WantedExt.Biology

open ProbabilityTheory.FiniteOccupancy

/-- The rate-matrix specification of the finite-state Langmuir birth–death process.
Let `N ≥ 1` be the number of sites and `c₁, c₂ > 0` the linear rate coefficients.
At state `k ∈ {0, …, N}`, the birth and death rates are `c₁ * (N - k) + C(k, N)`
and `c₂ * k + C(k, N)`. The shared term is `(N² / 2) * g(k / N)` in the interior
and zero at both endpoints. The function `g` is nonnegative on `(0, 1)`;
its values outside this interval are not used.

The specification gives this generator and the three canonical generators for each
positive scale `c₃`. The rising profile (M₁) uses `c₃ * N * k` except that it
vanishes at `k = N`; the falling profile (M₂) uses `c₃ * N * (N - k)` except
that it vanishes at `k = 0`; the quadratic profile (M₃) uses
`c₃ * k * (N - k)` everywhere. All three vanish at both endpoints. They reuse
`FiniteOccupancy.noise`, and every generator uses `FiniteOccupancy.generator`
for the nearest-neighbor entries and the row-sum-zero diagonal.

Source: G. A. Rempala and I. Pawlikowska, “Limit theorems for hybridization reactions on
oligonucleotide microarrays”, Journal of Multivariate Analysis 99 (2008), 2082–2095,
https://doi.org/10.1016/j.jmva.2008.02.014, §2, Definition 2.1 and the M₁–M₃
specifications (arXiv:0802.1192v1, pp. 5–6). -/
public def_wanted langmuirBirthDeathProcess
    (siteCount : {n : ℕ // 1 ≤ n}) (c₁ c₂ : {c : ℝ // 0 < c})
    (g : {g : ℝ → ℝ // ∀ u : ℝ, 0 < u → u < 1 → 0 ≤ g u}) :
    let N := siteCount.val
    let State := Fin (N + 1)
    let perturbation : State → ℝ := fun k =>
      if 0 < k.val ∧ k.val < N then (N : ℝ) ^ 2 / 2 * g.val ((k.val : ℝ) / N) else 0
    { model : Matrix State State ℝ × (NoiseProfile → {c : ℝ // 0 < c} → Matrix State State ℝ) //
      model.1 = generator N c₁.val c₂.val perturbation ∧
      ∀ profile c₃, model.2 profile c₃ = generator N c₁.val c₂.val (noise profile N c₃.val) }

end WantedExt.Biology
