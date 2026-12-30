/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LineageSample
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.Ring

/-! # Present sampling, critical rates, and the limiting root -/

open LineageSample MathlibExt.Probability.KilledLinearBirthDeath
open Filter Topology ProbabilityTheory

namespace DomainsTest.Biology.Phylogenetics.LineageSample

-- At the present, no observation is the zero count of independent Bernoulli marks.
example (R : Rates) (p : ℝ → ℕ → ℝ) (t : ℝ) :
    noneSeen R p t = ∑' m, p t m * (binomial m ⟨R.ρ, R.now⟩).real {0} := by
  simp only [noneSeen, binomial_real_zero]

-- With complete present sampling, the critical formula is the extinction probability.
example (R : Rates) (hk : R.k = 0) (hd : R.b = R.d) (hρ : R.ρ = 1)
    (p : ℝ → ℕ → ℝ) (hp : IsForwardSolution R.b R.d R.k 1 p) (t : ℝ) (ht : 0 ≤ t) :
    noneSeen R p t = 1 - 1 / (1 + R.b * t) := by
  have h := (noSample R).2 p hp
  simpa [hρ] using h.2.2.2.2.2.2.1 hk hd t ht

-- Serial sampling alone suffices for convergence to the least zero of the Riccati field.
example (R : Rates) (hk : 0 < R.k) (p : ℝ → ℕ → ℝ)
    (hp : IsForwardSolution R.b R.d R.k 1 p) :
    Tendsto (noneSeen R p) atTop (𝓝 (riccatiRoot R.b R.d R.k)) := by
  have h := (noSample R).2 p hp
  have hc := h.2.2.2.1.mpr (.inl hk)
  rw [riccatiRoot_eq_of_pos R.birth R.death R.sampling,
    show (R.b + R.d + R.k) ^ 2 - 4 * R.b * R.d =
      (R.b - R.d - R.k) ^ 2 + 4 * R.b * R.k by ring]
  exact (h.2.2.2.2.1 hc).2 (add_pos_of_pos_of_nonneg hk R.now.1)

-- At age zero the continuation can be observed only by present-day sampling.
example (R : Rates) (p : ℝ → ℕ → ℝ) (hp : IsForwardSolution R.b R.d R.k 1 p) :
    let P := (bernoulliMeasure false true ⟨R.r, R.removal⟩).prod (continuation R p 0)
    P.real ({true} ×ˢ Set.univ ∩ Set.univ ×ˢ ({0} : Set ℕ)ᶜ) = (1 - R.r) * R.ρ := by
  have h := (sampledAncestor R p hp (t := 0) le_rfl).2.2.2
  rw [((noSample R).2 p hp).1, sub_sub_cancel] at h
  exact h

end DomainsTest.Biology.Phylogenetics.LineageSample
