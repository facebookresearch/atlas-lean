/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Substitutional load at one locus with dominance -/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion

open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness)

/-- For real `s`, `h` and `x`, the substitutional load is `s * (1 - x) * (1 + (1 - 2 * h) * x)`.
In the random-mating diploid model, `x` is the frequency of allele `A₁` and the Malthusian
fitnesses of `A₁A₁`, `A₁A₂` and `A₂A₂`, measured relative to `A₂A₂`, are `s`, `s * h` and `0`.

Source: [M. Kimura and T. Maruyama, *The substitutional load in a finite population*
(§3, paragraph containing (3.2), p. 106)][kimura1969substitutional] (not read; unverified). -/
def substitutionalLoad (s h x : ℝ) : ℝ :=
  s * (1 - x) * (1 + (1 - 2 * h) * x)

-- The load is the deficit of the diploid mean fitness relative to the fitness `s` of `A₁A₁`.
lemma substitutionalLoad_eq_sub_diploidMeanFitness (s h x : ℝ) :
    substitutionalLoad s h x = s - diploidMeanFitness ![x, 1 - x] ![![s, s * h], ![s * h, 0]] := by
  calc
    substitutionalLoad s h x = s - (s * x ^ 2 + 2 * s * h * x * (1 - x)) := by
      unfold substitutionalLoad
      ring
    _ = s - diploidMeanFitness ![x, 1 - x] ![![s, s * h], ![s * h, 0]] := by
      simp [diploidMeanFitness, Fin.sum_univ_two]
      ring

end Domains.Biology.PopulationGenetics.Diffusion
