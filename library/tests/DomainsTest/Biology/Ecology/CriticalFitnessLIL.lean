/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.CriticalFitnessLIL
import Mathlib.Tactic.Ring

/-! # Critical fitness at birth probability three quarters -/

namespace DomainsTest.Biology.Ecology.CriticalFitnessLIL

open WantedExt.Biology.CriticalFitnessLILWanted
open MeasureTheory ProbabilityTheory Filter

private lemma criticalAtThreeQuarters :
    criticalFitness (3 / 4) = 1 / 3 := by
  norm_num [criticalFitness]

example : (∀ᵐ u ∂noiseLaw, limsup (fun n : ℕ => fitLoss (3 / 4) n u /
    Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1) := by
  have h := (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).1
  have hscale : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
  simpa only [hscale, one_mul] using h

example : TendstoInDistribution
    (fun n u => fitLoss (3 / 4) n u / Real.sqrt ((n : ℝ) / 2))
    atTop (fun x : ℝ => |x|) (fun _ => noiseLaw) (gaussianReal 0 1) := by
  have h := (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).2.1
  have hscale (n : ℕ) : 2 * (1 - (3 / 4 : ℝ)) * (n : ℝ) = (n : ℝ) / 2 := by ring
  simpa only [hscale] using h

example : IsMarkovKernel (lowKernel (3 / 4)) :=
  (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).2.2.1

example (n : ℕ) :
    HasCondDistrib (lowCount (3 / 4) (1 / 3) (n + 1))
      (fun u => fun i : Fin (n + 1) => lowCount (3 / 4) (1 / 3) i.val u)
      ((lowKernel (3 / 4)).comap
        (fun h : Fin (n + 1) → ℕ => h ⟨n, Nat.lt_succ_self n⟩)
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => ℕ) ⟨n, Nat.lt_succ_self n⟩))
      noiseLaw := by
  simpa only [criticalAtThreeQuarters] using
    (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).2.2.2.1 n

example : ∀ᵐ u ∂noiseLaw, ∀ k N : ℕ, ∃ n ≥ N, lowCount (3 / 4) (1 / 3) n u = k := by
  simpa only [criticalAtThreeQuarters] using
    (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).2.2.2.2.1

example : ∀ᵐ u ∂noiseLaw, ∀ i : ℕ, (u (i, 0) : ℝ) < 3 / 4 →
    (u (i, 1) : ℝ) < 1 / 3 → ∃ N ≥ i + 1, ∀ n ≥ N, i ∉ population (3 / 4) u n := by
  simpa only [criticalAtThreeQuarters] using
    (criticalFitness_lil (3 / 4) (by norm_num) (by norm_num)).2.2.2.2.2

end DomainsTest.Biology.Ecology.CriticalFitnessLIL
