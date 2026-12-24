/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PoissonGeneratingFunction
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Tests for the Poisson generating function

For the constant sequence `1`, the exponential series converges everywhere, to `exp z`, so the
Poisson generating function is `1` at every point. For `a k = k!`, the partial sums at `z = 1` are
`n`, so `1` is not in the domain.
-/

namespace MathlibExtTest.Combinatorics.PoissonGeneratingFunction

open Filter MathlibExt.Combinatorics.PoissonGeneratingFunctionWanted
open scoped Topology

/-- For the constant sequence `1`, the partial sums of the exponential series at `z` tend to
`exp z`. -/
theorem tendsto_partialSums_one (z : ℂ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 : ℂ) * z ^ k / (k.factorial : ℂ))
      atTop (𝓝 (Complex.exp z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at h
  simpa using h

/-- For the constant sequence `1`, every point is in the domain. -/
theorem mem_exponentialSeriesDomain_one (z : ℂ) : z ∈ exponentialSeriesDomain (fun _ => 1) :=
  ⟨_, tendsto_partialSums_one z⟩

/-- For the constant sequence `1`, the Poisson generating function is `1` everywhere. -/
example (z : ℂ) :
    (poissonGeneratingFunction (fun _ => 1)).1 ⟨z, mem_exponentialSeriesDomain_one z⟩ = 1 := by
  rw [(poissonGeneratingFunction (fun _ => 1)).2 ⟨z, mem_exponentialSeriesDomain_one z⟩ _
    (tendsto_partialSums_one z), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- For `a k = k!`, the exponential series diverges at `1`: its terms are all `1`. -/
example : (1 : ℂ) ∉ exponentialSeriesDomain (fun k => (k.factorial : ℂ)) := by
  rintro ⟨s, hs⟩
  have hd := ((hs.comp (tendsto_add_atTop_nat 1)).sub hs)
  have hone : (fun n : ℕ => (fun n : ℕ => ∑ k ∈ Finset.range n,
      (k.factorial : ℂ) * (1 : ℂ) ^ k / (k.factorial : ℂ)) (n + 1) -
      ∑ k ∈ Finset.range n, (k.factorial : ℂ) * (1 : ℂ) ^ k / (k.factorial : ℂ)) = fun _ => 1 := by
    funext n
    simp [Nat.factorial_ne_zero]
  rw [Function.comp_def, hone, sub_self] at hd
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hd)

end MathlibExtTest.Combinatorics.PoissonGeneratingFunction
