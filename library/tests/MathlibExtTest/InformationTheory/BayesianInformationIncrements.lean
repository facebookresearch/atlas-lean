/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.BayesianInformationIncrements

/-! # Checks for uninformative and fully revealing Bayesian experiments -/

namespace InformationTheory.BayesianSamplingTests

open BayesianSampling

variable {Θ X : Type*} [Fintype Θ] [Fintype X]

-- Parameter-independent samples give no information at any stage, even with a nontrivial prior.
example (p : PMF Θ) (r : PMF X) (n : ℕ) : increment p (fun _ ↦ r) n = 0 := by
  have h (k : ℕ) : finiteMutualInformation (joint p (fun _ ↦ r) k) = 0 := by
    rw [info_eq, marginal, PMF.bind_const, entropy_repeats, ← Finset.sum_mul, prob_sum, one_mul, sub_self]
  have := info_succ p (fun _ ↦ r) n
  rwa [h, h, zero_add, eq_comm] at this

private def copies (a : Θ) : (n : ℕ) → History Θ n
  | 0 => PUnit.unit
  | n + 1 => (a, copies a n)

-- When each sample returns the parameter itself, every nonempty sample block contains exactly
-- the full prior entropy: in particular the second and all later increments vanish.
private theorem revealing_info (p : PMF Θ) (n : ℕ) :
    finiteMutualInformation (joint p PMF.pure (n+1)) = shannonEntropy p := by
  have hrow (a : Θ) (j : ℕ) : repeats (PMF.pure a) j = PMF.pure (copies a j) := by
    induction j with
    | zero => rfl
    | succ j ih => simp [repeats, copies, prodJoint, ih, PMF.pure_bind, PMF.pure_map]
  rw [info_eq]
  simp only [shannonEntropy_pure, mul_zero, Finset.sum_const_zero, sub_zero, marginal, hrow]
  change shannonEntropy (p.bind (PMF.pure ∘ (fun a ↦ copies a (n+1)))) = _
  rw [PMF.bind_pure_comp]
  exact shannonEntropy_map_of_injective p _ fun _ _ e ↦ congrArg Prod.fst e

example (p : PMF Θ) (n : ℕ) : increment p PMF.pure (n+1) = 0 := by
  have h := info_succ p PMF.pure (n+1)
  rw [revealing_info, revealing_info] at h
  linarith

end InformationTheory.BayesianSamplingTests
