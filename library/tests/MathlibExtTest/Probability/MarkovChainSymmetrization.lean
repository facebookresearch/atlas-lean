/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainSymmetrization
public import MathlibExtTest.Probability.MarkovChainTimeReversal

/-! # Tests for the time-reversal symmetrization of a Markov chain

The cycle `C3 : 0 → 1 → 2 → 0` with the uniform vector `u3`:

* its backward chain `C3^b` is the reversed cycle `C3ᵀ`, and it is not `C3`;
* the mixture `(2 / (2 + 1)) • C3 + (1 / (2 + 1)) • C3^b` fixes `u3`;
* the symmetrized chain `(1 / 2) • (C3 + C3^b)` is in detailed balance with `u3`.
-/

@[expose] public section

open Matrix ProbabilityTheory MathlibExtTest.Probability.MarkovChainTimeReversal

namespace MathlibExtTest.Probability.MarkovChainSymmetrization

theorem C3_hyp : C3 ∈ rowStochastic ℝ (Fin 3) ∧ ((∀ i, 0 < u3 i) ∧ ∑ i, u3 i = 1) ∧
    u3 ᵥ* C3 = u3 := by
  refine ⟨mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩,
    ⟨fun _ => by norm_num [u3], by norm_num [u3]⟩, funext fun j => ?_⟩ <;>
  (try fin_cases i) <;> (try fin_cases j) <;> simp [u3, C3, vecMul, dotProduct, Fin.sum_univ_three]

example : timeReversal u3 C3 = C3ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timeReversal, u3, C3]

example : timeReversal u3 C3 ≠ C3 := by
  rw [ne_eq, (timeReversal_symmetrization C3_hyp.1 C3_hyp.2.1 C3_hyp.2.2).2.2.2.2.1]
  intro h
  have h01 := h 0 1
  norm_num [u3, C3] at h01

example : u3 ᵥ* ((2 / (2 + 1) : ℝ) • C3 + (1 / (2 + 1) : ℝ) • timeReversal u3 C3) = u3 :=
  ((timeReversal_symmetrization C3_hyp.1 C3_hyp.2.1 C3_hyp.2.2).2.2.2.2.2.1 2 1 (by norm_num)
    (by norm_num) (by norm_num)).2

example : ∀ s s', u3 s * ((1 / 2 : ℝ) • (C3 + timeReversal u3 C3)) s s' =
    u3 s' * ((1 / 2 : ℝ) • (C3 + timeReversal u3 C3)) s' s :=
  (timeReversal_symmetrization C3_hyp.1 C3_hyp.2.1 C3_hyp.2.2).2.2.2.2.2.2.1

end MathlibExtTest.Probability.MarkovChainSymmetrization
