/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.LyapunovReturn
import Mathlib.Tactic

/-!
# Tests for returns under a drift condition

The chain on `ℕ` that moves from `s` to `s - 1` (and stays at `0`) satisfies the drift condition
outside `A = {0}` with `V s = s` and `δ = 1`. Its mean entrance time into `{0}` from `s` is at most
`s`; from `0` it stays at `0`, so the uniform bound is `1`; and from `s ≥ 1` the probability of
being at `0` at time `n` is at least `1 - s / (1/2 + n)`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChain.LyapunovReturn

namespace MathlibExtTest.Probability.MarkovChain.LyapunovReturn

/-- The chain that moves from `s` to `s - 1`, and stays at `0`. -/
def down : Kernel ℕ ℕ := Kernel.deterministic (fun s => s - 1) measurable_from_nat

instance : IsMarkovKernel down := by
  unfold down
  infer_instance

theorem drift_down : ∀ x ∉ ({0} : Set ℕ), Integrable (fun s : ℕ => (s : ℝ)) (down x) ∧
    ∫ y, (y : ℝ) ∂(down x) ≤ (x : ℝ) - 1 := by
  intro x hx
  have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.2 hx
  refine ⟨?_, ?_⟩
  · simp only [down, Kernel.deterministic_apply]
    exact integrable_dirac eNorm_lt_top
  · simp only [down, Kernel.deterministic_apply, integral_dirac]
    rw [Nat.cast_sub hx1]
    simp

/-- From `s`, the mean entrance time into `{0}` is at most `s`. -/
example (s n : ℕ) (hs : s ∉ ({0} : Set ℕ)) :
    ∑ k ∈ Finset.range n,
      ((down.restrict (measurableSet_singleton 0).compl) ^ k) s Set.univ ≤ ENNReal.ofReal s := by
  have := sum_pow_restrict_compl_apply_univ_le (measurableSet_singleton 0)
    (V := fun s : ℕ => (s : ℝ)) (fun s => Nat.cast_nonneg s) measurable_from_nat one_pos
    drift_down n hs
  simpa using this

/-- From `0`, the chain is at `0` at every time with probability `1`: the uniform bound with
`q = 1` and no exits. -/
theorem one_le_down_pow (n : ℕ) : ENNReal.ofReal 1 ≤ (down ^ n) 0 {0} := by
  have h := ofReal_exp_le_pow_apply (κ := down) (measurableSet_singleton 0)
    (V := fun s : ℕ => (s : ℝ)) (fun s => Nat.cast_nonneg s) measurable_from_nat one_pos
    drift_down one_pos le_rfl (fun u hu => ?_) (B := ∅) (by simp) (fun u hu => ?_) n
    (Set.mem_singleton 0)
  · simpa using h
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    simp [down, Kernel.deterministic_apply]
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    simp only [down, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    simp

/-- From `s ≥ 1`, the chain is at `0` at time `n` with probability at least
`1 - s / (1/2 + n)`. -/
example (s n : ℕ) (hs : s ∉ ({0} : Set ℕ)) :
    1 * (1 - (s : ℝ) / (1 / 2 + n * 1)) ≤ ((down ^ n) s {0}).toReal := by
  refine mul_one_sub_div_le_pow_apply (measurableSet_singleton 0) (V := fun s : ℕ => (s : ℝ))
    (fun s => Nat.cast_nonneg s) one_pos drift_down zero_le_one
    (fun n u hu => ?_) (by norm_num) (fun x hx => ?_) n hs
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    exact one_le_down_pow n
  · have : 1 ≤ x := Nat.one_le_iff_ne_zero.2 hx
    have : (1 : ℝ) ≤ x := by exact_mod_cast this
    linarith

end MathlibExtTest.Probability.MarkovChain.LyapunovReturn
