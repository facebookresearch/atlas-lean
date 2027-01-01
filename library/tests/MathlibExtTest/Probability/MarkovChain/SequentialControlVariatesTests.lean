/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.SequentialControlVariates
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for `MathlibExt.Probability.MarkovChain.SequentialControlVariates` -/

namespace MathlibExtTest.Probability.MarkovChain.SequentialControlVariates

open MeasureTheory Finset MathlibExt.Probability.MarkovChain.RewardPathLaw
  MathlibExt.Probability.MarkovChain.SequentialControlVariates

-- Test section: with the exact values as table, every corrected return is the value, whatever
-- the path, so one path is enough.
example {S : Type*} [Fintype S] (P : Matrix S S ℝ) (r : S → ℝ) (γ : ℝ) (W : ℕ → S → ℝ) (h : ℕ)
    (v : Fin (h + 1) → S) :
    correctedReturn P r γ (value P r γ W) h v = value P r γ W h (v 0) := by
  rw [correctedReturn, add_eq_left]
  refine sum_eq_zero fun t _ => ?_
  obtain ⟨k, hk, hk'⟩ : ∃ k, h - (t : ℕ) = k + 1 ∧ h - (t : ℕ) - 1 = k :=
    ⟨h - t - 1, by omega, rfl⟩
  rw [hk', hk, value]
  ring

/-! ### A two-state chain with the zero table and no discount -/

-- Both moves have probability `1 / 2`; the reward is `1` in state `0` and `0` in state `1`.
private noncomputable def P2 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

private def r2 : Fin 2 → ℝ := ![1, 0]

private theorem P2_nonneg : ∀ i j, 0 ≤ P2 i j := fun _ _ => by norm_num [P2]

private theorem P2_col : ∀ j, ∑ i, P2 i j = 1 := fun _ => by norm_num [P2, Fin.sum_univ_two]

-- Test section: over two steps from state `0` with the zero table, the corrected return is the
-- plain return `1 + r(X₁)`, of mean `3 / 2`.
example : ∫ z, correctedReturn P2 r2 1 0 2 z.1 ∂pathLaw P2 (fun _ _ => Measure.dirac 0) 2 0 =
    3 / 2 := by
  rw [(correctedReturn_mean_variance P2_nonneg P2_col r2 1 0 2 0).1]
  norm_num [value, P2, r2, Fin.sum_univ_two]

-- Test section: its variance, computed directly from the law of the paths, is `1 / 4`.
example : ∫ z, (correctedReturn P2 r2 1 0 2 z.1 - 3 / 2) ^ 2
    ∂pathLaw P2 (fun _ _ => Measure.dirac 0) 2 0 = 1 / 4 := by
  have h2 : ∀ g : (Fin 3 → Fin 2) → ℝ, ∫ z, g z.1 ∂pathLaw P2 (fun _ _ => Measure.dirac 0) 2 0 =
      ∑ s', P2 s' 0 * ∑ s'', P2 s'' s' * g (Fin.cons 0 (Fin.cons s' fun _ => s'')) := by
    intro g
    rw [integral_states_succ (n := 1) P2_nonneg g]
    refine sum_congr rfl fun s' _ => ?_
    rw [integral_states_succ (n := 0) P2_nonneg (fun x => g (Fin.cons 0 x))]
    refine congrArg _ (sum_congr rfl fun s'' _ => ?_)
    rw [integral_states_zero (fun x => g (Fin.cons 0 (Fin.cons s' x)))]
  rw [h2 fun x => (correctedReturn P2 r2 1 0 2 x - 3 / 2) ^ 2]
  norm_num [correctedReturn, P2, r2, Fin.sum_univ_two]

-- Test section: the variance formula gives the same value: the next-state variance of
-- `V₁ - W₁ = r` is `1 / 4` from every state and that of `V₀ - W₀ = 0` is `0`.
example : ∫ z, (correctedReturn P2 r2 1 0 2 z.1 - 3 / 2) ^ 2
    ∂pathLaw P2 (fun _ _ => Measure.dirac 0) 2 0 = 1 / 4 := by
  have h32 : (3 / 2 : ℝ) = value P2 r2 1 0 2 0 := by norm_num [value, P2, r2, Fin.sum_univ_two]
  have hσ : ∀ z : (Fin 3 → Fin 2) × (Fin 2 → ℝ), ∑ t : Fin 2, ((1 : ℝ) ^ 2) ^ ((t : ℕ) + 1) *
      nextVariance P2 r2 1 0 (2 - t - 1) (z.1 t.castSucc) = 1 / 4 := fun z => by
    norm_num [Fin.sum_univ_two, nextVariance, value, P2, r2]
  have := isProbabilityMeasure_pathLaw (q := fun _ _ => Measure.dirac (0 : ℝ)) P2_nonneg P2_col
    2 0
  rw [h32, (correctedReturn_mean_variance P2_nonneg P2_col r2 1 0 2 0).2.1]
  simp_rw [hσ]
  rw [integral_const, probReal_univ, one_smul]

-- Test section: a round started from the discounted value leaves it unchanged, in mean square.
example {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {P : Matrix S S ℝ} {q : S → S → Measure ℝ} [∀ i j, IsProbabilityMeasure (q i j)]
    (hP : ∀ i j, 0 ≤ P i j) (hcol : ∀ j, ∑ i, P i j = 1) (r : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {V : S → ℝ} (hV : ∀ s, V s = r s + γ * ∑ s', P s' s * V s') {M : ℕ}
    (hM : 0 < M) (h : ℕ) :
    ∫ ω, sqError V (newTable P r γ M h V ω) ∂roundLaw P q M h = 0 := by
  refine le_antisymm ?_ (integral_nonneg fun ω => sum_nonneg fun _ _ => sq_nonneg _)
  simpa [sqError] using (sqError_newTable_le (q := q) hP hcol r hγ0 hγ1 hV hM h).1 V

end MathlibExtTest.Probability.MarkovChain.SequentialControlVariates
