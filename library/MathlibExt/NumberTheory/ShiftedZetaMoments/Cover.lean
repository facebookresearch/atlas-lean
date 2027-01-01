/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.PointwiseProduct

/-!
# A finite pointwise cover by layer terms

Either all layers at the first cutoff satisfy the thresholds, or some layer fails at
an admissible cutoff. Choose the last layer with any such failure. The layers after it
then satisfy the thresholds at the next cutoff. Under the block and terminal
bounds of `le_layerCover` for positive `b, L`, summing over the witnesses gives a
bound independent of this choice.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- For a triangular family of conditions indexed by `i ≤ j < J`, either all conditions
with `i = 0` hold or there is a failed condition at `(i,j)` after which all conditions
with first index `j+1` hold. The latter follows by taking the largest failing second
index with `Finset.exists_max_image`. -/
theorem last_failure (J : ℕ) (Q : ℕ → ℕ → Prop) :
    (∀ j ∈ Ico 0 J, Q 0 j) ∨
    ∃ j ∈ range J, ∃ i ∈ range (j + 1), ¬ Q i j ∧ ∀ k ∈ Ico (j + 1) J, Q (j + 1) k := by
  classical
  let fails (j : ℕ) : Prop := ∃ i ∈ range (j + 1), ¬ Q i j
  let S := (range J).filter fails
  have hm (j : ℕ) : j ∈ S ↔ j ∈ range J ∧ (∃ i ∈ range (j + 1), ¬ Q i j) :=
    mem_filter (p := fails)
  by_cases h : S.Nonempty
  · obtain ⟨j, hj, hmax⟩ := exists_max_image S id h
    obtain ⟨hj, i, hi, hf⟩ := (hm j).mp hj
    refine .inr ⟨j, hj, i, hi, hf, ?_⟩
    intro k hk
    obtain ⟨ha, hb⟩ := mem_Ico.mp hk
    by_contra he
    exact (not_lt.mpr (hmax k ((hm k).mpr ⟨mem_range.mpr hb,
      j + 1, mem_range.mpr (by omega), he⟩))) ha
  · left
    intro j hj
    by_contra he
    exact h ⟨j, (hm j).mpr ⟨mem_range.mpr (mem_Ico.mp hj).2, 0,
      mem_range.mpr (Nat.succ_pos _), he⟩⟩

variable {m : ℕ} {β α : Fin m → ℝ} {b J : ℕ} {L B D t W : ℝ}

/-- The sum of the first term and one term for each possible failing layer and
coefficient level. All terms are nonnegative. -/
noncomputable def layerCover (β α : Fin m → ℝ) (b : ℕ) (L : ℝ) (J : ℕ) (D B t : ℝ) : ℝ :=
  layerTerm β α b L J D B 0 (fun _ => 1) t +
    ∑ j ∈ range J, ∑ i ∈ range (j + 1),
      layerTerm β α b L J D B (j + 1) (layerPower β α b L i j) t

/-- For positive `b, L`, suppose that at every level through `J` the real number `W`
satisfies the exponential block bound with constant `D`, and twice the norm of the
remaining block of primes at `J` with the same coefficients is at most `B`.
Then the finite sum of layer terms bounds `W` at that height. -/
theorem le_layerCover (hb : 0 < b) (hL : 0 < L)
    (hw : ∀ i ≤ J, W ≤ Real.exp (D * L / level b L i +
      2 * (block (cutCoeff β α (level b L i)) (levelPrimes b L i) t).re))
    (hB : ∀ i ≤ J, 2 * ‖block (cutCoeff β α (level b L i)) (levelPrimes b L J) t‖ ≤ B) :
    W ≤ layerCover β α b L J D B t := by
  let Q := fun i j => ‖layerValue β α b L i j t‖ ≤ (blockSize b j : ℝ) ^ 3
  let F := fun j i => layerTerm β α b L J D B (j + 1) (layerPower β α b L i j) t
  have hn (j i) : 0 ≤ F j i := by unfold F layerTerm; positivity
  have hs (j) : 0 ≤ ∑ i ∈ range (j + 1), F j i := sum_nonneg fun i _ => hn j i
  unfold layerCover
  rcases last_failure J Q with h | ⟨j, hj, i, hi, hf, h⟩
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => hs j)
    exact (hw 0 (Nat.zero_le J)).trans
      (exp_le_layerTerm hb hL (Nat.zero_le J) D (hB 0 (Nat.zero_le J)) h (by simp))
  · refine le_add_of_nonneg_of_le (by unfold layerTerm; positivity) ?_
    have hj' : j + 1 ≤ J := mem_range.mp hj
    have hp := one_le_layerPower hb (not_le.mp hf).le
    have he : W ≤ F j i := (hw _ hj').trans (exp_le_layerTerm hb hL hj' D (hB _ hj') h hp)
    exact he.trans ((single_le_sum (fun k _ => hn j k) hi).trans
      (single_le_sum (fun k _ => hs k) hj))

end MathlibExt.NumberTheory.ShiftedZetaMoments
