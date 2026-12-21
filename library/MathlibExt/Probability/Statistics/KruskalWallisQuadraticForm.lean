/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GroupRankProjector
public import MathlibExt.Probability.Statistics.KruskalWallisFourthMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Kruskal–Wallis statistic as a centered quadratic form

This exact finite-sample identity connects the group projector with the
uniform-permutation fourth moments.

Source: W. H. Kruskal, *A nonparametric test for the several sample problem*,
Ann. Math. Statist. 23 (1952), p. 526 (the centered rank-sum formula).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

/-- For `N > 0` observations assigned by `g` to nonempty groups, the Kruskal–Wallis
statistic is `(12 / (N * (N + 1))) * ∑ i, ∑ j, P_g i j * z_i * z_j`,
where `P_g` is the group rank projector and `z_i = σ i + 1 - (N + 1) / 2`
is the centered rank at position `i` for the ranking permutation `σ`. -/
theorem kruskalWallis_eq_projector_quadraticForm {C N : ℕ} (g : Fin N → Fin C)
    (hN : 0 < N) (hn : ∀ c, 0 < sampleSize g c) (σ : Equiv.Perm (Fin N)) :
    kruskalWallis g σ = 12 / ((N : ℝ) * (N + 1)) *
      ∑ i, ∑ j, groupRankProjector g i j *
        (((σ i : ℕ) : ℝ) + 1 - (N + 1) / 2) *
        (((σ j : ℕ) : ℝ) + 1 - (N + 1) / 2) := by
  let z : Fin N → ℝ := fun i => ((σ i : ℕ) : ℝ) + 1 - (N + 1) / 2
  have hz : (∑ i, z i) = 0 := sum_centered_rank_zero σ
  have hg (c : Fin C) :
      (∑ i ∈ Finset.univ.filter (fun i => g i = c), z i) =
        (rankSum g σ c : ℝ) - (sampleSize g c : ℝ) * (N + 1) / 2 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      rankSum, sampleSize, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
    ring
  rw [kruskalWallis_eq_sum_sq g hN hn σ, groupRankProjector_quadraticForm]
  change _ = 12 / ((N : ℝ) * (N + 1)) *
    ((∑ c, (∑ i ∈ Finset.univ.filter (fun i => g i = c), z i) ^ 2 /
      (sampleSize g c : ℝ)) - (∑ i, z i) ^ 2 / N)
  rw [hz]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, hg]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  have hc : (sampleSize g c : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn c)).ne'
  field_simp

end MathlibExt.Probability.Statistics.KruskalWallis
