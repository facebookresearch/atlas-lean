/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallis
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The group projector for rank statistics

Subtracting the constant-vector projector from the within-sample averaging
matrix gives a symmetric matrix with zero row sums. Its trace, squared-entry
sum and diagonal-square sum determine the fourth-moment variance calculation.

Source: W. H. Kruskal, *A nonparametric test for the several sample problem*,
Ann. Math. Statist. 23 (1952), equations (6.2)–(6.5).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

variable {C N : ℕ}

/-- Within-group averaging minus averaging over all ranked positions. -/
noncomputable def groupRankProjector (g : Fin N → Fin C) (i j : Fin N) : ℝ :=
  (if g j = g i then 1 / (sampleSize g (g i) : ℝ) else 0) - 1 / (N : ℝ)

private theorem group_sum (g : Fin N → Fin C) (f : Fin C → ℝ) :
    (∑ i, f (g i)) = ∑ c, (sampleSize g c : ℝ) * f c := by
  classical
  calc
    _ = ∑ c, ∑ i ∈ Finset.univ.filter (fun i => g i = c), f (g i) :=
      (Finset.sum_fiberwise Finset.univ g (fun i => f (g i))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      have hh : (∑ i ∈ Finset.univ.filter (fun i => g i = c), f (g i)) =
          ∑ i ∈ Finset.univ.filter (fun i => g i = c), f c := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [hh]
      simp [sampleSize]

private theorem sum_two_values (g : Fin N → Fin C) (i : Fin N) (a b : ℝ) :
    (∑ j, if g j = g i then a else b) =
      (sampleSize g (g i) : ℝ) * (a - b) + N * b := by
  classical
  have hh (j : Fin N) : (if g j = g i then a else b) =
      (if g j = g i then a - b else 0) + b := by
    split_ifs <;> ring
  simp_rw [hh]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp [sampleSize, mul_sub]

private theorem sum_projector_apply (g : Fin N → Fin C) (i : Fin N) (f : ℝ → ℝ) :
    (∑ j, f (groupRankProjector g i j)) = (sampleSize g (g i) : ℝ) *
      (f (1 / (sampleSize g (g i) : ℝ) - 1 / N) - f (-1 / N)) + N * f (-1 / N) := by
  classical
  calc
    _ = ∑ j, if g j = g i then f (1 / (sampleSize g (g i) : ℝ) - 1 / N)
        else f (-1 / N) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : g j = g i <;> simp [groupRankProjector, hj, neg_div]
    _ = _ := sum_two_values g i _ _

private theorem sum_inv_size (g : Fin N → Fin C) (hn : ∀ c, 0 < sampleSize g c) :
    (∑ i, 1 / (sampleSize g (g i) : ℝ)) = C := by
  rw [group_sum g (fun c => 1 / (sampleSize g c : ℝ))]
  have hh (c : Fin C) : (sampleSize g c : ℝ) * (1 / (sampleSize g c : ℝ)) = 1 := by
    have hc : (sampleSize g c : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn c)).ne'
    field_simp
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem sum_inv_size_sq (g : Fin N → Fin C) (hn : ∀ c, 0 < sampleSize g c) :
    (∑ i, (1 / (sampleSize g (g i) : ℝ)) ^ 2) = ∑ c, 1 / (sampleSize g c : ℝ) := by
  rw [group_sum g (fun c => (1 / (sampleSize g c : ℝ)) ^ 2)]
  apply Finset.sum_congr rfl
  intro c _
  have hc : (sampleSize g c : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn c)).ne'
  field_simp

/-- The group projector is symmetric. -/
theorem groupRankProjector_symmetric (g : Fin N → Fin C) (i j : Fin N) :
    groupRankProjector g i j = groupRankProjector g j i := by
  by_cases hij : g i = g j
  · simp [groupRankProjector, hij]
  · simp [groupRankProjector, hij, Ne.symm hij]

/-- Each row of the group projector sums to zero. -/
theorem groupRankProjector_row_sum (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ c, 0 < sampleSize g c) (i : Fin N) :
    (∑ j, groupRankProjector g i j) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hi : (sampleSize g (g i) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn (g i))).ne'
  rw [sum_projector_apply g i (fun x => x)]
  field_simp
  ring

/-- If $N > 0$ observations are assigned to $C$ groups and every group is nonempty,
the group rank projector has trace $C - 1$. -/
theorem groupRankProjector_trace (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ c, 0 < sampleSize g c) :
    (∑ i, groupRankProjector g i i) = C - 1 := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [groupRankProjector, ite_true, Finset.sum_sub_distrib, sum_inv_size g hn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem row_square_sum (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ c, 0 < sampleSize g c) (i : Fin N) :
    (∑ j, groupRankProjector g i j ^ 2) = groupRankProjector g i i := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hi : (sampleSize g (g i) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn (g i))).ne'
  rw [sum_projector_apply g i (fun x => x ^ 2)]
  simp only [groupRankProjector, ite_true]
  field_simp
  ring

/-- The sum of all squared entries equals the trace. -/
theorem groupRankProjector_square_sum (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ c, 0 < sampleSize g c) :
    (∑ i, ∑ j, groupRankProjector g i j ^ 2) = C - 1 := by
  simp_rw [row_square_sum g hN hn]
  exact groupRankProjector_trace g hN hn

/-- For `N > 0` observations partitioned into `C` nonempty groups of sizes `n_c`,
the sum of the squared diagonal entries of the group rank projector is
`(∑ c, 1 / n_c) - (2 * C - 1) / N`. -/
theorem groupRankProjector_diagonal_square_sum (g : Fin N → Fin C) (hN : 0 < N)
    (hn : ∀ c, 0 < sampleSize g c) :
    (∑ i, groupRankProjector g i i ^ 2) =
      (∑ c, 1 / (sampleSize g c : ℝ)) - (2 * C - 1) / N := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [groupRankProjector, ite_true]
  have hh (i : Fin N) : (1 / (sampleSize g (g i) : ℝ) - 1 / N) ^ 2 =
      (1 / (sampleSize g (g i) : ℝ)) ^ 2 -
        (2 * (1 / (N : ℝ))) * (1 / (sampleSize g (g i) : ℝ)) + (1 / (N : ℝ)) ^ 2 := by ring
  simp_rw [hh]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_inv_size g hn, sum_inv_size_sq g hn]
  field_simp
  ring

/-- The group-projector quadratic form equals the squared group sums minus
its constant-vector component. This identity also covers empty groups. -/
theorem groupRankProjector_quadraticForm (g : Fin N → Fin C) (z : Fin N → ℝ) :
    (∑ i, ∑ j, groupRankProjector g i j * z i * z j) =
      (∑ c, (∑ i ∈ Finset.univ.filter (fun i => g i = c), z i) ^ 2 /
        (sampleSize g c : ℝ)) - (∑ i, z i) ^ 2 / N := by
  classical
  have hb : (∑ i, ∑ j, if g j = g i then z i * z j / (sampleSize g (g i) : ℝ) else 0) =
      ∑ c, (∑ i ∈ Finset.univ.filter (fun i => g i = c), z i) ^ 2 /
        (sampleSize g c : ℝ) := by
    calc
      _ = ∑ c, ∑ i ∈ Finset.univ.filter (fun i => g i = c),
          ∑ j, if g j = g i then z i * z j / (sampleSize g (g i) : ℝ) else 0 :=
        (Finset.sum_fiberwise Finset.univ g
          (fun i => ∑ j, if g j = g i then z i * z j / (sampleSize g (g i) : ℝ) else 0)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        calc
          _ = ∑ i ∈ Finset.univ.filter (fun i => g i = c),
              ∑ j ∈ Finset.univ.filter (fun j => g j = c), z i * z j / (sampleSize g c : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [(Finset.mem_filter.mp hi).2, Finset.sum_filter]
          _ = _ := by
            simp only [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
  have hc : (∑ i, ∑ j, z i * z j / (N : ℝ)) = (∑ i, z i) ^ 2 / N := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
  have he (i j : Fin N) : groupRankProjector g i j * z i * z j =
      (if g j = g i then z i * z j / (sampleSize g (g i) : ℝ) else 0) - z i * z j / N := by
    by_cases hij : g j = g i <;> simp [groupRankProjector, hij] <;> ring
  simp_rw [he, Finset.sum_sub_distrib]
  rw [hb, hc]

end MathlibExt.Probability.Statistics.KruskalWallis
