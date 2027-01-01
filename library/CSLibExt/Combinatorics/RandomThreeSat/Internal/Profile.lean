/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The analytic conditions used to control the random process
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

/-- Reference envelope for a signed degree cell after rescaling. -/
def Slab.bound (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := s.U u i j * s.B u ^ (i+j)

/-- Rate of free decisions for a degree cell per unit of local time. -/
def Slab.free (s : Slab) (u : ℝ) (i j : ℕ) : ℝ := s.R u i j * s.B u ^ (i+j)

/-- Reference density of unmatched positions. -/
def Slab.stubs (s : Slab) (u : ℝ) : ℝ := q * (s.A u - s.Y u) * s.B u

/-- Reference number of ternary clauses per variable. -/
def Slab.threes (s : Slab) (u : ℝ) : ℝ := q / 3 * (s.A u - s.Y u) ^ 3

/-- Reference number of binary clauses per variable. -/
def Slab.twos (s : Slab) (u : ℝ) : ℝ := q * (s.A u - s.Y u) ^ 2 * s.Y u

-- The two clause densities account for all remaining positions.
theorem Slab.stubs_eq (s : Slab) (u : ℝ) : s.stubs u = 3 * s.threes u + 2 * s.twos u := by
  unfold Slab.stubs Slab.threes Slab.twos Slab.B
  ring

-- On a good slab the reference position density is positive for `u ∈ [0,1]`.
theorem Good.stubs_pos {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < s.stubs u := mul_pos (mul_pos q_pos (sub_pos.mpr (hs.Y_lt_A hu))) (hs.B_pos hu)

private theorem Good.U_nonneg {s : Slab} (_hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) : 0 ≤ s.U u i j := by
  have hz := hu.1
  have hx := sub_nonneg.mpr hu.2
  unfold Slab.U
  split
  · exact (mul_pos (Real.exp_pos _) (factor_pos _ _)).le
  · unfold Curve.eval
    positivity

private theorem Good.R_nonneg {s : Slab} (_hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) : 0 ≤ s.R u i j := by
  have hz := hu.1
  have hx := sub_nonneg.mpr hu.2
  unfold Slab.R
  split
  · exact le_rfl
  · simp only [Slab.rate]
    positivity

-- On a good slab each cell bound is nonnegative for `u ∈ [0,1]`.
theorem Good.bound_nonneg {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) : 0 ≤ s.bound u i j := mul_nonneg (hs.U_nonneg hu i j) (pow_nonneg (hs.B_pos hu).le _)

-- On a good slab each free rate is nonnegative for `u ∈ [0,1]`.
theorem Good.free_nonneg {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) : 0 ≤ s.free u i j := mul_nonneg (hs.R_nonneg hu i j) (pow_nonneg (hs.B_pos hu).le _)

private theorem grid_le {f : ℕ → ℕ → Bool} (h : checkGrid f = true)
    {i j : ℕ} (hi : i ≤ 16) (hj : 1 ≤ j) (hji : j ≤ i) : f i j = true := by
  simp only [checkGrid, List.all_eq_true, List.mem_range] at h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact h i (by omega) j (by omega)

private theorem initial_entry {s : Slab} (h : checkStart s = true) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : max i j ≤ 16) :
    freq i * freq j ≤ ((s.entry i j).u₀ : ℝ) / scale := by
  have he : time clock = 1 := div_self clock_pos.ne'
  have h₀ (i j : ℕ) (hx : i ≤ 16) (hy : 1 ≤ j) (hji : j ≤ i) :
      freq i * freq j ≤ ((s.entry i j).u₀ : ℝ) / scale := by
    simp only [checkStart, Bool.and_eq_true] at h
    have hl : initial (poissonBase clock) i j ≤ (s.entry i j).u₀ :=
      of_decide_eq_true (grid_le h.2 hx hy hji)
    rw [← uncut_one, ← he]
    exact (initial_upper _ _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) scale_pos.le)
  rcases le_total j i with hji|hij
  · exact h₀ i j ((le_max_left _ _).trans hm) hj hji
  · rw [s.entry_symm i j, mul_comm]
    exact h₀ j i ((le_max_right _ _).trans hm) hi hij

-- Passing the start check gives the prescribed initial densities and bounds all mixed Poisson
-- frequencies (`i,j ≥ 1`).
theorem start_values {s : Slab} (h : checkStart s = true) :
    s.A 0 = 1 ∧ s.Y 0 = 0 ∧ s.B 0 = 1 ∧ s.threes 0 = 352 / 100 ∧ s.twos 0 = 0 ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → freq i * freq j ≤ s.bound 0 i j := by
  have ht := h
  simp only [checkStart, Bool.and_eq_true, beq_iff_eq] at ht
  have ha : s.A 0 = 1 := by simp [Slab.A, ht.1.1, time, clock_pos.ne']
  have hy : s.Y 0 = 0 := by simp [Slab.Y, ht.1.2, time]
  have hb : s.B 0 = 1 := by simp [Slab.B, ha, hy]
  refine ⟨ha, hy, hb, by norm_num [Slab.threes, ha, hy, q], by simp [Slab.twos, hy], ?_⟩
  intro i j hi hj
  simp only [Slab.bound, Slab.U, ha, hb, one_pow, mul_one]
  split
  · rw [uncut_one]
  · simpa [Curve.eval] using initial_entry h hi hj (by omega)

private theorem entry_join {s t : Slab} (h : checkJoin s t = true) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : max i j ≤ 16) : (s.entry i j).u₄ ≤ (t.entry i j).u₀ := by
  simp only [checkJoin, Bool.and_eq_true] at h
  rcases le_total j i with hji|hij
  · exact of_decide_eq_true (grid_le h.2 ((le_max_left _ _).trans hm) hj hji)
  · rw [s.entry_symm i j, t.entry_symm i j]
    exact of_decide_eq_true (grid_le h.2 ((le_max_right _ _).trans hm) hi hij)

-- At a checked join from a good slab, clocks agree and the envelope does not decrease for `i,j ≥
-- 1`.
theorem join_values {s t : Slab} (hs : Good s) (h : checkJoin s t = true) :
    s.A 1 = t.A 0 ∧ s.Y 1 = t.Y 0 ∧ s.B 1 = t.B 0 ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → s.bound 1 i j ≤ t.bound 0 i j := by
  have ht := h
  simp only [checkJoin, Bool.and_eq_true, beq_iff_eq] at ht
  have ha : s.A 1 = t.A 0 := by simp [Slab.A, ht.1.1]
  have hy : s.Y 1 = t.Y 0 := by simp [Slab.Y, ht.1.2]
  have hb : s.B 1 = t.B 0 := by simp [Slab.B, ha, hy]
  refine ⟨ha, hy, hb, ?_⟩
  intro i j hi hj
  rw [Slab.bound, Slab.bound, ← hb]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hs.B_pos ⟨zero_le_one, le_rfl⟩).le _)
  simp only [Slab.U, ha]
  split
  · exact le_rfl
  · simp only [Curve.eval, sub_self, sub_zero, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0), one_pow,
      mul_zero, mul_one, add_zero, zero_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (entry_join h hi hj (by omega))) scale_pos.le

-- Derivative of the density rescaling factor on a good slab.
theorem Good.hasDerivAt_B {s : Slab} (hs : Good s) (u : ℝ) :
    HasDerivAt s.B (-(2 * s.A u * s.dt + 2 * s.Y u * s.dy)) u := by
  have ha := hs.hasDerivAt_A u
  have hy := hs.hasDerivAt_Y u
  convert (ha.sub hy).mul (ha.add hy) using 1
  · rfl
  · simp only [Pi.sub_apply, Pi.add_apply]
    ring

-- Transport inequality for rescaled cell bounds on a good slab at `u ∈ [0,1]`.
theorem Good.bound_deriv {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) :
    ∃ d : ℝ, HasDerivAt (fun v => s.bound v i j) d u ∧
      2 * s.dt * s.A u * (((i+1 : ℕ) : ℝ) * s.bound u (i+1) j +
        ((j+1 : ℕ) : ℝ) * s.bound u i (j+1)) -
        (2 * s.A u * s.dt + 2 * s.Y u * s.dy) * (i+j : ℕ) * s.bound u i j ≤
        s.B u * (d + s.free u i j) := by
  obtain ⟨d, hd, h⟩ := hs.transport hu i j
  have hb := hs.B_pos hu
  refine ⟨_, hd.mul ((hs.hasDerivAt_B u).pow (i+j)), ?_⟩
  simp only [Slab.bound, Slab.free]
  rw [Nat.add_right_comm i 1 j, ← Nat.add_assoc i j 1, pow_succ]
  have hm := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ s.B u ^ (i+j) * s.B u)
  have he : s.B u * (((i+j : ℕ) : ℝ) * s.B u ^ (i+j-1)) =
      ((i+j : ℕ) : ℝ) * s.B u ^ (i+j) := by
    cases i+j with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
  linear_combination hm + s.U u i j * (2 * s.A u * s.dt + 2 * s.Y u * s.dy) * he

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
