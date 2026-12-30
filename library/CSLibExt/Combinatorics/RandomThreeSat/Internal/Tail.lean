/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Table
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on the contribution of all degrees outside the finite table
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

/-- Integer bound for the common tail multiplier. -/
def Slab.extra (s : Slab) : ℕ :=
  38562 * poissonBase s.b * s.a ^ 32 / clock ^ 32 + 1

/-- Scaled rounding of an omitted moment times its tail multiplier. -/
def Slab.err (s : Slab) (p d : ℕ) : ℝ := ↑(p * s.extra / d + 1 : ℕ) / (scale : ℝ)

private theorem Good.A_bounds {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    time s.b ≤ s.A u ∧ s.A u ≤ time s.a ∧ time s.a ≤ 1 := by
  have h := clock_pos
  have hba : time s.b ≤ time s.a := div_le_div_of_nonneg_right (Nat.cast_le.mpr hs.1.le) h.le
  have ha : time s.a ≤ 1 := (div_le_one h).2 (Nat.cast_le.mpr hs.2.1)
  unfold Slab.A
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hba)],
    by nlinarith [mul_le_mul_of_nonneg_left hba hu.1], ha⟩

-- On a good slab and for `u ∈ [0,1]`, the rescaling is bounded by the initial squared clock and
-- by one.
theorem Good.B_le {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    s.B u ≤ (time s.a)^2 ∧ s.B u ≤ 1 := by
  obtain ⟨_, ha, h₁⟩ := hs.A_bounds hu
  have he : s.B u ≤ (s.A u)^2 := by unfold Slab.B; nlinarith [sq_nonneg (s.Y u)]
  have h₀ := hs.A_pos hu
  have hh := he.trans (pow_le_pow_left₀ h₀.le ha 2)
  exact ⟨hh, hh.trans (pow_le_one₀ (h₀.le.trans ha) h₁)⟩

private theorem Good.extra_bound {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (q - q * s.A u ^ 2) * time s.a ^ 32 ≤ (s.extra : ℝ) / scale := by
  have hc := clock_pos
  have hsc := scale_pos
  have hgauss : gaussian (s.A u) ≤ gaussian (time s.b) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold time; positivity) (hs.A_bounds hu).1 2) q_pos.le
  have hupp : Real.exp (q - q * s.A u ^ 2) ≤ 38562 * ((poissonBase s.b : ℝ) / scale) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul exp_q_le (hgauss.trans (upper_poissonBase _)) (Real.exp_pos _).le
      (by norm_num)
  have hnum : 38562 * (poissonBase s.b : ℝ) * (s.a : ℝ)^32 ≤
      (clock : ℝ)^32 * (s.extra : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (38562 * poissonBase s.b * s.a^32)
      (by decide +kernel : 0 < clock^32)).le
  refine (mul_le_mul_of_nonneg_right hupp (by unfold time; positivity)).trans ?_
  rw [time, div_pow]
  field_simp
  linarith

private theorem tail_term {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : 16 < max i j) :
    s.U u i j * s.B u ^ (i+j-2) ≤ (freq i * freq j) * ((s.extra : ℝ) / scale) := by
  have h₁ : s.U u i j = freq i * freq j * Real.exp (q - q * s.A u ^ 2) := by
    rw [← uncut_one, sub_eq_add_neg, Real.exp_add]
    simp only [Slab.U, hij, ↓reduceIte, uncut, gaussian, one_pow, mul_one, Real.exp_neg]
    field_simp
  have hb : s.B u ^ (i+j-2) ≤ time s.a ^ 32 := by
    have hpow : 16 ≤ i+j-2 := by omega
    refine (pow_le_pow_of_le_one (hs.B_pos hu).le (hs.B_le hu).2 hpow).trans ?_
    rw [show 32 = 2*16 by decide, pow_mul]
    exact pow_le_pow_left₀ (hs.B_pos hu).le (hs.B_le hu).1 _
  rw [h₁, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb
    (Real.exp_pos _).le).trans (hs.extra_bound hu)) (mul_nonneg (freq_nonneg i) (freq_nonneg j))

private theorem err_ge (s : Slab) {p d : ℕ} (hd : 0 < d) :
    p / (d : ℝ) * (s.extra / (scale : ℝ)) ≤ s.err p d := by
  have hs := scale_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnum : (p : ℝ) * s.extra ≤ d * (↑(p * s.extra / d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (p * s.extra) hd).le
  unfold Slab.err
  field_simp
  linarith

private theorem split_weight {n : ℕ} (hn : 17 ≤ n) (s : Slab) (u : ℝ) (f : ℕ → ℕ → ℝ) :
    weight s u n f = weight s u 17 f + ∑ p ∈ square n,
      if 16 < p.1 ∨ 16 < p.2 then f p.1 p.2 * s.B u^(p.1+p.2-2) else 0 := by
  have he : square 17 = (square n).filter (fun p => ¬(16 < p.1 ∨ 16 < p.2)) := by
    ext p
    simp only [square, mem_product, mem_Ico, mem_filter]
    omega
  rw [weight, weight, he, add_comm, ← sum_filter]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

private theorem weight_tail {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) (g : ℕ → ℕ → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    {p d : ℕ} (hd : 0 < d)
    (ht : tailMass n (fun i j => g i j * (freq i * freq j)) ≤ p / (d : ℝ)) :
    weight s u n (fun i j => g i j * s.U u i j) ≤
      weight s u 17 (fun i j => g i j * s.U u i j) + s.err p d := by
  rw [split_weight hn]
  apply add_le_add_right
  have he : 0 ≤ (s.extra : ℝ) / scale := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right ht he).trans (err_ge s hd))
  rw [tailMass, ← sum_product', sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := square n) ?_ ?_)
  · refine sum_le_sum fun a ha => ?_
    simp only [square, mem_product, mem_Ico] at ha
    split
    · rw [mul_assoc, mul_assoc (g _ _) (freq _ * freq _)]
      exact mul_le_mul_of_nonneg_left (tail_term hs hu ha.1.1 ha.2.1 (by omega)) (hg _ _)
    · simp
  · intro a ha
    simp only [square, mem_product, mem_Ico, mem_range] at ha ⊢
    omega
  · intro a _ _
    apply mul_nonneg _ he
    split
    · exact mul_nonneg (hg _ _) (mul_nonneg (freq_nonneg _) (freq_nonneg _))
    · exact le_rfl

-- First-moment correction for a good slab at `u ∈ [0,1]` and cutoff `n ≥ 17`.
theorem Good.size_bound {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    weight s u n (sizeTerm s u) ≤ weight s u 17 (sizeTerm s u) + s.err 176 100000 := by
  apply weight_tail hs hu hn (fun i j => (i : ℝ) + j) (by intros; positivity) (by decide)
  simpa only [Nat.cast_ofNat] using tail_size hn

-- Same-sign correction for a good slab at `u ∈ [0,1]` and cutoff `n ≥ 17`.
theorem Good.same_bound {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    weight s u n (sameTerm s u) ≤ weight s u 17 (sameTerm s u) + s.err 243 10000 := by
  apply weight_tail hs hu hn (fun i j => falling i + falling j)
    (by intros; unfold falling; positivity) (by decide)
  simpa only [Nat.cast_ofNat] using tail_same hn

-- Mixed-moment correction for a good slab at `u ∈ [0,1]` and cutoff `n ≥ 17`.
theorem Good.mixed_bound {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    weight s u n (mixTerm s u) ≤ weight s u 17 (mixTerm s u) + s.err 715 100000 := by
  apply weight_tail hs hu hn (fun i j => (i : ℝ) * j) (by intros; positivity) (by decide)
  simpa only [Nat.cast_ofNat] using tail_mixed hn

private theorem outside_zero (s : Slab) (u : ℝ) {n : ℕ} (hn : 17 ≤ n) (g : ℕ → ℕ → ℝ) :
    weight s u n (fun i j => g i j * s.R u i j) =
      weight s u 17 (fun i j => g i j * s.R u i j) := by
  rw [split_weight hn, add_eq_left]
  refine sum_eq_zero fun ij _ => ?_
  split
  · have he : 16 < max ij.1 ij.2 := by omega
    simp [Slab.R, he]
  · rfl

-- The positive action demand is unchanged for cutoffs `n ≥ 17`.
theorem pos_weight (s : Slab) (u : ℝ) {n : ℕ} (hn : 17 ≤ n) :
    weight s u n (posTerm s u) = weight s u 17 (posTerm s u) :=
  outside_zero s u hn (fun i j => (max i j : ℕ))

-- The negative action demand is unchanged for cutoffs `n ≥ 17`.
theorem neg_weight (s : Slab) (u : ℝ) {n : ℕ} (hn : 17 ≤ n) :
    weight s u n (negTerm s u) = weight s u 17 (negTerm s u) :=
  outside_zero s u hn (fun i j => (min i j : ℕ))

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
