/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Core

/-!
# Squared discrepancies of exact and normalised near-zero counts as a sum over pairs
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

/-- Signed indicator of exact zeros against the normalised window. -/
noncomputable def alpha (W : Finset ℤ) (t : ℤ) : ℝ :=
  (if t = 0 then 1 else 0) - (if t ∈ W then 1 else 0) / W.card

private lemma alpha_eq_zero {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W) {t : ℤ} (ht : t ∉ W) :
    alpha W t = 0 := by
  have : t ≠ 0 := fun h => ht (h ▸ h0)
  simp [alpha, this, ht]

private lemma sum_alpha {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W) : ∑ t ∈ W, alpha W t = 0 := by
  have hc : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨0, h0⟩).ne'
  simp only [alpha, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' W 0]
  have : ∑ t ∈ W, (if t ∈ W then (1 : ℝ) else 0) / W.card = 1 := by
    rw [Finset.sum_congr rfl fun t ht => by rw [ite_eq_left ht]]
    simp [hc]
  rw [this]; simp [h0]

private lemma sum_abs_alpha_le {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W) : ∑ t ∈ W, |alpha W t| ≤ 2 := by
  have hc : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  calc ∑ t ∈ W, |alpha W t| ≤ ∑ t ∈ W, ((if t = 0 then 1 else 0) + 1 / (W.card : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [alpha, ite_eq_left ht]
        refine (abs_sub _ _).trans ?_
        gcongr
        · split_ifs <;> simp
        · rw [abs_of_nonneg (by positivity)]
    _ = 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' W 0, ite_eq_left h0]
        simp [hc.ne']
        norm_num

/-- Per-pair term of the sum of squared discrepancies. -/
noncomputable def pairTerm (F : Finset (Vec d n)) (W : Finset ℤ) (x y : Fin (n + 1) → ℤ) : ℝ :=
  ∑ a ∈ F, alpha W (ev d n a x) * alpha W (ev d n a y)

private lemma zeros_sub_near (X : Finset (Fin (n + 1) → ℤ)) (M : ℕ) (T : ℝ) (a : Vec d n) :
    zeros d n X a - near d n X M T a = ∑ x ∈ X, alpha (win M T) (ev d n a x) := by
  classical
  simp only [zeros, near, alpha, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum,
    Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> split_ifs <;> simp

/-- The sum over forms of the squared differences between exact and normalised near-zero counts
equals the sum of the per-pair terms. -/
lemma variance_eq (F : Finset (Vec d n)) (X : Finset (Fin (n + 1) → ℤ)) (M : ℕ) (T : ℝ) :
    ∑ a ∈ F, (zeros d n X a - near d n X M T a) ^ 2 =
      ∑ x ∈ X, ∑ y ∈ X, pairTerm F (win M T) x y := by
  simp only [zeros_sub_near, sq, Finset.sum_mul_sum, pairTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- Fibre counts of the pair of values. -/
noncomputable def cnt (F : Finset (Vec d n)) (x y : Fin (n + 1) → ℤ) (s t : ℤ) : ℝ := by
  classical
  exact ((F.filter fun a => ev d n a x = s ∧ ev d n a y = t).card : ℝ)

private lemma pairTerm_eq (F : Finset (Vec d n)) {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W)
    (x y : Fin (n + 1) → ℤ) :
    pairTerm F W x y = ∑ s ∈ W, ∑ t ∈ W, cnt F x y s t * (alpha W s * alpha W t) := by
  classical
  unfold pairTerm cnt
  have key (a : Vec d n) : alpha W (ev d n a x) * alpha W (ev d n a y) =
      ∑ s ∈ W, ∑ t ∈ W, (if ev d n a x = s ∧ ev d n a y = t then 1 else 0) *
        (alpha W s * alpha W t) := by
    by_cases hx : ev d n a x ∈ W
    · by_cases hy : ev d n a y ∈ W
      · rw [Finset.sum_eq_single (ev d n a x), Finset.sum_eq_single (ev d n a y)]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd hy h
        · intro s _ hs
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [Ne.symm hs]
        · intro h; exact absurd hx h
      · rw [alpha_eq_zero h0 hy, mul_zero]
        refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => ?_).symm
        have : ev d n a y ≠ t := fun e => hy (e ▸ ht)
        simp [this]
    · rw [alpha_eq_zero h0 hx, zero_mul]
      refine (Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t _ => ?_).symm
      have : ev d n a x ≠ s := fun e => hx (e ▸ hs)
      simp [this]
  rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, Finset.card_filter]
  push_cast
  rfl

/-- If `0 ∈ W` and every fibre count on `W × W` differs from the zero-fibre count by at most `E`,
the pair contributes at most `4E`. -/
lemma pairTerm_le_of_full (F : Finset (Vec d n)) {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W)
    (x y : Fin (n + 1) → ℤ) {E : ℝ}
    (hE : ∀ s ∈ W, ∀ t ∈ W, |cnt F x y s t - cnt F x y 0 0| ≤ E) :
    pairTerm F W x y ≤ 4 * E := by
  rw [pairTerm_eq F h0]
  have hsplit : ∑ s ∈ W, ∑ t ∈ W, cnt F x y s t * (alpha W s * alpha W t) =
      ∑ s ∈ W, ∑ t ∈ W, (cnt F x y s t - cnt F x y 0 0) * (alpha W s * alpha W t) := by
    have hz : ∑ s ∈ W, ∑ t ∈ W, cnt F x y 0 0 * (alpha W s * alpha W t) = 0 := by
      simp only [← Finset.mul_sum, sum_alpha h0, mul_zero, Finset.sum_const_zero]
    rw [← sub_zero (∑ s ∈ W, ∑ t ∈ W, cnt F x y s t * (alpha W s * alpha W t)), ← hz,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hsplit]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0 h0 0 h0)
  calc _ ≤ ∑ s ∈ W, ∑ t ∈ W, E * (|alpha W s| * |alpha W t|) := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hE s hs t ht) (by positivity)
    _ = E * ((∑ s ∈ W, |alpha W s|) * ∑ t ∈ W, |alpha W t|) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ ≤ E * (2 * 2) := by
        have h1 := sum_abs_alpha_le h0
        have h2 : 0 ≤ ∑ s ∈ W, |alpha W s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        gcongr
    _ = 4 * E := by ring

/-- If `0 ∈ W` and every fibre count on `W × W` is at most `C`, the pair contributes at most
`4C`. -/
lemma pairTerm_le (F : Finset (Vec d n)) {W : Finset ℤ} (h0 : (0 : ℤ) ∈ W)
    (x y : Fin (n + 1) → ℤ) {C : ℝ} (hC : ∀ s ∈ W, ∀ t ∈ W, cnt F x y s t ≤ C) :
    pairTerm F W x y ≤ 4 * C := by
  rw [pairTerm_eq F h0]
  have hC0 : 0 ≤ C := le_trans (by unfold cnt; positivity) (hC 0 h0 0 h0)
  calc _ ≤ ∑ s ∈ W, ∑ t ∈ W, C * (|alpha W s| * |alpha W t|) := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ cnt F x y s t by unfold cnt; positivity)]
        exact mul_le_mul_of_nonneg_right (hC s hs t ht) (by positivity)
    _ = C * ((∑ s ∈ W, |alpha W s|) * ∑ t ∈ W, |alpha W t|) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ ≤ C * (2 * 2) := by
        have h1 := sum_abs_alpha_le h0
        have h2 : 0 ≤ ∑ s ∈ W, |alpha W s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        gcongr
    _ = 4 * C := by ring

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
