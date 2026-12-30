/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofa.FiveTurnBound.SixGapDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching pieces of the upper and lower graphs

For continuous graphs satisfying the five pairs of translation inequalities
and the horizontal strip bounds, split the upper graph integral into two
pieces per gap. Integrate the lower graph over the second pieces first,
followed by the first pieces, keeping the order within each group.
The signed costs of the translations bound the difference of the integrals.
Only the open interiors of the pieces need to be compared.
-/

namespace MovingSofa.FiveTurnBound

private lemma translateInterval (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b d c : ℝ) (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, g t - f (t + d) ≤ c) :
    (∫ t in a..b, g t) - (∫ t in (a + d)..(b + d), f t) ≤ (b - a) * c := by
  have hi : Continuous fun t => f (t + d) := hf.comp (continuous_id.add continuous_const)
  rw [← intervalIntegral.integral_comp_add_right f d,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hab
    ((hg.sub hi).intervalIntegrable a b) (intervalIntegrable_const (c := c)) h
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h₁

/-- The telescoping identity `Fin.sum_Iic_sub` at the last index. -/
private lemma telescope (p : Fin 7 → ℝ) :
    ∑ i : Fin 6, (p i.succ - p i.castSucc) = p (Fin.last 6) - p 0 := by
  have h := Fin.sum_Iic_sub (Fin.last 5) p
  rw [show Finset.Iic (Fin.last 5) = Finset.univ from Finset.Iic_top, Fin.succ_last] at h
  exact h

/-- Apply `Fin.sum_Iic_sub` to a primitive of a continuous function,
using `intervalIntegral.integral_interval_sub_left` for the increments. -/
private lemma chain (f : ℝ → ℝ) (hf : Continuous f) (c : Fin 7 → ℝ) :
    ∑ i : Fin 6, (∫ t in c i.castSucc..c i.succ, f t) =
      ∫ t in c 0..c (Fin.last 6), f t := by
  have h := telescope fun i => ∫ t in (0 : ℝ)..c i, f t
  simp only [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)] at h
  exact h

private noncomputable def lengthBefore (x : Fin 6 → ℝ) (i : Fin 7) : ℝ :=
  ∑ j, if j.val < i.val then x j else 0

private lemma prefix_step (x : Fin 6 → ℝ) (i : Fin 6) :
    lengthBefore x i.succ = lengthBefore x i.castSucc + x i := by
  have h (j : Fin 6) :
      (if j.val < i.succ.val then x j else 0) =
        (if j.val < i.castSucc.val then x j else 0) + (if j = i then x j else 0) := by
    rcases lt_trichotomy j i with h | h | h
    · simp [h.ne, Fin.lt_def.mp h, (Fin.lt_def.mp h).le]
    · simp [h]
    · simp [h.ne', (Fin.lt_def.mp h).not_ge, (Fin.lt_def.mp h).not_gt]
  unfold lengthBefore
  simp_rw [h, Finset.sum_add_distrib]
  simp

private lemma suffix (x : Fin 6 → ℝ) (i : Fin 6) :
    (∑ j, if i ≤ j then x j else 0) = (∑ j, x j) - lengthBefore x i.castSucc := by
  rw [eq_sub_iff_add_eq, lengthBefore, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ j
  · simp [h, (Fin.le_def.mp h).not_gt]
  · simp [h, Fin.lt_def.mp (lt_of_not_ge h)]

-- The endpoints of the two reassembled groups are A and B.
private lemma rearrange (c : Fin 7 → ℝ) (x y : Fin 6 → ℝ)
    (hd : ∀ i, x i + y i = c i.succ - c i.castSucc) :
    ∃ A B : Fin 7 → ℝ, B 0 = c 0 ∧ A 0 = B (Fin.last 6) ∧
      A (Fin.last 6) = c (Fin.last 6) ∧ ∀ i : Fin 6,
        let d := ∑ j, if i ≤ j then y j else 0
        let e := ∑ j, if j ≤ i then x j else 0
        A i.castSucc = c i.castSucc + d ∧ A i.succ = c i.castSucc + x i + d ∧
        B i.castSucc = c i.castSucc + x i + -e ∧ B i.succ = c i.succ + -e := by
  let A := fun i => c i + ((∑ j, y j) - lengthBefore y i)
  let B := fun i => c i - lengthBefore x i
  have h₀ (v : Fin 6 → ℝ) : lengthBefore v 0 = 0 := by simp [lengthBefore]
  have h₆ (v : Fin 6 → ℝ) : lengthBefore v (Fin.last 6) = ∑ j, v j := by
    simp [lengthBefore]
  refine ⟨A, B, by simp [B, h₀], ?_, by simp only [A, h₆, sub_self, add_zero], ?_⟩
  · have h := telescope c
    simp_rw [← hd, Finset.sum_add_distrib] at h
    simp only [A, B, h₀, h₆]
    linarith
  intro i
  have he : (∑ j, if j ≤ i then x j else 0) = lengthBefore x i.succ := by
    simp only [lengthBefore, Fin.val_succ, Nat.lt_succ_iff, Fin.le_def]
  dsimp only [A, B]
  rw [suffix, he, prefix_step, prefix_step]
  exact ⟨rfl, by linarith [hd i], by ring, by ring⟩

private lemma matchPieces (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (c : Fin 7 → ℝ) (x y : Fin 6 → ℝ)
    (hd : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ x i + y i = c i.succ - c i.castSucc)
    (u v : Fin 6 → ℝ)
    (h₁ : ∀ i : Fin 6, ∀ t ∈ Set.Ioo (c i.castSucc) (c i.succ),
      g t - f (t + ∑ j, if i ≤ j then y j else 0) ≤ u i)
    (h₂ : ∀ i : Fin 6, ∀ t ∈ Set.Ioo (c i.castSucc) (c i.succ),
      g t - f (t - ∑ j, if j ≤ i then x j else 0) ≤ v i) :
    (∫ t in c 0..c (Fin.last 6), g t - f t) ≤
      (∑ i, x i * u i) + ∑ i, y i * v i := by
  obtain ⟨A, B, h₀, hAB, h₆, ha⟩ := rearrange c x y fun i => (hd i).2.2
  have step (i : Fin 6) :
      (∫ t in c i.castSucc..c i.succ, g t) -
        ((∫ t in B i.castSucc..B i.succ, f t) + (∫ t in A i.castSucc..A i.succ, f t)) ≤
          x i * u i + y i * v i := by
    obtain ⟨hA, hA', hB, hB'⟩ := ha i
    obtain ⟨hx, hy, he⟩ := hd i
    have hl := le_add_of_nonneg_right (a := c i.castSucc) hx
    have hr : c i.castSucc + x i ≤ c i.succ := by linarith
    have left := translateInterval f g hf hg _ _ _ _ hl
      (fun t ht => h₁ i t ⟨ht.1, ht.2.trans_le hr⟩)
    have right := translateInterval f g hf hg _ _ (-(∑ j, if j ≤ i then x j else 0)) _ hr
      (fun t ht => h₂ i t ⟨hl.trans_lt ht.1, ht.2⟩)
    rw [← hA, ← hA', add_sub_cancel_left] at left
    rw [← hB, ← hB', show c i.succ - (c i.castSucc + x i) = y i by linarith] at right
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ (c i.castSucc + x i)) (hg.intervalIntegrable _ _)]
    linarith only [left, right]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    chain g hg, chain f hf B, chain f hf A, h₀, hAB, h₆,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)] at total
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  exact total

/-- Let `f` and `g` be continuous on the line with `0 ≤ f` and `g ≤ 1`.
Suppose that at each of five real positions, the difference between `g`
and every translate of `f` satisfies the rising estimate on the right
and the falling estimate on the left, with the indicated coefficients.
Then the signed integral of `g - f` on every interval `[l,r]` with `l ≤ r`
is at most `237/100`. No ordering of the positions is required. -/
public theorem integral_le_of_five_corners (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ t, 0 ≤ f t) (hg₁ : ∀ t, g t ≤ 1) (w : Fin 5 → ℝ)
    (hr : ∀ (i : Fin 5) (t d : ℝ), w i ≤ t →
      g t - f (t + d) ≤ (rising i.succ).2 - (rising i.succ).1 * d)
    (hl : ∀ (i : Fin 5) (t d : ℝ), t ≤ w i →
      g t - f (t - d) ≤ (falling i.castSucc).2 - (falling i.castSucc).1 * d)
    (l r : ℝ) (hlr : l ≤ r) :
    (∫ t in l..r, g t - f t) ≤ 237 / 100 := by
  obtain ⟨c, x, y, h₀, h₆, hc, hw, hd, h⟩ := six_gap_split l r hlr w
  have right (j : Fin 6) (t d : ℝ) (ht : t ∈ Set.Ioo (c j.castSucc) (c j.succ)) :
      g t - f (t + d) ≤ (rising j).2 - (rising j).1 * d := by
    induction j using Fin.cases with
    | zero =>
      rw [show rising 0 = (0, 1) by rfl]
      simpa using sub_le_self (g t) (hf₀ (t + d)) |>.trans (hg₁ t)
    | succ i =>
      apply hr
      have hlt := ht.1
      rw [hw i] at hlt
      exact (le_max_right _ _).trans
        ((min_lt_iff.mp hlt).resolve_left (not_lt.mpr (ht.2.le.trans (hc i.succ)))).le
  have left (j : Fin 6) (t d : ℝ) (ht : t ∈ Set.Ioo (c j.castSucc) (c j.succ)) :
      g t - f (t - d) ≤ (falling j).2 - (falling j).1 * d := by
    induction j using Fin.lastCases with
    | last =>
      rw [show falling (Fin.last 5) = (0, 1) by rfl]
      simpa using sub_le_self (g t) (hf₀ (t - d)) |>.trans (hg₁ t)
    | cast i =>
      apply hl
      have hlt : t < c i.succ.castSucc := ht.2
      rw [hw i] at hlt
      exact ((lt_max_iff.mp (lt_min_iff.mp hlt).2).resolve_left (not_lt.mpr ht.1.le)).le
  rw [← h₀, ← h₆]
  refine le_trans (matchPieces f g hf hg c x y hd
    (fun i => (rising i).2 - (rising i).1 * ∑ j, if i ≤ j then y j else 0)
    (fun j => (falling j).2 - (falling j).1 * ∑ i, if i ≤ j then x i else 0)
    (fun j t ht => right j t _ ht) (fun j t ht => left j t _ ht)) h

end MovingSofa.FiveTurnBound
