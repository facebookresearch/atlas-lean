/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Displacement energy on the integer line

For a decreasing radial profile in `[0,1]`, the sum of the absolute changes under any map of
displacement at most `B` is at most `6 B`. A uniform one-step estimate then bounds the sum
of the squared changes, with no dependence on the size of the finite window.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

private theorem shift_sum (r : ℕ → ℝ) (lo : ∀ i, 0 ≤ r i) (hi : ∀ i, r i ≤ 1) (n b : ℕ) :
    ∑ i ∈ Finset.range n, (r i - r (b + i)) ≤ b := by
  have h := Finset.sum_range_add r n b
  have h' := Finset.sum_range_add r b n
  rw [Nat.add_comm n b] at h
  have hh : (∑ i ∈ Finset.range b, r i) ≤ b := by
    simpa using Finset.sum_le_sum (s := Finset.range b) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib]
  linarith [Finset.sum_nonneg (s := Finset.range b) (fun i _ => lo (n + i))]

private theorem gap_sum (r : ℕ → ℝ) (lo : ∀ i, 0 ≤ r i) (hi : ∀ i, r i ≤ 1) (n b : ℕ) :
    ∑ i ∈ Finset.range n, (r (i - b) - r (i + b)) ≤ 3 * b := by
  have first (k : ℕ) : (∑ i ∈ Finset.range k, (r (i - b) - r (i + b))) ≤ k := by
    simpa using Finset.sum_le_sum (s := Finset.range k) (fun i _ =>
      show r (i-b) - r (i+b) ≤ 1 by linarith [hi (i-b), lo (i+b)])
  rcases le_total n b with h | h
  · exact (first n).trans (by exact_mod_cast (show n ≤ 3 * b by omega))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have he (i : ℕ) : b + i + b = 2*b + i := by omega
  simp only [Nat.add_sub_cancel_left, he]
  have hshift := shift_sum r lo hi m (2*b)
  push_cast at hshift
  linarith [first b]

private theorem step_many (r : ℕ → ℝ) (L : ℝ) (step : ∀ i, r i - r (i + 1) ≤ L) (a k : ℕ) :
    r a - r (a + k) ≤ k * L := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [Nat.cast_succ, add_mul, one_mul, show a + k.succ = a + k + 1 by omega]
    linarith [step (a + k)]

/-- For a nonincreasing radial profile between `0` and `1` with successive drops at most
`L ≥ 0`, any map of integer displacement at most `B` has squared profile change at most
`6 B² L` on every finite set of coordinates. -/
theorem radial_displacement_energy (r : ℕ → ℝ) (lo : ∀ i, 0 ≤ r i) (hi : ∀ i, r i ≤ 1)
    (mono : Antitone r) (L : ℝ) (hL : 0 ≤ L) (step : ∀ i, r i - r (i + 1) ≤ L)
    (g : ℤ → ℤ) (B : ℕ) (bd : ∀ x, (g x - x).natAbs ≤ B) (J : Finset ℤ) :
    ∑ x ∈ J, (r x.natAbs - r (g x).natAbs) ^ 2 ≤ 6 * B ^ 2 * L := by
  classical
  let gap (i : ℕ) := r (i-B) - r (i+B)
  have nonneg (i : ℕ) : 0 ≤ gap i := sub_nonneg.mpr (mono (by omega))
  have bounds (x : ℤ) : x.natAbs - B ≤ (g x).natAbs ∧ (g x).natAbs ≤ x.natAbs + B := by
    have h := bd x; omega
  have err (x : ℤ) : |r x.natAbs - r (g x).natAbs| ≤ gap x.natAbs := by
    have h := bounds x
    dsimp [gap]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [mono h.1, mono h.2, mono (Nat.sub_le x.natAbs B),
      mono (show x.natAbs ≤ x.natAbs + B by omega)]
  have point (x : ℤ) : |r x.natAbs - r (g x).natAbs| ≤ B * L := by
    have h := bounds x
    rcases le_total x.natAbs (g x).natAbs with le | le
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono le))]
      have u := step_many r L step x.natAbs ((g x).natAbs - x.natAbs)
      rw [Nat.add_sub_of_le le] at u
      exact u.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (g x).natAbs - x.natAbs ≤ B by omega)) hL)
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono le)), neg_sub]
      have u := step_many r L step (g x).natAbs (x.natAbs - (g x).natAbs)
      rw [Nat.add_sub_of_le le] at u
      exact u.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show x.natAbs - (g x).natAbs ≤ B by omega)) hL)
  let M := J.sup Int.natAbs + 1
  have sums : (∑ x ∈ J, gap x.natAbs) ≤ 6 * B := by
    have key (i : ℕ) : ∑ x ∈ J with x.natAbs = i, gap x.natAbs ≤ 2 * gap i := by
      let S := J.filter (fun x => x.natAbs = i)
      have hs : S ⊆ {(i : ℤ), -(i : ℤ)} := by
        intro z hz
        have he := (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc : S.card ≤ 2 := (Finset.card_le_card hs).trans (Finset.card_le_two ..)
      calc
        _ = ∑ _x ∈ S, gap i := Finset.sum_congr rfl
          (fun x hx => congrArg gap (Finset.mem_filter.mp hx).2)
        _ = S.card * gap i := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (nonneg i)
    have hmem (x : ℤ) (hx : x ∈ J) : x.natAbs ∈ Finset.range M :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx))
    rw [← Finset.sum_fiberwise_of_maps_to hmem (fun x => gap x.natAbs)]
    have h := Finset.sum_le_sum (s := Finset.range M) (fun i _ => key i)
    rw [← Finset.mul_sum] at h
    linarith [gap_sum r lo hi M B]
  calc
    _ ≤ ∑ x ∈ J, (B * L) * gap x.natAbs := Finset.sum_le_sum fun x _ => by
      rw [← sq_abs, sq]
      exact mul_le_mul (point x) (err x) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL)
    _ ≤ (B * L) * (6 * B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left sums (by positivity)
    _ = _ := by ring

end MathlibExt.GroupTheory.JuschenkoMonod
