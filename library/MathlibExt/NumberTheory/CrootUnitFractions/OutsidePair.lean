/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.WindowFiberMass
import MathlibExt.NumberTheory.CrootUnitFractions.ExceptionalDivisors
import Mathlib.Data.Int.Interval

/-!
# Bounding denominators outside both selected fibers

Each exceptional denominator either misses the window or divides a third integer of the
window. The latter fibers are small because their members divide a common nonzero product
of two differences.
-/

open Filter Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem card_window_le {W : Finset ℤ} {w : ℤ} {d : ℕ} (hw : w ∈ W)
    (hd : ∀ x ∈ W, ∀ z ∈ W, (x - z).natAbs ≤ d) : W.card ≤ 2 * d + 1 := by
  have hsub : W ⊆ Icc (w - d) (w + d) := by
    intro x hx
    have h : ((x-w).natAbs : ℤ) ≤ d := by exact_mod_cast hd x hx w hw
    rw [Int.natCast_natAbs, abs_le] at h
    exact mem_Icc.mpr (by omega)
  exact (card_le_card hsub).trans (by rw [Int.card_Icc]; omega)

private theorem outside_card_le {E : Finset ℕ} {W : Finset ℤ} {w z : ℤ} {K : ℕ}
    (hK : ∀ x ∈ W, x ≠ w → x ≠ z → (E.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)).card ≤ K) :
    (E.filter (fun n : ℕ ↦ ¬((n : ℤ) ∣ w ∨ (n : ℤ) ∣ z))).card ≤
      (missed E W).card + W.card * K := by
  classical
  let D := E.filter (fun n : ℕ ↦ ¬((n : ℤ) ∣ w ∨ (n : ℤ) ∣ z))
  let A (x : ℤ) := D.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)
  have hcover : D ⊆ missed E W ∪ W.biUnion A := by
    intro n hn
    by_cases h : ∃ x ∈ W, (n : ℤ) ∣ x
    · obtain ⟨x, hx, hd⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hn, hd⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, h⟩)
  have hc (x : ℤ) (hx : x ∈ W) : (A x).card ≤ K := by
    by_cases h : x = w ∨ x = z
    · have he : A x = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
        obtain ⟨hn, hnx⟩ := mem_filter.mp hn
        exact (mem_filter.mp hn).2 (h.elim (fun e ↦ Or.inl (e ▸ hnx)) (fun e ↦ Or.inr (e ▸ hnx)))
      simp [he]
    · refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
      exact hK x hx (fun e ↦ h (Or.inl e)) (fun e ↦ h (Or.inr e))
  have hsum : ∑ x ∈ W, (A x).card ≤ W.card * K := by
    simpa using sum_le_sum hc
  exact (card_le_card hcover).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_biUnion_le ..).trans hsum) _))

/-- Suppose every squarefree denominator divides `w*z`, where `w,z` lie in a window of
diameter at most `B^105`. If at most `B^111` denominators miss that window, at most
`2*B^111` divide neither `w` nor `z`, uniformly for all sufficiently large `B`. -/
public theorem eventually_few_outside_pair : ∀ᶠ B : ℕ in atTop,
    ∀ (E : Finset ℕ) (W : Finset ℤ) (w z : ℤ), w ∈ W → z ∈ W →
      (∀ x ∈ W, ∀ y ∈ W, (x-y).natAbs ≤ B ^ 105) → (missed E W).card ≤ B ^ 111 →
      (∀ n ∈ E, Squarefree n ∧ (n : ℤ) ∣ w*z) →
      (E.filter (fun n : ℕ ↦ ¬((n : ℤ) ∣ w ∨ (n : ℤ) ∣ z))).card ≤ 2 * B ^ 111 := by
  obtain ⟨C, hC⟩ := exists_exceptional_divisor_bound
  filter_upwards [eventually_ge_atTop (3 * C), eventually_gt_atTop 0] with B hB hb
  intro E W w z hw hz hdiam hmiss hF
  have hc (x : ℤ) (hx : x ∈ W) (hxw : x ≠ w) (hxz : x ≠ z) :
      (E.filter (fun n : ℕ ↦ (n : ℤ) ∣ x)).card ≤ C * B ^ 5 := by
    refine hC B x w z _ hxw hxz (hdiam x hx w hw) (hdiam x hx z hz) fun n hn ↦ ?_
    obtain ⟨hn, hnx⟩ := mem_filter.mp hn
    exact ⟨(hF n hn).1, hnx, (hF n hn).2⟩
  have hW : W.card ≤ 3 * B ^ 105 := by
    have hone := Nat.one_le_pow 105 B hb
    have hbound := card_window_le hw hdiam
    omega
  have hprod : W.card * (C * B ^ 5) ≤ B ^ 111 := by
    calc
      _ ≤ (3 * B ^ 105) * (C * B ^ 5) := Nat.mul_le_mul_right _ hW
      _ = (3 * C) * B ^ 110 := by ring
      _ ≤ B * B ^ 110 := Nat.mul_le_mul_right _ hB
      _ = _ := (pow_succ' B 110).symm
  exact (outside_card_le hc).trans ((Nat.add_le_add hmiss hprod).trans_eq (two_mul _).symm)

end MathlibExt.NumberTheory.CrootUnitFractions
