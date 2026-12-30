/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap between small and large exponents

There are more half-open intervals between successive powers-of-three cutoffs than
exponents other than the two endpoints.
-/

@[expose] public noncomputable section

namespace ExponentGap

open Finset

/-- The real cutoff $M/3^j$ for a natural maximum exponent $M$ and index $j$.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(§4.1, pp. 192–193 (partition of the ordered set of exponents), used again in §§4.2 and 5.2,
pp. 197 and 203)][fuchs2012composite] (not read; unverified). -/
def cut (M j : ℕ) : ℝ := M / (3 : ℝ) ^ j

/-- Let $s$ consist of $r\ge 2$ distinct nonnegative integers with least element zero and
largest element $M$. For some integer $2\le j\le r$, no exponent lies in $(M/3^j,M/3^{j-1}]$.
Both the small part at or below $M/3^j$ and the large part strictly above $M/3^{j-1}$
are nonempty. Every large exponent exceeds every small one by more than $2M/3^j$.
The absolute difference of two small exponents is at most $M/3^j$. All quotients are real.

Source: [C. Fuchs and U. Zannier, *Composite rational functions expressible with few terms*
(§4.1, pp. 192–193 (partition of the ordered set of exponents), used again in §§4.2 and 5.2,
pp. 197 and 203)][fuchs2012composite] (not read; unverified). -/
theorem gap (s : Finset ℕ) (r M : ℕ) (hr : 2 ≤ r) (hs : s.card = r)
    (h0 : 0 ∈ s) (hM : M ∈ s) (bound : ∀ v ∈ s, v ≤ M) :
    ∃ j ∈ Icc 2 r, (∀ u ∈ s, (u : ℝ) ≤ cut M j ∨ cut M (j - 1) < u) ∧
      (∃ u ∈ s, (u : ℝ) ≤ cut M j) ∧ (∃ v ∈ s, cut M (j - 1) < (v : ℝ)) ∧
      (∀ u ∈ s, ∀ v ∈ s, (u : ℝ) ≤ cut M j → cut M (j - 1) < (v : ℝ) →
        2 * (M : ℝ) / 3 ^ j < (v : ℝ) - u) ∧
      (∀ u ∈ s, ∀ v ∈ s, (u : ℝ) ≤ cut M j → (v : ℝ) ≤ cut M j →
        |(v : ℝ) - u| ≤ cut M j) := by
  have pos : 0 < M := by
    by_contra! h
    have sub : s ⊆ {0} := fun i hi =>
      mem_singleton.mpr (Nat.eq_zero_of_le_zero ((bound i hi).trans h))
    have := card_le_card sub
    simp only [card_singleton] at this
    omega
  have dec : StrictAnti (cut M) := by
    intro i j hij
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hij)
  have top (j) (hj : j ∈ Icc 2 r) : cut M (j - 1) < (M : ℝ) := by
    have := (mem_Icc.mp hj).1
    simpa [cut] using dec (show 0 < j - 1 by omega)
  have pick : ∃ j ∈ Icc 2 r, ∀ u ∈ s, (u : ℝ) ∉ Set.Ioc (cut M j) (cut M (j - 1)) := by
    by_contra! bad
    choose! f hf hmem using bad
    let interior := (s.erase 0).erase M
    have smaller : interior.card < (Icc 2 r).card := by
      have hM' : M ∈ s.erase 0 := mem_erase.mpr ⟨pos.ne', hM⟩
      unfold interior
      rw [card_erase_of_mem hM', card_erase_of_mem h0, hs, Nat.card_Icc]
      omega
    have inside : Set.MapsTo f ↑(Icc 2 r) ↑interior := by
      intro i hi
      have h1 := lt_trans (show 0 < cut M i by unfold cut; positivity) (hmem i hi).1
      have h2 := (hmem i hi).2.trans_lt (top i hi)
      exact mem_erase.mpr ⟨by exact_mod_cast h2.ne,
        mem_erase.mpr ⟨by exact_mod_cast h1.ne', hf i hi⟩⟩
    obtain ⟨i, hi, j, hj, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to smaller inside
    have sep {a b : ℕ} (hab : a < b) :
        Disjoint (Set.Ioc (cut M b) (cut M (b - 1))) (Set.Ioc (cut M a) (cut M (a - 1))) :=
      Set.Ioc_disjoint_Ioc_of_le (dec.antitone (by omega))
    rcases lt_or_gt_of_ne ne with h | h
    · exact (sep h).notMem_of_mem_left (hmem j hj) (eq ▸ hmem i hi)
    · exact (sep h).notMem_of_mem_left (hmem i hi) (eq.symm ▸ hmem j hj)
  obtain ⟨j, hj, h⟩ := pick
  have hc : cut M (j - 1) = 3 * cut M j := by
    have := (mem_Icc.mp hj).1
    unfold cut
    conv_rhs => rw [show (3 : ℝ) ^ j = 3 ^ (j - 1) * 3 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  refine ⟨j, hj, ?_, ⟨0, h0, by rw [Nat.cast_zero]; unfold cut; positivity⟩,
    ⟨M, hM, top j hj⟩, ?_, ?_⟩
  · intro u hu
    have hout := h u hu
    rw [← Set.mem_compl_iff, Set.compl_Ioc] at hout
    exact hout
  · intro u _ v _ a b
    rw [mul_div_assoc]
    change 2 * cut M j < _
    linarith
  · intro u _ v _ a b
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v],
      by linarith [Nat.cast_nonneg (α := ℝ) u]⟩

end ExponentGap
