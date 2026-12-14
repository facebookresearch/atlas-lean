/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Touched

/-!
# The lower bound of the duality theorem

Let `Φ(π) = b(π) - c(π) + h(π) + f(π)` be the right-hand side of the Hannenhalli–Pevzner formula.
A reversal lowers `Φ` by at most one (`phi_srev`), the identity has `Φ = 0`, and `Φ` is
nonnegative, so every sorting of `π` by `k` reversals has `Φ(π) ≤ k` (`phi_le_of_sortable`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

/-- The right-hand side of the Hannenhalli–Pevzner formula, with the hurdles and the fortress
counted by `tau`. -/
noncomputable def Phi (n : ℕ) (π : List ℤ) : ℤ :=
  (sbreaks n π : ℤ) - cycles n π + tau (points n π) (unorientedComponents n π)

open Classical in
theorem phi_eq (n : ℕ) (π : List ℤ) :
    Phi n π = (sbreaks n π : ℤ) - cycles n π + hurdles n π +
      (if IsFortress n π then 1 else 0) := by
  unfold Phi
  have := hurdles_add_fort (n := n) (π := π)
  split_ifs at this ⊢ <;> omega

theorem nc_le (σ : ℕ → ℕ) (N : ℕ) : nc σ N ≤ N := by
  unfold nc cls
  exact Finset.card_image_le.trans (by simp)

theorem numOrbits_le (n : ℕ) (π : List ℤ) : numOrbits n π ≤ 2 * n + 2 := nc_le _ _

theorem phi_nonneg (h : SValid n π) : 0 ≤ Phi n π := by
  have e1 := bc_formula h
  have e2 := numOrbits_le n π
  unfold Phi
  have : 0 ≤ (tau (points n π) (unorientedComponents n π) : ℤ) := Int.natCast_nonneg _
  omega

/-- A reversal lowers `Φ` by at most one.

Source: derived here. -/
theorem phi_srev (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    Phi n π ≤ Phi n (srevBlock π i j) + 1 := by
  have hv := valid_srev h hij hj
  have e1 := bc_formula h
  have e2 := bc_formula hv
  unfold Phi
  by_cases hs : 2 * j + 3 ∈ forwardOrbit (cycleStep n π) (2 * i)
  · have hc := conn_of_reach h (by omega) hs
    have := tau_le_split_srev h hij hj hc (not_mem_unoriented_of_reach h hij hj hs)
    have e3 := numOrbits_srev_of_reach h i j hij hj hs
    omega
  by_cases hb : 2 * j + 2 ∈ forwardOrbit (cycleStep n π) (2 * i)
  · have hc := conn_of_reach h (by omega) hb
    have hc' : Conn (2 * n + 2) (gray n π) (2 * i) (2 * j + 3) :=
      hc.trans (black_edge_conn (chordDiagram_gray h) (s := j + 1) (by omega))
    have := tau_le_erase_srev h hij hj hc'
    have e3 := numOrbits_srev_of_reach_blk h i j hij hj hb
    omega
  · have := tau_le_pair_srev h hij hj
    have e3 := numOrbits_srev_of_not_reach h i j hij hj hs hb
    omega

theorem all_fixed_of_sbreaks_zero (h : SValid n π) (hb : sbreaks n π = 0) :
    ∀ x, x < 2 * n + 2 → cycleStep n π x = x := by
  have e := two_mul_sbreaks_add_fixCount h
  rw [hb] at e
  have hsub : fixPts (cycleStep n π) (2 * n + 2) ⊆ Finset.range (2 * n + 2) := by
    intro x hx
    exact Finset.mem_range.mpr (mem_fixPts.mp hx).1
  have hcard : (Finset.range (2 * n + 2)).card ≤ (fixPts (cycleStep n π) (2 * n + 2)).card := by
    unfold fixCount at e
    rw [Finset.card_range]; omega
  intro x hx
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hm : x ∈ fixPts (cycleStep n π) (2 * n + 2) := by
    rw [this]; exact Finset.mem_range.mpr hx
  exact (mem_fixPts.mp hm).2

theorem not_nontrivial_of_sbreaks_zero (h : SValid n π) (hb : sbreaks n π = 0)
    (t : Fin (n + 1)) : ¬ IsNontrivial n π t := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hx : ep0 n π t < 2 * n + 2 := ep0_lt h (by omega)
  have hy := blk_lt hN hx
  have hf := all_fixed_of_sbreaks_zero h hb _ hy
  have e : cycleStep n π (blk (ep0 n π t)) = ep1 n π t := by
    rw [cycleStep_eq]
    change gray n π (blk (blk (ep0 n π t))) = _
    rw [blk_blk]
    exact gray_ep0 h (by omega)
  rw [e] at hf
  intro hnt
  apply hnt
  rw [left_eq, right_eq]
  rw [Nat.even_iff, hf, blk_eq]
  split_ifs <;> omega

theorem phi_zero_of_sbreaks_zero (h : SValid n π) (hb : sbreaks n π = 0) : Phi n π = 0 := by
  have e1 := bc_formula h
  have e2 := numOrbits_le n π
  have hU : unorientedComponents n π = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro K hK
    obtain ⟨t, ht, -, -⟩ := mem_unoriented.mp hK
    exact not_nontrivial_of_sbreaks_zero h hb t ht
  unfold Phi
  rw [hU, tau_empty]
  omega

/-- **Lower bound.** Sorting `π` by `k` reversals needs `Φ(π) ≤ k`. -/
theorem phi_le_of_sortable {k : ℕ} (hs : SSortableIn k n π) (h : SValid n π) :
    Phi n π ≤ k := by
  induction hs with
  | done n =>
    rw [phi_zero_of_sbreaks_zero h (sbreaks_target n)]
    exact Int.natCast_nonneg 0
  | step k n pi i j hij hlt hs ih =>
    have hj : j < n := by rw [SValid_length n pi h] at hlt; exact hlt
    have hv := valid_srev h hij hj
    have := phi_srev h hij hj
    have := ih hv
    push_cast
    omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
