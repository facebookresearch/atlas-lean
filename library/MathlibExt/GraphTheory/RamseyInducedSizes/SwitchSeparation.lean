/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Separated positions along a switching sequence

The cardinality estimate charges each oversize step once. Clipping the positions at the terminal
value permits the last selected index to be replaced by the terminal index without losing a gap.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem greedy (f e : ℕ → ℝ) {ρ σ : ℝ} (hs : 0 < σ)
    (he : ∀ i, 0 ≤ e i) (hstep : ∀ i, f (i + 1) ≤ f i + ρ + e i) (t : ℕ) :
    ∃ I : Finset ℕ, ∃ m ∈ I, 0 ∈ I ∧ (∀ i ∈ I, i ≤ m) ∧ m ≤ t ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j → f i + σ ≤ f j) ∧ f t < f m + σ ∧
      f m - f 0 ≤ ((I.card : ℝ) - 1) * (ρ + σ) + ∑ i ∈ range t, e i := by
  induction t with
  | zero =>
    refine ⟨{0}, 0, by simp, by simp, by simp, le_rfl, by simp, ?_, by simp⟩
    linarith
  | succ t ih =>
    obtain ⟨I, m, hm, hz, hmax, hmt, hsep, hlast, hcost⟩ := ih
    by_cases hnew : f m + σ ≤ f (t + 1)
    · have hnot : t + 1 ∉ I := fun h => by have hle := hmax _ h; omega
      refine ⟨insert (t + 1) I, t + 1, mem_insert_self .., mem_insert_of_mem hz, ?_, le_rfl,
        ?_, by linarith, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rfl
        · exact (hmax i hi).trans (by omega)
      · intro i hi j hj hij
        rcases mem_insert.mp hi with rfl | hi
        · rcases mem_insert.mp hj with rfl | hj
          · omega
          · have hjm := hmax j hj; omega
        · rcases mem_insert.mp hj with rfl | hj
          · rcases eq_or_lt_of_le (hmax i hi) with rfl | him
            · exact hnew
            · linarith only [hsep i hi m hm him, hs, hnew]
          · exact hsep i hi j hj hij
      · rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one, sum_range_succ]
        linarith only [hcost, hlast, hstep t]
    · refine ⟨I, m, hm, hz, hmax, hmt.trans (Nat.le_succ _), hsep, lt_of_not_ge hnew, ?_⟩
      rw [sum_range_succ]
      linarith only [hcost, he t]

/-- Let a sequence have terminal value at least `σ > 0` above its initial value, and let `ρ ≥ 0`.
There is an index set containing both endpoints, separated in value by at least `σ` in index
order. The total rise is at most its size times `ρ + σ`, plus the sum of all upward steps
larger than `ρ`. -/
public theorem separated_switches (p : ℕ → ℝ) (τ : ℕ) {ρ σ : ℝ} (hr : 0 ≤ ρ) (hs : 0 < σ)
    (hspan : p 0 + σ ≤ p τ) :
    ∃ J ⊆ range (τ + 1), 0 ∈ J ∧ τ ∈ J ∧ (∀ i ∈ J, ∀ j ∈ J, i < j → p i + σ ≤ p j) ∧
      p τ - p 0 ≤ J.card * (ρ + σ) +
        ∑ i ∈ range τ, (if ρ < p (i + 1) - p i then p (i + 1) - p i else 0) := by
  let f i := min (p i) (p τ)
  let e i := if ρ < p (i + 1) - p i then p (i + 1) - p i else 0
  have he (i : ℕ) : 0 ≤ e i := by dsimp only [e]; split <;> linarith
  have hstep (i : ℕ) : f (i + 1) ≤ f i + ρ + e i := by
    have hpi : p (i + 1) ≤ p i + ρ + e i := by dsimp only [e]; split <;> linarith
    by_cases h : p i ≤ p τ
    · exact (min_le_left ..).trans (by simpa only [f, min_eq_left h] using hpi)
    · have hf : f i = p τ := min_eq_right (le_of_not_ge h)
      rw [hf]
      linarith only [min_le_right (p (i + 1)) (p τ), hr, he i]
  obtain ⟨I, m, hm, hz, hmax, hmt, hsep, hlast, hcost⟩ := greedy f e hs he hstep τ
  have hf0 : f 0 = p 0 := min_eq_left (by linarith)
  have hfτ : f τ = p τ := min_self _
  have hm0 : m ≠ 0 := fun h => by rw [h, hfτ, hf0] at hlast; linarith
  have hnot : τ ∉ I.erase m := fun h => by
    obtain ⟨hne, hi⟩ := mem_erase.mp h
    have hle := hmax _ hi
    omega
  let J := insert τ (I.erase m)
  have hJ : J.card = I.card := by
    dsimp only [J]
    rw [card_insert_of_notMem hnot, card_erase_of_mem hm]
    have hi := card_pos.mpr ⟨m, hm⟩
    omega
  have horig {i : ℕ} (hi : i ∈ I.erase m) : f i = p i := by
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    have hi' := hsep i hi m hm (lt_of_le_of_ne (hmax _ hi) hne)
    have hlt : f i < p τ := by linarith only [hi', hs, min_le_right (p m) (p τ)]
    by_contra hn
    have hbad : p τ ≤ p i := by by_contra! hh; exact hn (min_eq_left hh.le)
    exact hlt.ne (min_eq_right hbad)
  refine ⟨J, ?_, mem_insert_of_mem (mem_erase.mpr ⟨hm0.symm, hz⟩), mem_insert_self .., ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact self_mem_range_succ _
    · exact mem_range.mpr (Nat.lt_succ_of_le ((hmax i (mem_erase.mp hi).2).trans hmt))
  · intro i hi j hj hij
    rcases mem_insert.mp hi with hτi | hiI
    · rcases mem_insert.mp hj with hτj | hjI
      · omega
      · have hle := hmax j (mem_erase.mp hjI).2; omega
    · rcases mem_insert.mp hj with hτj | hjI
      · rw [hτj, ← horig hiI]
        exact (hsep _ (mem_erase.mp hiI).2 _ hm
          (lt_of_le_of_ne (hmax _ (mem_erase.mp hiI).2) (mem_erase.mp hiI).1)).trans
          (min_le_right ..)
      · simpa only [horig hiI, horig hjI] using
          hsep _ (mem_erase.mp hiI).2 _ (mem_erase.mp hjI).2 hij
  · rw [hJ, ← hf0, ← hfτ]
    change f τ - f 0 ≤ (I.card : ℝ) * (ρ + σ) + ∑ i ∈ range τ, e i
    linarith only [hlast, hcost, hr]

end MathlibExt.GraphTheory.RamseyInducedSizes
