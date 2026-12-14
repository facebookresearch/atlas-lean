/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Model

/-!
# The gray edges of a signed permutation as chords

The gray edge `t` joins the positions `ep0 t = pos (2t)` and `ep1 t = pos (2t + 1)` of the unsigned
image. A reversal reflects the ends of every gray edge (`ep0_srev`, `ep1_srev`); two gray edges
overlap in the sense of `Overlap` exactly when their chords interleave (`overlap_iff`), and the
overlap of two distinct gray edges is complemented by a reversal exactly when both cross the
reflected interval (`overlap_srev_iff`), while the orientation of a gray edge changes exactly when
it crosses it (`isOriented_srev_iff`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The position of the first value of the gray edge `t`. -/
def ep0 (n : ℕ) (π : List ℤ) (t : ℕ) : ℕ := pos n π (2 * t)

/-- The position of the second value of the gray edge `t`. -/
def ep1 (n : ℕ) (π : List ℤ) (t : ℕ) : ℕ := pos n π (2 * t + 1)

theorem left_eq (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) :
    left n π t = min (ep0 n π t) (ep1 n π t) := rfl

theorem right_eq (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) :
    right n π t = max (ep0 n π t) (ep1 n π t) := rfl

theorem isOriented_iff (n : ℕ) (π : List ℤ) (t : Fin (n + 1)) :
    IsOriented n π t ↔ ep0 n π t % 2 = ep1 n π t % 2 := Iff.rfl

/-- Positions of distinct values are distinct. -/
theorem pos_injOn {n : ℕ} {π : List ℤ} (h : SValid n π) {v w : ℕ} (hv : v < 2 * n + 2)
    (hw : w < 2 * n + 2) (hvw : pos n π v = pos n π w) : v = w := by
  have := congrArg (img n π) hvw
  rwa [img_pos h hv, img_pos h hw] at this

/-- The ends of the gray edges are below `2n+2`. -/
theorem ep0_lt {n : ℕ} {π : List ℤ} (h : SValid n π) {t : ℕ} (ht : t ≤ n) :
    ep0 n π t < 2 * n + 2 := pos_lt h (by omega)

theorem ep1_lt {n : ℕ} {π : List ℤ} (h : SValid n π) {t : ℕ} (ht : t ≤ n) :
    ep1 n π t < 2 * n + 2 := pos_lt h (by omega)

/-- A reversal reflects the first end of every gray edge. -/
theorem ep0_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
    {t : ℕ} (ht : t ≤ n) :
    ep0 n (srevBlock π i j) t = rv (2 * i + 1) (2 * j + 2) (ep0 n π t) :=
  pos_srev h i j hij hj (by omega)

/-- A reversal reflects the second end of every gray edge. -/
theorem ep1_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
    {t : ℕ} (ht : t ≤ n) :
    ep1 n (srevBlock π i j) t = rv (2 * i + 1) (2 * j + 2) (ep1 n π t) :=
  pos_srev h i j hij hj (by omega)

/-- The four ends of two different gray edges are distinct. -/
theorem ends_ne {n : ℕ} {π : List ℤ} (h : SValid n π) {s t : ℕ} (hs : s ≤ n) (ht : t ≤ n)
    (hst : s ≠ t) :
    ep0 n π s ≠ ep1 n π s ∧ ep0 n π s ≠ ep0 n π t ∧ ep0 n π s ≠ ep1 n π t ∧
      ep1 n π s ≠ ep0 n π t ∧ ep1 n π s ≠ ep1 n π t ∧ ep0 n π t ≠ ep1 n π t := by
  have inj : ∀ v w : ℕ, v < 2 * n + 2 → w < 2 * n + 2 → pos n π v = pos n π w → v = w :=
    fun v w hv hw hvw => pos_injOn h hv hw hvw
  unfold ep0 ep1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hc <;> have := inj _ _ (by omega) (by omega) hc <;>
    omega

/-- Two gray edges overlap exactly when their chords interleave. -/
theorem overlap_iff {n : ℕ} {π : List ℤ} (h : SValid n π) (s t : Fin (n + 1)) :
    Overlap n π s t ↔ Ovl (ep0 n π s) (ep1 n π s) (ep0 n π t) (ep1 n π t) := by
  by_cases hst : (s : ℕ) = t
  · have e : s = t := Fin.ext hst
    subst e
    unfold Overlap Ovl
    simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo]
    simp only [left_eq, right_eq]
    constructor
    · rintro ⟨-, -, h1 | h1⟩ <;> omega
    · intro h1; exfalso; apply h1; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      ends_ne h (Nat.lt_succ_iff.mp s.2) (Nat.lt_succ_iff.mp t.2) hst
    unfold Overlap IsNontrivial Ovl
    simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo]
    simp only [left_eq, right_eq]
    constructor
    · rintro ⟨-, -, h7⟩; omega
    · intro h7
      refine ⟨?_, ?_, by omega⟩ <;> omega

/-- **A reversal complements the overlap of the gray edges that cross the reflected interval.**
Two different gray edges overlap after the reversal of the entries `i..j` exactly when they
overlapped before, unless both have exactly one end among the reflected positions `2i+1..2j+2`,
in which case exactly when they did not. -/
theorem overlap_srev_iff {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) (s t : Fin (n + 1)) (hst : s ≠ t) :
    Overlap n (srevBlock π i j) s t ↔
      (Overlap n π s t ↔ ¬ (Cr (2 * i + 1) (2 * j + 2) (ep0 n π s) (ep1 n π s) ∧
        Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t))) := by
  have hv := srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)
  have hs := Nat.lt_succ_iff.mp s.2
  have ht := Nat.lt_succ_iff.mp t.2
  obtain ⟨-, h2, h3, h4, h5, -⟩ := ends_ne h hs ht (fun e => hst (Fin.ext e))
  rw [overlap_iff hv, overlap_iff h, ep0_srev h i j hij hj hs, ep1_srev h i j hij hj hs,
    ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht]
  exact ovl_rv _ _ _ _ _ _ (by omega) h2 h3 h4 h5

/-- **A reversal changes the orientation of a gray edge exactly when it crosses the reflected
interval.** -/
theorem isOriented_srev_iff {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) (t : Fin (n + 1)) :
    IsOriented n (srevBlock π i j) t ↔
      (IsOriented n π t ↔ ¬ Cr (2 * i + 1) (2 * j + 2) (ep0 n π t) (ep1 n π t)) := by
  have ht := Nat.lt_succ_iff.mp t.2
  rw [isOriented_iff, isOriented_iff, ep0_srev h i j hij hj ht, ep1_srev h i j hij hj ht]
  have h0 := rv_mod_two (2 * i + 1) (2 * j + 2) (ep0 n π t) (by omega)
  have h1 := rv_mod_two (2 * i + 1) (2 * j + 2) (ep1 n π t) (by omega)
  unfold Cr
  simp only [Set.mem_Icc]
  by_cases ha : 2 * i + 1 ≤ ep0 n π t ∧ ep0 n π t ≤ 2 * j + 2 <;>
    by_cases hb : 2 * i + 1 ≤ ep1 n π t ∧ ep1 n π t ≤ 2 * j + 2 <;>
    simp only [ha, hb, and_self, ↓reduceIte] at h0 h1 <;> omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
