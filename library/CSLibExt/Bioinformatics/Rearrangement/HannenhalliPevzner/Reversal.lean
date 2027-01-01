/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Cycles

/-!
# The effect of a reversal on the alternating cycles

A reversal of the entries `i..j` reflects the positions `2i+1..2j+2`, which replaces the black edges
`{2i, 2i+1}` and `{2j+2, 2j+3}` by `{2i, 2j+2}` and `{2i+1, 2j+3}`. Up to the relabelling of
the positions by the reflection, this composes `cycleStep` with the transpositions `(2i 2j+3)` and
`(2i+1 2j+2)`, so the number of orbits goes up by two, stays or goes down by two according to
whether `2i` and `2j+3` are in one orbit, `2i` and `2j+2` are, or neither (`numOrbits_srev_*`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The reflection of the positions `2i+1..2j+2` conjugates the black matching to the black matching
with the two cut edges exchanged. -/
theorem rv_blk_rv (i j : ℕ) (hij : i ≤ j) (x : ℕ) :
    rv (2 * i + 1) (2 * j + 2) (blk (rv (2 * i + 1) (2 * j + 2) x)) =
      blk (Equiv.swap (2 * i) (2 * j + 3) (Equiv.swap (2 * i + 1) (2 * j + 2) x)) := by
  simp only [rv, blk_eq, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- A reversal conjugates the gray matching by the reflection. -/
theorem gray_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
    {p : ℕ} (hp : p < 2 * n + 2) :
    gray n (srevBlock π i j) p =
      rv (2 * i + 1) (2 * j + 2) (gray n π (rv (2 * i + 1) (2 * j + 2) p)) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hr : rv (2 * i + 1) (2 * j + 2) p < 2 * n + 2 := rv_lt (by omega) hp
  unfold gray
  rw [img_srev h i j hij hj, pos_srev h i j hij hj (blk_lt hN (img_lt h hr))]

/-- The reflection is an involution of the positions. -/
theorem involOn_rv (i j n : ℕ) (hj : j < n) : InvolOn (2 * n + 2) (rv (2 * i + 1) (2 * j + 2)) :=
  ⟨fun _ hx => rv_lt (by omega) hx, fun x _ => rv_rv _ _ x⟩

/-- Relabelling the positions by the reflection, the step after a reversal is the step before,
composed with the two transpositions of the cut black edges. -/
theorem conj_cycleStep_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) {x : ℕ} (hx : x < 2 * n + 2) :
    conj (cycleStep n (srevBlock π i j)) (rv (2 * i + 1) (2 * j + 2)) x =
      swp (swp (gray n π ∘ blk) (2 * i) (2 * j + 3)) (blk (2 * i)) (blk (2 * j + 3)) x := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hρ := involOn_rv i j n hj
  have hrx : rv (2 * i + 1) (2 * j + 2) x < 2 * n + 2 := hρ.lt _ hx
  have hbx : blk (rv (2 * i + 1) (2 * j + 2) x) < 2 * n + 2 := blk_lt hN hrx
  have e1 : blk (2 * i) = 2 * i + 1 := by rw [blk_eq]; split_ifs <;> omega
  have e2 : blk (2 * j + 3) = 2 * j + 2 := by rw [blk_eq]; split_ifs <;> omega
  simp only [conj, cycleStep_eq, Function.comp_apply, swp]
  rw [e1, e2, ← rv_blk_rv i j hij x, gray_srev h i j hij hj hbx, rv_rv]

/-- The number of orbits after a reversal is that of the product of the step with the two
transpositions of the cut black edges. -/
theorem numOrbits_srev_eq {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) :
    numOrbits n (srevBlock π i j) =
      nc (swp (swp (gray n π ∘ blk) (2 * i) (2 * j + 3)) (blk (2 * i)) (blk (2 * j + 3)))
        (2 * n + 2) := by
  have hv := srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hρ := involOn_rv i j n hj
  have hp := permOn_cycleStep hv
  unfold numOrbits
  rw [← nc_conj hp hρ]
  have hG := matching_gray h
  have hB := matching_blk hN
  have hu : 2 * i < 2 * n + 2 := by omega
  have hw : 2 * j + 3 < 2 * n + 2 := by omega
  have hq : PermOn (2 * n + 2) (swp (swp (gray n π ∘ blk) (2 * i) (2 * j + 3)) (blk (2 * i))
      (blk (2 * j + 3))) :=
    ((hG.permOn hB).swp hu hw).swp (hB.lt _ hu) (hB.lt _ hw)
  exact nc_congr hq (fun x hx => (conj_cycleStep_srev h i j hij hj hx).symm)

section Cases

variable {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
include h hij hj

/-- A reversal whose cut black edges lie on one cycle with the same direction (the positions `2i`
and `2j+3` in one orbit) splits that cycle in two. -/
theorem numOrbits_srev_of_reach (hr : 2 * j + 3 ∈ forwardOrbit (cycleStep n π) (2 * i)) :
    numOrbits n (srevBlock π i j) = numOrbits n π + 2 := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  rw [numOrbits_srev_eq h i j hij hj]
  exact nc_two_swp_of_reach (matching_gray h) (matching_blk hN) (by omega) (by omega)
    (by omega) hr

/-- A reversal whose cut black edges lie on one cycle with opposite directions (the positions `2i`
and `2j+2` in one orbit) keeps the number of cycles. -/
theorem numOrbits_srev_of_reach_blk (hr : 2 * j + 2 ∈ forwardOrbit (cycleStep n π) (2 * i)) :
    numOrbits n (srevBlock π i j) = numOrbits n π := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  rw [numOrbits_srev_eq h i j hij hj]
  have e2 : blk (2 * j + 3) = 2 * j + 2 := by rw [blk_eq]; split_ifs <;> omega
  exact nc_two_swp_of_reach_B (matching_gray h) (matching_blk hN) (by omega) (by omega)
    (by omega) (by rw [e2]; exact hr)

/-- A reversal whose cut black edges lie on different cycles merges them. -/
theorem numOrbits_srev_of_not_reach (hn : 2 * j + 3 ∉ forwardOrbit (cycleStep n π) (2 * i))
    (hnB : 2 * j + 2 ∉ forwardOrbit (cycleStep n π) (2 * i)) :
    numOrbits n π = numOrbits n (srevBlock π i j) + 2 := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  rw [numOrbits_srev_eq h i j hij hj]
  have e2 : blk (2 * j + 3) = 2 * j + 2 := by rw [blk_eq]; split_ifs <;> omega
  exact nc_two_swp_of_not_reach (matching_gray h) (matching_blk hN) (by omega) (by omega)
    (by omega) hn (by rw [e2]; exact hnB)

end Cases

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
