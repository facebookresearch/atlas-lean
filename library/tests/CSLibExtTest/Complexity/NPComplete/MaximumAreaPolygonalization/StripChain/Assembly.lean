/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Assembly
import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.GapEstimates.Charges

/-!
# The chain on a board with two terminals and one edge
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization Layout Layout.StripChain

open Boundary GapEstimates

private def site : Bool → Site
  | false => ⟨(0, 0), (1, 0), .terminal⟩
  | true => ⟨(1, 0), (0, 0), .terminal⟩

private def drawing (m : ℕ) : Drawing := ⟨m, site false, [site true]⟩

private theorem board (m : ℕ) (hm : 1000 ≤ m) :
    Board (drawing m) site (· ≠ ·) false where
  large := hm
  count := by
    change 2 ≤ m ^ 3
    exact le_trans (by omega : 2 ≤ m) (le_self_pow₀ (by omega) (by decide))
  enumeration := ⟨[false, true], by simp, by intro i; cases i <;> simp, rfl⟩
  start := rfl
  origin := rfl
  terminal := rfl
  different := by intro i j; cases i <;> cases j <;> simp [site]
  bounded := by intro i; cases i <;> norm_num [Box, drawing, site] <;> omega
  cone := by intro i; cases i <;> norm_num [site]
  distinct := by intro i; cases i <;> simp [site, neighbors]
  listed := by
    intro i p hp
    cases i
    · exact ⟨true, (List.mem_singleton.mp hp).symm⟩
    · exact ⟨false, (List.mem_singleton.mp hp).symm⟩
  edges := by intro i j; cases i <;> cases j <;> simp [site, neighbors]
  symmetric := fun _ _ h => h.symm

example (m : ℕ) (hm : 1000 ≤ m) :
    let d := drawing m
    let start := (((0 : ℝ), (rise d : ℝ)), Anchors.B)
    ∃ ps, (rails ps).Perm (ordinary d) ∧ Strips start ps ∧ cost start ps ≤ (budget d : ℝ) := by
  have h := board m hm
  have hn := scale_ge hm
  have hs : ∀ i, ∀ p ∈ ports m (site i), Small m ⟨(site i).pos, p⟩ := by
    intro i p hp
    have ht : (site i).other = .terminal := by cases i <;> rfl
    simp only [ports, ht, List.mem_singleton] at hp
    subst p
    have hx : Box (m : ℤ) (site i).pos := by cases i <;> norm_num [Box, site]; omega
    have hw : Box (m : ℤ) (site i).wire := by cases i <;> norm_num [Box, site]; omega
    refine ⟨hx, ((coarse_bound hm hw).sub (coarse_bound hm hx)).mono (by omega), ?_, ?_⟩
    · norm_num [Box]
      positivity
    · norm_num
  refine assemble (j := true) (l := []) h (estimates m hm) hs ?_ ?_ (by simp)
    (List.isChain_pair.mpr (by decide)) (.refl _) rfl ?_
  · intro i j k l hij hkl hsep
    cases i <;> cases j <;> cases k <;> simp [Tiles.Separate] at hij hsep
  · intro i a c h'
    cases i <;> contradiction
  · intro i hi
    simp at hi
