/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.Consequences
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Verifier
import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceFiniteNpComplete

/-!
# Tests for the NP-completeness of the double distance at finite cutoffs

At cutoff `k = 8`, the language accepts one circular and one linear pair of genomes with bound two
on twice the distance, and rejects both with bound one. The theorem gives reductions between any two
layouts and any two cutoffs `k ≥ 8`, and from the unbounded cutoff.
-/

namespace DomainsTest.Biology.ComputationalBiology.SigmaKDoubleDistanceFiniteNpComplete

open Cslib.Bioinformatics.SigmaKDoubleDistance
open Cslib.Complexity (P NP NPComplete PolyManyOneRed)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

/-- One family on a circular chromosome. Its two copies are joined head to head and tail to tail. -/
def ring : InstanceData := ([true], [(0, 1)], [(0, 2), (1, 3)])

/-- One family on a linear chromosome. In the duplicated genome its two copies are joined head to
head. -/
def rod : InstanceData := ([true], [], [(1, 3)])

/-- On a well-formed instance the language asks only for a cheap enough resolution. -/
theorem mem_language_iff {layout : Layout} {i : InstanceData} (h : WellFormed layout i)
    (r bound : ℕ) : language layout (.finite r) (bitEncode (i, bound)) = true ↔
      ∃ choose, resolutionCost (.finite r) i choose ≤ (bound : ℤ) := by
  simp only [language, bitDecode_bitEncode, decide_eq_true_eq, h, true_and]

theorem ring_wellFormed : WellFormed .circular ring :=
  Internal.wellFormed_of_wellFormedB (ρ₁ := []) (ρ₂ := []) (by decide)

theorem rod_wellFormed : WellFormed .linear rod :=
  Internal.wellFormed_of_wellFormedB (ρ₁ := [0, 0]) (ρ₂ := [0, 1, 0, 1]) (by decide)

/-- If a well-formed instance with one family has a resolution of cost at most `b` at cutoff
`k = 8`, then some of its singular adjacencies and some four labels at most `4` pass the check
`costB`. -/
theorem exists_labels {layout : Layout} {es d : List (ℕ × ℕ)}
    (hw : WellFormed layout ([true], es, d)) {b : ℕ}
    (h : ∃ choose, resolutionCost (.finite 3) ([true], es, d) choose ≤ (b : ℤ)) :
    ∃ S ∈ es.sublists, ∃ u v x y : Fin 5,
      Internal.costB 3 ([true], es, d) b S [u.val, v.val, x.val, y.val] = true := by
  obtain ⟨S, L, hS, ⟨hL, hb⟩, hc⟩ := Internal.exists_costB hw h
  refine ⟨S, List.mem_sublists.mpr hS, ?_⟩
  match L, hL with
  | [u, v, x, y], _ =>
    simp only [List.length_singleton, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb
    exact ⟨⟨u, by omega⟩, ⟨v, by omega⟩, ⟨x, by omega⟩, ⟨y, by omega⟩, hc⟩

-- The circular pair is accepted with bound two and rejected with bound one.
example : language .circular (.finite 3) (bitEncode (ring, 2)) = true ∧
    language .circular (.finite 3) (bitEncode (ring, 1)) = false := by
  refine ⟨(mem_language_iff ring_wellFormed 3 2).mpr
    (Internal.cost_of_costB ring_wellFormed (S := []) (L := [0, 0, 0, 0]) (by decide)), ?_⟩
  rw [← Bool.not_eq_true, mem_language_iff ring_wellFormed]
  exact fun h => absurd (exists_labels ring_wellFormed h) (by decide)

-- The linear pair is accepted with bound two and rejected with bound one.
example : language .linear (.finite 3) (bitEncode (rod, 2)) = true ∧
    language .linear (.finite 3) (bitEncode (rod, 1)) = false := by
  refine ⟨(mem_language_iff rod_wellFormed 3 2).mpr
    (Internal.cost_of_costB rod_wellFormed (S := []) (L := [0, 1, 2, 1]) (by decide)), ?_⟩
  rw [← Bool.not_eq_true, mem_language_iff rod_wellFormed]
  exact fun h => absurd (exists_labels rod_wellFormed h) (by decide)

-- For cutoffs `k ≥ 8`, the problems reduce to each other, whatever the layouts.
example (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) (layout layout' : Layout) :
    PolyManyOneRed (language layout (.finite r)) (language layout' (.finite s)) :=
  (finite_large_npComplete s hs layout').2 _ (finite_large_npComplete r hr layout).1

example (layout : Layout) :
    PolyManyOneRed (language layout .unbounded) (language layout (.finite 3)) :=
  (finite_large_npComplete 3 le_rfl layout).2 _ (unbounded_npComplete layout).1

-- A polynomial-time algorithm for one of these problems would put NP inside P.
example (r : ℕ) (hr : 3 ≤ r) (layout : Layout) (h : language layout (.finite r) ∈ P) : NP ⊆ P :=
  Cslib.Complexity.NPHard.NP_subset_P (finite_large_npComplete r hr layout).2 h

end DomainsTest.Biology.ComputationalBiology.SigmaKDoubleDistanceFiniteNpComplete
