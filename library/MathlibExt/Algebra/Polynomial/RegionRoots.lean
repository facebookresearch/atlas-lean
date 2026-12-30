/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

/-! # The root multiset in a region of the complex plane -/

open Polynomial

namespace RegionRoots

open Classical in
/-- The multiset of roots of `p` in `U`. Applying `Multiset.filter` to `Polynomial.roots`
keeps every occurrence whose value belongs to `U` and removes every other occurrence.

Source: [Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, *A near-optimal subdivision
algorithm for complex root isolation based on the Pellet test and Newton iteration* (author copy,
equation (1) and root indexing with repetitions, p. 4, §2, p. 11, and Corollary 1,
p. 13)][becker2018pelletauthor] (not read; unverified).

Source: [Ruben Becker, Michael Sagraloff, Vikram Sharma and Chee Yap, *A near-optimal subdivision
algorithm for complex root isolation based on the Pellet test and Newton iteration*
(Journal of Symbolic Computation 86 (2018), 51–96)][becker2018pellet] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/Data/Multiset/Filter.lean, Multiset.filter, lines 43–44, and Multiset.count_filter,
lines 315–319)][mathlib-v4-36-0]. -/
@[expose] public noncomputable def inside (p : ℂ[X]) (U : Set ℂ) : Multiset ℂ :=
  p.roots.filter (· ∈ U)

open Classical in
/-- For a complex polynomial of degree at least two with `1 / 4 < ‖p.leadingCoeff‖ ≤ 1`,
the multiset of roots in `U` is uniquely determined by full root multiplicity in `U` and zero
multiplicity outside `U`. The empty region gives the empty multiset, and adding the roots in
the complement recovers all roots. The proof does not use the degree or coefficient bounds.

These assertions follow from `Multiset.count_filter`, `Polynomial.count_roots`, `Multiset.ext`,
`Multiset.filter_eq_nil` and `Multiset.filter_add_not`. -/
public theorem rules (p : ℂ[X]) (_hd : 2 ≤ p.natDegree) (_lo : 1 / 4 < ‖p.leadingCoeff‖)
    (_hi : ‖p.leadingCoeff‖ ≤ 1) (U : Set ℂ) :
    (∀ z, (inside p U).count z = if z ∈ U then p.rootMultiplicity z else 0) ∧
    (∀ T : Multiset ℂ, T = inside p U ↔ ∀ z,
      (z ∈ U → T.count z = p.rootMultiplicity z) ∧ (z ∉ U → T.count z = 0)) ∧
    inside p ∅ = 0 ∧ inside p U + inside p Uᶜ = p.roots := by
  have counts (z : ℂ) : (inside p U).count z = if z ∈ U then p.rootMultiplicity z else 0 := by
    rw [inside, Multiset.count_filter, Polynomial.count_roots]
  refine ⟨counts, ?_, ?_, ?_⟩
  · intro T
    rw [Multiset.ext]
    apply forall_congr'
    intro z
    rw [counts]
    by_cases hz : z ∈ U <;> simp [hz]
  · simp [inside]
  · unfold inside
    convert Multiset.filter_add_not (· ∈ U) p.roots using 1
    congr 2

end RegionRoots
