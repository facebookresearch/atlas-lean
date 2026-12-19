/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Filter

@[expose] public section

namespace MathlibExt.Analysis.RootsContinuityWanted

open Classical in
/-- Roots of a complex polynomial of degree `n ≥ 1` depend continuously on its coefficients:
for every positive radius `ε` at most half the distance between any two distinct roots, there
is a positive coefficient tolerance `δ` such that every degree-`n` polynomial whose coefficients
of indices `0, …, n` differ by less than `δ` has exactly the original root's multiplicity in
each open disc of radius `ε` about a root of the original polynomial.

The roots are quantified directly through `f.roots`, and their multiplicities are given by
`Polynomial.rootMultiplicity`. The pairwise separation condition is vacuous when there is only
one distinct root. Filtering the multiset `g.roots` preserves multiplicities.

Source: M. B. Nathanson and D. A. Ross, *Continuity of the roots of a polynomial*,
Comm. Algebra 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6 as numbered in
arXiv:2206.13013v3, https://doi.org/10.1080/00927872.2023.2301540. -/
public theorem_wanted exists_pos_delta_roots_disc_card
    (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → ε ≤ ‖z - w‖ / 2) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : Polynomial ℂ, g.natDegree = n →
        (∀ i : ℕ, i ≤ n → ‖g.coeff i - f.coeff i‖ < δ) →
        ∀ z ∈ f.roots,
          (g.roots.filter fun w => ‖w - z‖ < ε).card = Polynomial.rootMultiplicity z f

end MathlibExt.Analysis.RootsContinuityWanted
