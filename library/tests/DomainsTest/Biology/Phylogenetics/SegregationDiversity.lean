/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FairProportionShapley
import Domains.Biology.Phylogenetics.SegregationDiversity
import Mathlib.Tactic.Ring

/-! # Tests for segregating sites -/

namespace Domains.Biology.Phylogenetics.SegregationDiversity

open Domains.Biology.Phylogenetics.FairProportionShapley

/-- On three taxa, the patterns that segregate over `{0, 1}` are those that separate `0` from
`1`. -/
example : segregatingPatterns ({0, 1} : Finset (Fin 3)) = {{0}, {1}, {0, 2}, {1, 2}} := by
  decide

/-- Among three taxa, no pattern segregates over the single taxon `2`. -/
example (p : Finset (Fin 3) → ℝ) : segregationWeight p {2} = 0 := by
  have h : segregatingPatterns ({2} : Finset (Fin 3)) = ∅ := by decide
  simp [segregationWeight, h]

/-- Among three taxa, the symmetrized weights of the pattern `{0}` and of its complement `{1, 2}`
are equal. -/
example (p : Finset (Fin 3) → ℝ) : symmetrizedWeight p {0} = symmetrizedWeight p {1, 2} := by
  have h : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
  have h' : ({1, 2}ᶜ : Finset (Fin 3)) = {0} := by decide
  simp only [symmetrizedWeight, h, h']
  ring

/-- On three taxa, the segregation weight `s₀₁₂` of all three taxa is half the sum of the
segregation weights of the three pairs. -/
example (p : Finset (Fin 3) → ℝ) :
    segregationWeight p Finset.univ =
      (segregationWeight p {0, 1} + segregationWeight p {0, 2} +
        segregationWeight p {1, 2}) / 2 := by
  have h : segregatingPatterns (Finset.univ : Finset (Fin 3)) =
      {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by decide
  have h₀₁ : segregatingPatterns ({0, 1} : Finset (Fin 3)) = {{0}, {1}, {0, 2}, {1, 2}} := by
    decide
  have h₀₂ : segregatingPatterns ({0, 2} : Finset (Fin 3)) = {{0}, {2}, {0, 1}, {1, 2}} := by
    decide
  have h₁₂ : segregatingPatterns ({1, 2} : Finset (Fin 3)) = {{1}, {2}, {0, 1}, {0, 2}} := by
    decide
  simp only [segregationWeight, h, h₀₁, h₀₂, h₁₂]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- For the split weights of a star tree on the leaves `0`, `1` and `2` with branch lengths `a`, `b`
and `c`, the split diversity of the leaves `0` and `1`, the segregation weight of the halved split
weights, is the length `a + b` of the path between them. -/
example (a b c : ℝ) :
    segregationWeight (splitEqualShare fun S : Sym2 (Finset (Fin 3)) =>
        if S = s({0}, {1, 2}) then a else if S = s({1}, {0, 2}) then b
        else if S = s({2}, {0, 1}) then c else 0) {0, 1} = a + b := by
  have h : segregatingPatterns ({0, 1} : Finset (Fin 3)) = {{0}, {1}, {0, 2}, {1, 2}} := by
    decide
  rw [segregationWeight, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h₀ : (s({0}, {0}ᶜ) : Sym2 (Finset (Fin 3))) = s({0}, {1, 2}) := by decide
  have h₁ : (s({1}, {1}ᶜ) : Sym2 (Finset (Fin 3))) = s({1}, {0, 2}) := by decide
  have h₀₂ : (s({0, 2}, {0, 2}ᶜ) : Sym2 (Finset (Fin 3))) = s({1}, {0, 2}) := by decide
  have h₁₂ : (s({1, 2}, {1, 2}ᶜ) : Sym2 (Finset (Fin 3))) = s({0}, {1, 2}) := by decide
  have hne : (s({1}, {0, 2}) : Sym2 (Finset (Fin 3))) ≠ s({0}, {1, 2}) := by decide
  simp only [splitEqualShare, LinearMap.coe_mk, AddHom.coe_mk, h₀, h₁, h₀₂, h₁₂, hne, ↓reduceIte]
  ring

end Domains.Biology.Phylogenetics.SegregationDiversity
