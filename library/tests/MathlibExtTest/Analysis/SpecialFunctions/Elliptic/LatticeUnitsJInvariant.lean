/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnitsJInvariant

@[expose] public section

open Complex
open scoped Pointwise Real

namespace MathlibExtTest.Analysis.SpecialFunctions.Elliptic.LatticeUnitsJInvariant

open PeriodPair

-- The `j`-invariants of the square and hexagonal lattices.
example : square.jInvariant = 1728 ∧ hexagonal.jInvariant = 0 :=
  ⟨jInvariant_square, jInvariant_hexagonal⟩

example (L : PeriodPair) (h : L.jInvariant = 1728) (c : ℂ) (hc : c ^ 4 = 1) :
    c • (L.lattice : Set ℂ) = L.lattice :=
  smul_lattice_eq_of_isHomothetic_square (isHomothetic_square_iff_jInvariant_eq.mpr h) hc

-- On a lattice that is neither square nor hexagonal, the multipliers are `±1`.
example (L : PeriodPair) (h₀ : L.jInvariant ≠ 0) (h₁ : L.jInvariant ≠ 1728) (c : ℂ) :
    c • (L.lattice : Set ℂ) = L.lattice ↔ c = 1 ∨ c = -1 :=
  smul_lattice_eq_self_iff_of_not_isHomothetic
    (fun h => h₁ (isHomothetic_square_iff_jInvariant_eq.mp h))
    (fun h => h₀ (isHomothetic_hexagonal_iff_jInvariant_eq.mp h))

end MathlibExtTest.Analysis.SpecialFunctions.Elliptic.LatticeUnitsJInvariant
