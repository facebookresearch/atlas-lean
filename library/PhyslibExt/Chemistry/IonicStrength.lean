/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Chemistry.SolutionComposition
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Ionic strength -/

@[expose] public section

open scoped BigOperators

namespace Chemistry.SolutionComposition

/-- The ionic strength of a solution on the molality and amount-concentration bases, in that
order. For a finite family of species with amounts `n i` (mol) and integer charge numbers
`z i`, the two components are half the sums of `molality (n i) mSolvent * (z i)²` and
`molarity (n i) V * (z i)²`, respectively. Neutral species have `z i = 0` and contribute
nothing; both sums are zero for an empty family.

The physical inputs have `n i ≥ 0`, solvent mass `mSolvent > 0` in kg, and solution volume
`V > 0` in m³ or litres. The outputs are in mol/kg and mol per chosen volume unit. The
definition is total: if a denominator is zero, the corresponding component is zero.

Source: [E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry*
(3rd ed., §2.13, p. 70, note 2) (not read; unverified)][cohen2007greenbook]. -/
noncomputable def ionicStrength {ι : Type*} [Fintype ι] (n : ι → ℝ) (z : ι → ℤ)
    (mSolvent V : ℝ) : ℝ × ℝ :=
  (1 / 2 * ∑ i, molality (n i) mSolvent * (z i : ℝ) ^ 2,
   1 / 2 * ∑ i, molarity (n i) V * (z i : ℝ) ^ 2)

end Chemistry.SolutionComposition
