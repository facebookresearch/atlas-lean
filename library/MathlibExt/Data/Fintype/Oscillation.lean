/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Oscillation of a real function on a finite type

`Fintype.oscillation f` is the largest value of `f` minus its smallest value.
-/

@[expose] public section

namespace Fintype

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Oscillation of a function on a nonempty finite type.** The largest value of `f` minus its
smallest value. -/
noncomputable def oscillation (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f

end Fintype
