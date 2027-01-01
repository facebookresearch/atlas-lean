/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Conditional

public section

/-!
# Tests for conditional Kolmogorov complexity

The nowhere-defined conditional decompressor gives every string infinite complexity under every
condition, and the decompressor that outputs its description gives every string its length as
complexity. Optimality unfolds to partial recursiveness and the additive bound. The tests use only
the public unfolding lemmas.
-/

set_option autoImplicit false

open Cslib.Kolmogorov

namespace CSLibExtTest.Computability.Kolmogorov.Conditional

/-- The nowhere-defined decompressor describes no string. -/
example (x y : List Bool) : KGiven (fun _ _ ↦ Part.none) x y = ⊤ := by
  refine (KGiven_eq _ x y).trans ?_
  simp

/-- When the decompressor outputs its description, the shortest description of `x` is `x`. -/
example (x y : List Bool) : KGiven (fun p _ ↦ Part.some p) x y = x.length := by
  refine (KGiven_eq _ x y).trans (le_antisymm (iInf₂_le x (by simp)) (le_iInf₂ fun p hp ↦ ?_))
  simp only [Part.mem_some_iff] at hp
  simp [hp]

/-- An optimal conditional decompressor is partial recursive. -/
example (V : List Bool → List Bool →. List Bool) (hV : IsOptimalConditional V) : Partrec₂ V :=
  ((isOptimalConditional_iff V).1 hV).1

end CSLibExtTest.Computability.Kolmogorov.Conditional
