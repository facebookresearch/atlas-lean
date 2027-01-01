/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ResidueCountsForThePellFormOfFiveAtNormSix

open MetaMathlibExt

example : Nat.card {z : ZMod 25 × ZMod 25 // z.1 ^ 2 - 5 * z.2 ^ 2 = 6} = 50 := by
  refine (residue_counts_pell_form_five_norm_six 25 (by decide)).1.trans ?_
  decide +kernel

example (z : ZMod 18 × ZMod 18) : z.1 ^ 2 - 5 * z.2 ^ 2 ≠ 6 := by
  intro h
  have hex := (residue_counts_pell_form_five_norm_six 18 (by decide)).2.mp ⟨⟨z, h⟩⟩
  exact hex.2 (by decide)
