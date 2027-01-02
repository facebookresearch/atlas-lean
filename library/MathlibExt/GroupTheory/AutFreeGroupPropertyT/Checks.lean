/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Blocks

/-!
# Checks of the tables

The kernel evaluates the checks of the tables of double cosets and of the products of the middle
factors.
-/

public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

set_option maxRecDepth 100000

/-- The check `chkPerm` succeeds for the pair types `0` to `6`. -/
theorem chkPerm_ok : allB chkPerm 7 = true := by decide +kernel

/-- The check `chkMul` succeeds for the pair types `0` to `5`. -/
theorem chkMul_ok : allB chkMul 6 = true := by decide +kernel

/-- The check `chkRed` succeeds for the pair types `0` to `5`. -/
theorem chkRed_ok : allB chkRed 6 = true := by decide +kernel

/-- The check `chkKlein` of the products in the Klein four-group succeeds. -/
theorem chkKlein_ok : chkKlein = true := by decide +kernel

/-- The check `chkLetters` of the letters on which the points act succeeds. -/
theorem chkLetters_ok : chkLetters = true := by decide +kernel

/-- The check `chkTarget` of the tables of the transvections and their products succeeds. -/
theorem chkTarget_ok : chkTarget = true := by decide +kernel

/-- The check `chkTable` succeeds for the tables of the pair types `0`, `1` and `2`. -/
theorem chkTable_ok₀ : allB chkTable 3 = true := by decide +kernel

/-- The check `chkTable` succeeds for the table of the pair type `3`. -/
theorem chkTable_ok₃ : chkTable 3 = true := by decide +kernel

/-- The check `chkTable` succeeds for the table of the pair type `4`. -/
theorem chkTable_ok₄ : chkTable 4 = true := by decide +kernel

/-- The check `chkTable` succeeds for the table of the pair type `5`. -/
theorem chkTable_ok₅ : chkTable 5 = true := by decide +kernel

/-- The check `chkTable` succeeds for the table of the pair type `6`. -/
theorem chkTable_ok₆ : chkTable 6 = true := by decide +kernel

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
