/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Free soluble groups

The free soluble group `F_r / F_r^{(l)}` of finite rank `r` and derived length at most `l`, shared
by the Kourovka Notebook statements on free soluble groups (Problems 1.89, 2.16, 2.19 and 5.49 in
`WantedExt/GroupTheory`). It keeps the namespace of the Problem 1.89 module, where it was first
stated.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 1.89 (A. L. Shmel'kin). UnsolvedMath
record UM-00700078 (`KOU-1.89`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted

/-- The free soluble group `F_r / F_r^{(l)}` of rank `r` and derived length at most `l`. -/
abbrev FreeSolubleGroup (r l : ℕ) : Type :=
  FreeGroup (Fin r) ⧸ Subgroup.derivedSeries (FreeGroup (Fin r)) l

end MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
