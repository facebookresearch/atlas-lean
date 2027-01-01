/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # The standard orientable surface relator -/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorSurfaceGroupKourovka20Problem22Wanted

/-- **Orientable surface relator.** For $g \ge 0$, the orientable surface relator of genus $g$ is
the element $[a_1, b_1] [a_2, b_2] \cdots [a_g, b_g]$ of the free group on the $2g$ generators
$a_1, \dots, a_g, b_1, \dots, b_g$, where $[a, b] = a b a^{-1} b^{-1}$; for $g = 0$ it is the
identity. -/
def orientableSurfaceRelator (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.ofFn fun i : Fin g => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod

end MathlibExt.GroupTheory.OneRelatorSurfaceGroupKourovka20Problem22Wanted
