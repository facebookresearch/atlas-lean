/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleRamseyMinimal.Minimality

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

example : ∃ n G, IsRamseyMinimal n G 2 ∧ HasMinDegree n G (sRamsey 2) :=
  sRamsey_spec (by decide)

-- For one color a single edge suffices as the pattern under the apex.
private def edge : TriangleRamseyMinimal.Pattern Bool (Fin 1) where
  edge a b _ := a ≠ b
  symm h := Ne.symm h
  unique _ _ := Subsingleton.elim _ _
  avoid := by
    intro x y z c h g f
    cases x <;> cases y <;> cases z <;> simp_all

example : sRamsey 1 ≤ 2 := by
  have h := sRamsey_le_of_pattern (by decide) edge
    (fun c ↦ ⟨true, false, (by decide : true ≠ false), Subsingleton.elim _ _⟩)
  simpa using h

example : ¬ IsTriangleRamsey 0 ⊤ 1 := by
  intro h
  obtain ⟨x, _⟩ := h (fun _ _ ↦ 0) (fun _ _ ↦ rfl)
  exact Fin.elim0 x

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
