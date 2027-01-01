/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCCircumscriptionTiling

/-!
# Tests for the ALC tiling TBox and its circumscription pattern

The TBox has seven inclusions, the fifth being `¬N ⊑ D`, every tile concept name is minimized
while `B` is not, no name is fixed, `B` varies, and no minimized name has priority over another.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC Cslib.Logic.Modal.ALC.Circumscription

namespace ALCCircumscriptionTilingTest

universe u

variable {T : Type u}

-- The TBox consists of seven inclusions.
example [Fintype T] (H V : Set (T × T)) : (tilingTBox T H V).length = 7 := by
  rw [tilingTBox_eq]
  rfl

-- The fifth inclusion is `¬N ⊑ D`.
example [Fintype T] (H V : Set (T × T)) :
    (tilingTBox T H V)[4]? =
      some ⟨(Proposition.atom TilingConceptName.n).not, Proposition.atom TilingConceptName.d⟩ := by
  rw [tilingTBox_eq]
  rfl

-- Every tile concept name is minimized.
example (t : T) : Sum.inl (TilingConceptName.tile t) ∈ (tilingPattern T).minimized := by
  rw [tilingPattern_minimized]
  exact Or.inr ⟨t, rfl⟩

-- The varying concept name `B` is not minimized.
example : Sum.inl TilingConceptName.b ∉ (tilingPattern T).minimized := by
  rw [tilingPattern_minimized]
  rintro (h | ⟨t, h⟩) <;> simp_all

-- No name is fixed, and `B` varies.
example : (tilingPattern T).fixed = ∅ := tilingPattern_fixed T

example : Sum.inl TilingConceptName.b ∈ (tilingPattern T).varying := by
  rw [tilingPattern_varying]
  exact Or.inl rfl

-- The pattern is parallel: no minimized name has priority over another.
example (p q : PredicateName (TilingConceptName T) TilingRole) :
    ¬ higherPriority (tilingPattern T) q p :=
  not_higherPriority_tilingPattern T p q

end ALCCircumscriptionTilingTest
