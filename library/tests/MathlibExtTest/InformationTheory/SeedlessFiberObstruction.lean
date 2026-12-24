/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SeedlessFiberObstruction
import Mathlib.Tactic

namespace SeedlessFiberObstructionTest
open InformationTheory.SeedlessFiberObstruction Finset

-- Size six, cap one quarter, and three outputs. The projection from two copies of each
-- symbol has exact worst-case event error one third.
example : ∀ p : Fin 2 × Fin 3 → ℝ, Capped 4 p → ∀ T : Finset (Fin 3),
    |event Prod.snd p T - T.card / 3| ≤ 1 / 3 := by
  have h := (projection (Y := Fin 3) (q := 2) (h := 2) (by decide) (by decide) (by decide)).2
  norm_num at h ⊢; simpa using h

-- With fiber sizes 3, 2 and 1 instead, a single output symbol can carry probability 3/4,
-- already more than 1/3 above its uniform mass. The maximizing input set has four points.
private def unbalanced (x : Fin 6) : Fin 3 := if x < 3 then 0 else if x < 5 then 1 else 2
example : ∃ A : Finset (Fin 6), A.card = 4 ∧
    event unbalanced (fun x ↦ if x ∈ A then 1 / 4 else 0) {0} - 1 / 3 = 5 / 12 := by
  obtain ⟨A,hA,_,h⟩ := (event_capacity unbalanced {0} (K := 4) (by decide) (by decide)).2
  have sz : (univ.filter fun x ↦ unbalanced x ∈ ({0} : Finset (Fin 3))).card = 3 := by decide
  refine ⟨A,hA,?_⟩; rw [sz] at h; norm_num at h; rw [h]; norm_num

-- A nonlinear predicate on three bits has a four-element monochromatic support too.
example (f : (Fin 3 → Bool) → Bool) : ∃ b, ∃ A : Finset (Fin 3 → Bool),
    A.card = 4 ∧ ∀ x ∈ A, f x = b := forced_bit 2 f

end SeedlessFiberObstructionTest
