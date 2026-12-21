/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ProjectiveConicCount

open scoped LinearAlgebra.Projectivization

-- The count in particular gives a projective rational point, not just the zero affine vector.
example {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Invertible (2 : F)] (Q : QuadraticForm F V)
    (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft) (h₃ : Module.finrank F V = 3) :
    ∃ p : ℙ F V, Q p.rep = 0 := by
  have h := FiniteField.card_smooth_projective_conic Q hQ h₃
  have hp : 0 < Nat.card {p : ℙ F V // Q p.rep = 0} := by omega
  obtain ⟨p, hp⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨p,hp⟩
