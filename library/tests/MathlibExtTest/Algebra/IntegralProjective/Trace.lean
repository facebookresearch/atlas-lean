/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.IntegralProjective.Trace

open IntegralProjective

example {G P : Type} [Group G] [Finite G] [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
    [h : Module.Projective (MonoidAlgebra ℤ G) P] (hn : ¬Module.Finite (MonoidAlgebra ℤ G) P) :
    ∃ I : Ideal (MonoidAlgebra ℤ G), I.IsTwoSided ∧ I ≠ ⊥ ∧ I * I = I := by
  obtain ⟨s, hs⟩ := h.out
  obtain ⟨F, hF⟩ := exists_stable_tail s hs
  obtain ⟨H, hH, he⟩ := exists_tail_mul_eq s hs F
  rw [hF H hH] at he
  exact ⟨tail s F, inferInstance, tail_ne_bot s hs hn F, he⟩
