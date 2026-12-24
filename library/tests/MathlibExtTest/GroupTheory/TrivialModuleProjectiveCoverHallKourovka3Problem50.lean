/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TrivialModuleProjectiveCoverHallKourovka3Problem50

open MathlibExt.GroupTheory.TrivialModuleProjectiveCoverHallKourovka3Problem50Wanted

example :
    ∃ (p α m : ℕ) (G : Type) (groupG : Group G) (_ : Finite G)
      (k : Type) (fieldK : Field k),
      letI := groupG
      letI := fieldK
      ∃ (_ : IsAlgClosed k) (_ : CharP k p),
        p.Prime ∧ Nat.card G = p ^ α * m ∧ Nat.Coprime p m ∧
        (∃ e : MonoidAlgebra k G, e ≠ 0 ∧ IsIdempotentElem e ∧
          (∀ f : MonoidAlgebra k G, IsIdempotentElem f → f * e = f → e * f = f →
            (f = 0 ↔ MonoidAlgebra.lift k k G 1 f = 0) ∧
            (f = e ↔ MonoidAlgebra.lift k k G 1 f = 1)) ∧
          MonoidAlgebra.lift k k G 1 e = 1 ∧
          Module.finrank k (LinearMap.range (LinearMap.mulRight k e)) = p ^ α) ∧
        ∀ H : Subgroup G, Nat.card H ≠ m := by
  classical
  have h := projectiveCoverDimensionImpliesHall_refuted
  unfold projectiveCoverDimensionImpliesHall at h
  push Not at h
  obtain ⟨p, α, m, G, groupG, finiteG, k, fieldK, alg, ch, hp, hg, hm, ⟨e, he, hprim, hε, hd⟩,
    hHall⟩ := h
  let := groupG
  let := fieldK
  have hne : e ≠ 0 := fun hz ↦ by simp [hz] at hε
  refine ⟨p, α, m, G, groupG, finiteG, k, fieldK, alg, ch, hp, hg, hm,
    ⟨e, hne, he, ?_, hε, hd⟩, hHall⟩
  intro f hf hfe hef
  rcases hprim f hf hfe hef with rfl | rfl
  · simp [Ne.symm hne]
  · simp [hne, hε]
