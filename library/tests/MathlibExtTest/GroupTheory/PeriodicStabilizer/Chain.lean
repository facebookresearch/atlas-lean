/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Chain

/-! In a constant chain of identity maps all the stage embeddings agree. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example (G : Type) [Group G] :
    ∃ (Q : Type) (_ : Group Q) (e : ℕ → G →* Q),
      Function.Injective (e 0) ∧ ∀ n x, e n x = e 0 x := by
  obtain ⟨Q, _, e, inj, eq, _⟩ :=
    chain_union (fun _ => G) (fun _ => MonoidHom.id G) (fun _ => Function.injective_id)
  refine ⟨Q, _, e, inj 0, ?_⟩
  intro n x
  induction n with
  | zero => rfl
  | succ n ih => exact (eq n x).trans ih
