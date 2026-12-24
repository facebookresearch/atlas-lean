/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.NRoundGame

/-!
# Tests for the n-round game between two pointed epistemic models

The models are a chain `0 → 1 → 2` and a chain `0 → 1` for one agent, with no atom true anywhere.
From the two first worlds, player II wins the one-round game, but player I wins the two-round game:
I steps to `1` and then to `2` in the longer chain, and the second step has no reply.
-/

open Cslib.Epistemic Cslib.Epistemic.NRoundGame

namespace NRoundGameTest

-- A chain of three worlds for one agent, with no atom true.
private def chain3 : Model (Fin 3) Unit Unit :=
  ⟨fun _ a b ↦ b.val = a.val + 1, fun _ _ ↦ False, ⟨0⟩⟩

-- A chain of two worlds for one agent, with no atom true.
private def chain2 : Model (Fin 2) Unit Unit :=
  ⟨fun _ a b ↦ b.val = a.val + 1, fun _ _ ↦ False, ⟨0⟩⟩

-- Player II wins the one-round game: every move has a reply, and no atom separates the worlds.
example : IIWins chain3 chain2 1 0 0 := by
  refine ⟨fun _ => Iff.rfl, fun _ => ⟨fun _ _ => ⟨1, rfl, fun _ => Iff.rfl⟩,
    fun _ _ => ⟨1, rfl, fun _ => Iff.rfl⟩⟩,
    fun _ => ⟨fun _ _ => ⟨0, .refl, fun _ => Iff.rfl⟩, fun _ _ => ⟨0, .refl, fun _ => Iff.rfl⟩⟩⟩

-- Player I wins the two-round game: after the reply to the step `0 → 1`, the step `1 → 2` of the
-- longer chain has no reply in the shorter one.
example : ¬ IIWins chain3 chain2 2 0 0 := by
  rintro ⟨-, hk, -⟩
  obtain ⟨v, hv, -, hk', -⟩ := (hk ()).1 1 rfl
  obtain ⟨u, hu, -⟩ := (hk' ()).1 2 rfl
  have h1 : v.val = 1 := hv
  have h2 : u.val = v.val + 1 := hu
  omega

end NRoundGameTest
