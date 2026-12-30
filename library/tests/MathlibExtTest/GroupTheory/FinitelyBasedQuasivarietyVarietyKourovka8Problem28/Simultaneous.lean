/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Simultaneous

open MathlibExt.GroupTheory.QuasivarietyTests

example (ρ : Assignment) : ∃ ψ : Word →* (Test → Point),
    ∀ f, (MonoidHom.id Point).comp ((Pi.evalMonoidHom (fun _ : Test => Point) f).comp ψ) = ρ :=
  liftTogether (fun _ => Point) (fun _ => .id _) (fun _ => id) (fun _ _ => rfl) ρ

example (u a s : Word) : ∃ n : ℕ, ∀ q : ℕ, q.Prime → n < q →
    ∀ ρ, Pass (cycleTest q) ρ u a s (s * s^2) :=
  (propagate u a s s (fun _ _ _ => rfl)).2
