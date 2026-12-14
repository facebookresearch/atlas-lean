/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Defs

/-!
# Terminal transition systems

A terminal transition system is Plotkin's basic structure for operational semantics: a set of
configurations, an unlabelled transition relation on it, and a set of terminal configurations
from which there is no transition. Configurations range over an arbitrary type.

Source: [Plotkin, *A structural approach to operational semantics* (§1.2, Definitions 1
and 2)][plotkin2004structural].
-/

@[expose] public section

namespace Cslib

/-- **Terminal transition system.** A set `Γ` of configurations, a transition relation `step`
on `Γ`, and a set `terminal` of configurations from which there is no transition: if `γ` is
terminal, then `step γ γ'` holds for no `γ'`. Configurations range over an arbitrary type, and
the transition relation need not be deterministic.

Source: [Plotkin, *A structural approach to operational semantics* (§1.2, Definitions 1
and 2)][plotkin2004structural]. -/
structure TerminalTransitionSystem (Γ : Type*) where
  /-- The transition relation on configurations. -/
  step : Γ → Γ → Prop
  /-- The terminal configurations. -/
  terminal : Set Γ
  /-- There is no transition from a terminal configuration. -/
  no_step_of_terminal : ∀ {γ γ' : Γ}, γ ∈ terminal → ¬ step γ γ'

end Cslib
