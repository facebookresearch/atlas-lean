/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs

/-! # Finite action models -/

@[expose] public section

namespace Cslib.Epistemic

universe u v w

/-- **Action models.** For a finite nonempty type of agents `Agent` and a formula type `L`,
an action model has a finite nonempty type of events, one binary relation on the events for each
agent, and a precondition in `L` for each event. The event relations have no frame conditions.
There are no factual postconditions and no designated event in the unpointed model.

Source: A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, §3.1,
<https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#Actm>.
Action models and pointed action models were introduced by A. Baltag, L. S. Moss and
S. Solecki, *The logic of public announcements, common knowledge, and private suspicions*,
TARK VII (1998), 43–56, as reported in §3.1 of the entry above.
These are the update models of J. van Benthem, J. van Eijck and B. Kooi, *Logics of communication
and change* (2006), §4.1, Definition 32 and the paragraph following it (p. 1643), with identity
substitutions at every event, <https://doi.org/10.1016/j.ic.2006.04.006>. -/
structure ActionModel (Agent : Type u) (L : Type v) [Finite Agent] [Nonempty Agent] where
  /-- The type of events. -/
  Event : Type w
  /-- The event type is finite. -/
  finite_event : Finite Event
  /-- At least one event is present. -/
  nonempty_event : Nonempty Event
  /-- The event accessibility relation for each agent. -/
  rel : Agent → Event → Event → Prop
  /-- The precondition formula for each event. -/
  pre : Event → L

/-- **Pointed action models.** An action model together with a designated event of that model.

Source: A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Fall 2026 edition, §3.1,
<https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/#Actm>;
J. van Benthem, J. van Eijck and B. Kooi, *Logics of communication and change* (2006), §4.1,
Definition 32 (p. 1643), <https://doi.org/10.1016/j.ic.2006.04.006>.
Action models and pointed action models were introduced by A. Baltag, L. S. Moss and
S. Solecki, *The logic of public announcements, common knowledge, and private suspicions*,
TARK VII (1998), 43–56, as reported in §3.1 of the entry above. -/
structure PointedActionModel (Agent : Type u) (L : Type v) [Finite Agent] [Nonempty Agent] where
  /-- The underlying action model. -/
  model : ActionModel.{u, v, w} Agent L
  /-- The designated event of that model. -/
  event : model.Event

end Cslib.Epistemic
