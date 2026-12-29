/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Event structures

`Cslib.IsEventStructure` takes the causal order from the partial order on the event type
and the conflict relation as an argument.
-/

@[expose] public section

namespace Cslib

/-- **Event structure.** Chalopin and Chepoi define an event structure on a set $E$ of events
with causal partial order $\le$ and conflict relation $\#$ by the following conditions.
For each $e \in E$, the causal past $\{f \in E : f \le e\}$ is finite. Conflict is
symmetric and irreflexive, and for all $e,f,g \in E$, if $e \mathrel{\#} f$ and $f \le g$,
then $e \mathrel{\#} g$.

Source: [J. Chalopin and V. Chepoi, *1-Safe Petri Nets and Special Cube Complexes:
Equivalence and Applications* (§3.1, p. 5)][chalopin2019safe] (not read; unverified). -/
def IsEventStructure {E : Type*} [PartialOrder E] (conflict : E → E → Prop) : Prop :=
  (∀ e : E, (Set.Iic e).Finite) ∧ Std.Symm conflict ∧ Std.Irrefl conflict ∧
    ∀ ⦃e f g : E⦄, conflict e f → f ≤ g → conflict e g

end Cslib
