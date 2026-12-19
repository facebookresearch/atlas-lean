/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Output observations and attacker knowledge

A configuration consists of a command and a pair of low (public) and high (secret) memory
values. Every transition label is a publicly observed output. An observation is a finite list of
outputs, optionally followed by the marker $\Uparrow$ for no further output. The marker is not a
transition label. The possible observations for a given command and low input are those with a
nonempty knowledge set.

## References

* Aslan Askarov, Sebastian Hunt, Andrei Sabelfeld and David Sands,
  *Termination-Insensitive Noninterference Leaks More Than Just a Bit*,
  Computer Security – ESORICS 2008, Springer, 2008, §2, Definitions 2–3
  (https://www.cse.chalmers.se/~andrei/esorics08.pdf).
-/

@[expose] public section

namespace Cslib.Security.InformationFlow

variable {Cmd Low High Out : Type*}

/-- **Knowledge from an output observation.** For a labelled transition system on command and
memory pairs, the knowledge set for command `c`, initial low memory `low` and observation `obs`
consists of the initial high memories `high` from which a finite run from `(c, low, high)`
emits the list `obs.1`. If `obs.2` is `true` (the marker $\Uparrow$), that run must end at a
configuration with no outgoing labelled transition. If it is `false`, there is no restriction
on the endpoint. The empty list permits the zero-step run. An observation is possible exactly
when its knowledge set is nonempty. The formula also works for nondeterministic systems, with
existential run semantics. See Askarov, Hunt, Sabelfeld and Sands (2008), §2, Definitions 2–3. -/
def outputKnowledge (lts : LTS (Cmd × (Low × High)) Out) (c : Cmd) (low : Low)
    (obs : List Out × Bool) : Set High :=
  {high | ∃ q, lts.MTr (c, low, high) obs.1 q ∧ (obs.2 = true → lts.IsTerminal q)}

variable {lts : LTS (Cmd × (Low × High)) Out} {c : Cmd} {low : Low} {high : High}
  {trace : List Out}

/-- **Knowledge without the no-further-output marker.** An initial high memory is consistent
with an unmarked trace exactly when it has a run emitting that trace, with no restriction on
its endpoint. -/
theorem mem_outputKnowledge_unmarked_iff :
    high ∈ outputKnowledge lts c low (trace, false) ↔ ∃ q, lts.MTr (c, low, high) trace q := by
  simp [outputKnowledge]

/-- **Knowledge with the no-further-output marker.** An initial high memory is consistent with
a marked trace exactly when it has a run emitting that trace to a configuration with no outgoing
labelled transition. -/
theorem mem_outputKnowledge_marked_iff :
    high ∈ outputKnowledge lts c low (trace, true) ↔
      ∃ q, lts.MTr (c, low, high) trace q ∧ lts.IsTerminal q := by
  simp [outputKnowledge]

end Cslib.Security.InformationFlow
