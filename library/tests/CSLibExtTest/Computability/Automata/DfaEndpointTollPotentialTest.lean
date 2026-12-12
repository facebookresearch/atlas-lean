/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaEndpointTollPotentialTest
public meta import CSLibExt.Computability.Automata.DfaEndpointTollPotentialTest

open EndpointToll BlockDrift
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
private def access (q : Bool) := if q then [true] else []
private def val (q : Bool) : Int := if q then 3 else 0
#guard (failures m (fun q a => val a-val q) access).card == 0
#guard (failures m (fun _ _ => 1) access).card > 0
example (s : List Bool) : toll m (fun q a => val a-val q) false s=val (m.evalFrom false s) := by
  have access' (q : Bool) : m.eval (access q)=q := by cases q <;> rfl
  have law := ((criterion m (fun q a => val a-val q) access access').2.1 (by decide)).2.1 false s
  have v (q : Bool) : toll m (fun z a => val a-val z) m.start (access q)=val q := by cases q <;> rfl
  simpa only [v,show val false=0 by rfl,sub_zero] using law
