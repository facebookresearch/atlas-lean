/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.CellularAutomaton
public import Mathlib.Data.Set.Defs

public section

namespace WantedExt.Geometry.CellularAutomatonWithDefaultStateAndFinalStatesWanted

open Cslib.Computability

/-- **Cellular automaton with a default state and final states.** For a finite state set $T$
and a total local rule $t\colon T^3\to T$, take the one-dimensional cellular automaton
whose ordered neighbourhood vector is $(-1,0,1)$ and whose local rule is $t$ in that order.
Equip it with a distinguished default state $\square\in T$ and a set of final states
$F\subseteq T$.

Source: P. Gillibert, “An automaton group with undecidable order and Engel problems”,
Journal of Algebra 497 (2018), 363–392, §2. -/
def_wanted cellularAutomatonWithDefaultStateAndFinalStates
    (T : Type*) [Finite T] (t : (Fin 3 → T) → T) (blank : T) (F : Set T) :
    { p : CellularAutomaton 1 T × T × Set T //
      ∃ h : p.1.n = 3,
        (∀ (i : Fin p.1.n) (k : Fin 1), p.1.offsets i k = (i.val : ℤ) - 1) ∧
        (∀ v : Fin 3 → T, p.1.localRule (fun i => v (Fin.cast h i)) = t v) ∧
        p.2.1 = blank ∧ p.2.2 = F }

end WantedExt.Geometry.CellularAutomatonWithDefaultStateAndFinalStatesWanted
