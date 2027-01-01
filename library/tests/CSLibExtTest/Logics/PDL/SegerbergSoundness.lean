/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PDL.SegerbergSoundness

/-!
# Tests for soundness of Segerberg's calculus for PDL

A derivable formula holds at every world of every model, so a formula that fails at some world of
some model is not derivable. In the toggle model, where the single atomic action flips a Boolean
world, the atom $p$ true exactly at `true` gives $[a]p \to p$ false at `false`, so $[a]p \to p$
is not a theorem. Derivable formulas from the calculus, such as $[a](p \to p)$ obtained by
generalization from a tautology, hold everywhere.
-/

open Cslib.PDL

namespace CSLibExtTest.Logics.PDL.SegerbergSoundness

-- `[a]p → p` fails at `false` in main's toggle model `toggleModel`, so it is not derivable.
example : ¬SegerbergDerivable (.imp (.box (.atomic ()) (.atom ())) (.atom ()) :
    Formula Unit Unit) := by
  intro h
  have hsat := h.sound toggleModel false
  have hbox : Sat toggleModel (.box (.atomic ()) (.atom ())) false := by
    intro v hv
    change v = !false at hv
    subst hv
    rfl
  have hfalse : ¬Sat toggleModel (.atom ()) false := by
    change ¬(false = true)
    simp
  exact hfalse (hsat hbox)

-- Generalization of the tautology `p → p` gives `[a](p → p)`, which holds everywhere.
example {World : Type} (M : Model World Unit Unit) (w : World) :
    Sat M (.box (.atomic ()) (.imp (.atom ()) (.atom ()))) w := by
  have htaut : SegerbergDerivable (.imp (.atom ()) (.atom ()) : Formula Unit Unit) :=
    .tautology (Var := Unit) (.imp (.atom ()) (.atom ())) (fun _ ↦ .atom ())
      (fun v ↦ by simp [Cslib.Logic.PL.Proposition.heytingEval])
  exact (SegerbergDerivable.gen (.atomic ()) htaut).sound M w

-- The induction axiom holds at every world of every model.
example {World : Type} (M : Model World Unit Unit) (w : World) (α : Program Unit Unit)
    (φ : Formula Unit Unit) :
    Sat M (.imp (.conj φ (.box (.star α) (.imp φ (.box α φ)))) (.box (.star α) φ)) w :=
  (SegerbergDerivable.starInduction α φ).sound M w

end CSLibExtTest.Logics.PDL.SegerbergSoundness
