/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Event mass on a finite sample space

The mass of an event is the sum of the real weights of its outcomes.
-/

@[expose] public section

namespace FourFiveColouring

namespace HistoryUnion

open Finset

/-- **Mass of an event in a finite table.** For a finite sample space with weights $w$, the mass
of a predicate $P$ is $\sum_{x:P(x)}w(x)$. Normalization and nonnegativity are not required for
this definition.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (q : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if q ω then w ω else 0

end HistoryUnion

attribute [inherit_doc HistoryUnion.mass] HistoryUnion.mass.eq_1

end FourFiveColouring
