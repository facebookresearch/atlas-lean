/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Schnakenberg networks of a Markov jump process

A Markov jump process on a finite state space with its rates, a spanning tree of its graph of
allowed transitions and its oriented chords (Schnakenberg 1976); the standing assumptions on them;
the current increment of a chord along a jump; and the tilted generator whose matrix exponential
gives the generating function of the chord currents (Andrieux and Gaspard 2007).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

/-- A **Schnakenberg network** for a jump process on `Ω`: rates `W ω ω'` of the jumps `ω → ω'`,
a spanning tree `T` of the graph of allowed transitions, and the oriented chords `chord l`. -/
structure SchnakenbergNetwork (Ω ι : Type*) where
  /-- The rate `W(ω → ω')`. -/
  W : Ω → Ω → ℝ
  /-- The spanning tree. -/
  T : SimpleGraph Ω
  /-- The oriented chord `a_l → b_l`. -/
  chord : ι → Ω × Ω

/-- The **standing assumptions**: rates are nonnegative, a jump is allowed iff its reverse is,
`T` is a tree all of whose edges are allowed jumps, and the chords list every allowed edge
outside `T` exactly once, with one orientation. (A tree on all of `Ω` makes the allowed graph
connected, so the process is irreducible.) -/
structure SchnakenbergNetwork.Valid (M : SchnakenbergNetwork Ω ι) : Prop where
  /-- Rates are nonnegative. -/
  nonneg : ∀ ω ω', 0 ≤ M.W ω ω'
  /-- A jump is allowed iff its reverse is. -/
  pos_iff : ∀ ω ω', ω ≠ ω' → (0 < M.W ω ω' ↔ 0 < M.W ω' ω)
  /-- `T` is a tree. -/
  isTree : M.T.IsTree
  /-- Tree edges are allowed jumps. -/
  tree_pos : ∀ ω ω', M.T.Adj ω ω' → 0 < M.W ω ω'
  /-- Chords are allowed jumps outside the tree. -/
  chord_pos : ∀ l, (M.chord l).1 ≠ (M.chord l).2 ∧ 0 < M.W (M.chord l).1 (M.chord l).2 ∧
    ¬ M.T.Adj (M.chord l).1 (M.chord l).2
  /-- Every allowed edge outside the tree is exactly one chord, in one orientation. -/
  chord_unique : ∀ ω ω', ω ≠ ω' → 0 < M.W ω ω' → ¬ M.T.Adj ω ω' →
    ∃! p : ι × Bool, M.chord p.1 = (if p.2 then (ω, ω') else (ω', ω))

/-- The **current increment** `s_l(ω, ω')` of chord `l` for the jump `ω → ω'`. -/
def SchnakenbergNetwork.increment (M : SchnakenbergNetwork Ω ι) (l : ι) (ω ω' : Ω) : ℝ :=
  if M.chord l = (ω, ω') then 1 else if M.chord l = (ω', ω) then -1 else 0

/-- The **tilted generator** `L_λ`, acting on column vectors indexed by states:
`L_λ(ω', ω) = W(ω → ω') exp(-∑_l λ_l s_l(ω, ω'))` for `ω' ≠ ω`, and
`L_λ(ω, ω) = -∑_{ω' ≠ ω} W(ω → ω')`. -/
noncomputable def SchnakenbergNetwork.tilted (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ) :
    Matrix Ω Ω ℝ :=
  fun ω' ω => if ω' = ω then -∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω''
    else M.W ω ω' * Real.exp (-∑ l, lam l * M.increment l ω ω')

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
