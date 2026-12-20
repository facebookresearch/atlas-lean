/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace Cslib.HopcroftPaulValiantWanted

/-- A black-pebbling move places one pebble with all predecessors present, or removes one. -/
def IsLegalMove {N : ℕ} (pred : Fin N → Finset (Fin N))
    (before after : Finset (Fin N)) : Prop :=
  (∃ v, v ∉ before ∧ pred v ⊆ before ∧ after = insert v before) ∨
    ∃ v, v ∈ before ∧ after = before.erase v

/-- A finite legal strategy from the empty configuration that reaches the target
and respects the space bound in every configuration. -/
def HasBlackPebblingStrategy {N : ℕ} (pred : Fin N → Finset (Fin N))
    (target : Fin N) (space : ℝ) : Prop :=
  ∃ (steps : ℕ) (config : Fin (steps + 1) → Finset (Fin N)),
    config 0 = ∅ ∧
    (∀ i : Fin steps, IsLegalMove pred (config i.castSucc) (config i.succ)) ∧
    (∃ i, target ∈ config i) ∧
    ∀ i, ((config i).card : ℝ) ≤ space

/-- The Hopcroft–Paul–Valiant black-pebbling bound: for every fixed in-degree bound `d`,
every sufficiently large finite DAG on `N` vertices admits a strategy reaching any prescribed
vertex with at most `C * N / log N` simultaneous pebbles. The constant and size threshold
depend only on `d`. Vertices are `Fin N`, and `u ∈ pred v` is the directed edge from `u` to
`v`. The threshold is at least two to avoid the exceptional values of the logarithm.

Source: John E. Hopcroft, Wolfgang J. Paul, and Leslie G. Valiant,
"On Time Versus Space", Journal of the ACM 24(2) (1977), pp. 332–337. -/
theorem_wanted hopcroft_paul_valiant (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (N : ℕ) (hN : N₀ ≤ N) (pred : Fin N → Finset (Fin N))
        (acyclic : ∀ v, ¬ Relation.TransGen (fun u v => u ∈ pred v) v v)
        (indegree : ∀ v, (pred v).card ≤ d) (target : Fin N),
        HasBlackPebblingStrategy pred target (C * (N : ℝ) / Real.log (N : ℝ))

end Cslib.HopcroftPaulValiantWanted
