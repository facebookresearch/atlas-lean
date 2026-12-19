/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.HighlyArcTransitive

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

-- The identity permutation is an automorphism of every digraph.
example {V : Type} (D : Digraph V) : IsAutomorphism D (Equiv.refl V) :=
  fun _ _ => Iff.rfl

-- Every sequence is a `0`-arc: the arc and non-backtracking conditions are vacuous.
example {V : Type} (D : Digraph V) (x : ℕ → V) : IsSArc D 0 x :=
  ⟨fun i h => absurd h (Nat.not_lt_zero i), fun i h => absurd h (by omega)⟩
