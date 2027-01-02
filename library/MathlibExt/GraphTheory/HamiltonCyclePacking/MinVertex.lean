/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Basic
public import MathlibExt.GraphTheory.HamiltonCyclePacking.DirectedHam

import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm
import Mathlib.Tactic

/-!
# The graph of a cyclic permutation
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The graph of the pairs `{v, π v}`. -/
def permGraph {V : Type*} (π : Equiv.Perm V) (h : ∀ v, π v ≠ v) : SimpleGraph V where
  Adj u v := π u = v ∨ π v = u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v hv => hv.elim (h v) (h v)⟩

/-- On at least three vertices, the graph of a full cyclic permutation is Hamiltonian. -/
theorem permGraph_isHamiltonian {n : ℕ} (hn : 3 ≤ n) {π : Equiv.Perm (Fin n)}
    (h : IsFullCycle π) : (permGraph π h.2).IsHamiltonian :=
  SimpleGraph.IsHamiltonian.of_perm h.1 (fun _ => .inl rfl) (by rw [Fintype.card_fin]; exact hn)

end MathlibExt.GraphTheory.HamiltonCyclePacking
