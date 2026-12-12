/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The configuration model

The half-edges of a degree sequence, their perfect matchings, the multiplicity matrix of the
multigraph of a matching, simplicity of that multigraph, and the growth condition (G1) on degree
sequences. The declarations keep the names they had in the SIR wanted module.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset

/-! ### The random graphs -/

/-- The half-edges of the degree sequence `d`: vertex `i` carries `d i` of them. -/
abbrev HalfEdge {n : ℕ} (d : Fin n → ℕ) : Type := Σ i : Fin n, Fin (d i)

/-- The perfect matchings of the half-edges: fixed-point-free involutions. -/
abbrev Matching {n : ℕ} (d : Fin n → ℕ) : Type :=
  {σ : Equiv.Perm (HalfEdge d) // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

/-- The multiplicity matrix of the multigraph of a matching: `mult σ i j` is the number of
half-edges at `i` matched to a half-edge at `j` (the number of edges between `i ≠ j`). -/
def mult {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (i j : Fin n) : ℕ :=
  (univ.filter fun h : HalfEdge d => h.1 = i ∧ (σ.1 h).1 = j).card

/-- The multigraph of a matching is simple: no loops and no multiple edges. -/
def IsSimple {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) : Prop :=
  (∀ i, mult σ i i = 0) ∧ ∀ i j, mult σ i j ≤ 1

/-- The condition (G1): `∑ d_i² = O(n)`. -/
def SquareSumBound (d : (n : ℕ) → Fin n → ℕ) : Prop :=
  ∃ C : ℝ, ∀ n, (∑ i, (d n i : ℝ) ^ 2) ≤ C * n

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
