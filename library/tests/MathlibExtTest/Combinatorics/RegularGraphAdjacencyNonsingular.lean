/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RegularGraphAdjacencyNonsingular
import MathlibExt.Combinatorics.RegularResidues

/-! # Tests for the regular graph nonsingularity limit -/

open Filter Topology Finset
open MathlibExt.Combinatorics.RegularGraphAdjacencyNonsingularOWR12861Problem026Wanted
open MathlibExt.Combinatorics.RegularPairing
open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted

example : ∀ d : ℕ, 3 ≤ d → Tendsto (fun n ↦ nonsingularFraction d n)
    (atTop ⊓ 𝓟 {n | Even (n * d)}) (𝓝 1) := regularGraphAdjacencyNonsingular_holds

example : Tendsto (nonsingularFraction 4) atTop (𝓝 1) := by
  have h : {n : ℕ | Even (n * 4)} = Set.univ :=
    Set.eq_univ_of_forall (fun n ↦ (show Even 4 by decide).mul_left n)
  simpa [h] using regularGraphAdjacencyNonsingular_holds 4 (by decide)

example {n d p : ℕ} [NeZero p] (σ : Matching (fun _ : Fin n ↦ d)) :
    (0 : Fin n → ZMod p) ∈ kernel p σ := by simp [kernel]

-- Even total degree alone does not guarantee that the model is nonempty at small orders.
example : nonsingularFraction 4 1 = 0 := by
  classical
  have : IsEmpty {G : SimpleGraph (Fin 1) // G.IsRegularOfDegree 4} := by
    constructor
    rintro ⟨G, h⟩
    have le := G.degree_lt_card_verts 0
    rw [h.degree_eq, Fintype.card_fin] at le
    contradiction
  have hcard : Nat.card {G : SimpleGraph (Fin 1) // G.IsRegularOfDegree 4} = 0 := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero_iff.mpr this
  unfold nonsingularFraction
  rw [hcard, Nat.cast_zero, div_zero]

-- When there is only one center color, its residue is the total partner sum.
example {n d : ℕ} (σ : Matching (fun _ : Fin n ↦ d)) (a : ZMod 5) :
    residue (fun _ ↦ a) σ a = n * d * a := by
  simp [residue, WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.HalfEdge,
    Fintype.card_sigma]
