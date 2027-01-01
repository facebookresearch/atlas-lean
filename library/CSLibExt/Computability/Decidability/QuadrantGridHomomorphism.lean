/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
import Mathlib.Logic.Function.Iterate

/-!
# Homomorphisms from the quadrant grid

A map from the quadrant that preserves both successor relations is a
`HasQuadrantTiling` with the elements of the target structure as tiles.
-/

public section

namespace Cslib.Decidability

open Cslib.QuadrantTilingWanted

variable {A : Type*} [Nonempty A] (H V : A → A → Prop)

/-- **Commuting squares.** Suppose each point of a nonempty domain has an `H`-successor
and a `V`-successor. If any `V,H` path and any `H,V` path from the same point end together,
some map from `ℕ × ℕ` sends every rightward step to an `H`-edge and every upward step to
a `V`-edge. -/
theorem hasQuadrantTiling_of_commuting_square
    (hH : ∀ a, ∃ b, H a b) (hV : ∀ a, ∃ b, V a b)
    (square : ∀ a b c b' c', V a b → H b c → H a b' → V b' c' → c = c') :
    HasQuadrantTiling A {p | H p.1 p.2} {p | V p.1 p.2} := by
  obtain ⟨h, hh⟩ := Classical.axiomOfChoice hH
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice hV
  have comm : Function.Commute h v := fun a =>
    square a (v a) _ (h a) _ (hv a) (hh (v a)) (hh a) (hv (h a))
  obtain ⟨x⟩ := ‹Nonempty A›
  refine ⟨fun p => v^[p.2] (h^[p.1] x), fun i j => ?_⟩
  change H _ (v^[j] (h^[i + 1] x)) ∧ V _ (v^[j + 1] (h^[i] x))
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← comm.iterate_right j _]
  exact ⟨hh _, hv _⟩

/-- **Quadrant map for a striped gridlike structure.** On a nonempty domain, suppose both
relations have successors everywhere and the two orders of taking one step of each kind
always give the same endpoint from a common start. Let `P` and `Q` be distinct singletons
with union `U`, and let `H` preserve and `V` reverse membership in `C`. Then some map from
`ℕ × ℕ` preserves horizontal and vertical successor edges in the `H,V` reduct. The unary
conditions describe the striped structure and are unnecessary for the map into its reduct.

Source: J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team
Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4,
Definition 13, equation (2), and Lemma 14, p. 9 (not read; unverified). -/
theorem hasQuadrantTiling_of_striped_grid (C U P Q : Set A)
    (hH : ∀ a, ∃ b, H a b) (hV : ∀ a, ∃ b, V a b)
    (square : ∀ a b c b' c', V a b → H b c → H a b' → V b' c' → c = c')
    (_points : ∃ p q, p ≠ q ∧ P = {p} ∧ Q = {q} ∧ U = P ∪ Q)
    (_horizontal : ∀ a b, H a b → (a ∈ C ↔ b ∈ C))
    (_vertical : ∀ a b, V a b → (a ∈ C ↔ b ∉ C)) :
    HasQuadrantTiling A {p | H p.1 p.2} {p | V p.1 p.2} :=
  hasQuadrantTiling_of_commuting_square H V hH hV square

end Cslib.Decidability
