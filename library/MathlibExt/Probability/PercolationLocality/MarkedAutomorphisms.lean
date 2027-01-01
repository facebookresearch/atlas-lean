/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MarkedTransitivity
public import MathlibExt.Probability.PercolationLocality.SuborbitDetection
public import MathlibExt.Probability.PercolationLocality.ModularRatio
public import Mathlib.GroupTheory.Perm.Basic

/-! # The permutation group preserving a graph and its ordered-pair marks -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MulAction

variable {V A : Type*} (G : SimpleGraph V) (m : V → V → A)

/-- **Marked automorphism group.** This subgroup of the permutations of the vertex set $V$
consists of all permutations preserving adjacency in both directions and preserving the mark of
every ordered pair. Constant marks give the full graph automorphism group.

Source: Local definition for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def markedAut : Subgroup (Equiv.Perm V) where
  carrier := {e | (∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y) ∧ ∀ x y, m (e x) (e y) = m x y}
  one_mem' := ⟨fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨fun x y => (ha.1 _ _).trans (hb.1 x y),
    fun x y => (ha.2 _ _).trans (hb.2 x y)⟩
  inv_mem' := by
    intro e he
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simpa using (he.1 (e.symm x) (e.symm y)).symm
    · simpa using (he.2 (e.symm x) (e.symm y)).symm

/-- **The underlying graph isomorphism.** Forgetting the marks of a marked automorphism retains
its permutation of $V$ and adjacency-preserving property.

Source: Local definition for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def markedAutIso (g : markedAut G m) : G ≃g G :=
  ⟨g.val, g.property.1 _ _⟩

private def autOfIso (e : G ≃g G) (hm : ∀ x y, m x y = m (e x) (e y)) : markedAut G m :=
  ⟨e.toEquiv, fun _ _ => e.map_rel_iff, fun x y => (hm x y).symm⟩

/-- **Transitivity as a permutation action.** For a mark-transitive graph the group of
mark-preserving permutations acts transitively on its vertex set $V$.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem exists_markedAut_smul (ht : MarkTransitive G m) (x y : V) :
    ∃ g : markedAut G m, g • x = y := by
  obtain ⟨e, he, hm⟩ := ht x y
  exact ⟨autOfIso G m e hm, he⟩

/-- **Marked and group-theoretic suborbits agree.** Fixing $o$ and moving $v$ by the
mark-preserving permutation group gives precisely the marked rooted suborbit.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem suborbit_markedAut (o v : V) : suborbit (markedAut G m) o v = markedSuborbit G m o v := by
  ext w
  constructor
  · rintro ⟨g, h⟩
    exact ⟨markedAutIso G m g.val, g.property, h, fun x y => (g.val.property.2 x y).symm⟩
  · rintro ⟨e, ho, hv, hm⟩
    exact ⟨⟨autOfIso G m e hm, ho⟩, hv⟩

/-- **Finiteness of marked suborbits.** In a connected locally finite graph every stabilizer
suborbit of the marked automorphism group is finite, since the stabilizer preserves distances
from its fixed vertex $v$.

Source: Local proof for the modular function and tilted mass transport; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem finite_markedAut_suborbit [G.LocallyFinite] (hc : G.Connected) (o v : V) :
    (suborbit (markedAut G m) o v).Finite := by
  classical
  rw [suborbit_markedAut]
  apply ((closedWalkBall G o (G.dist o v)).finite_toSet).subset
  rintro w ⟨e, ho, hv, _⟩
  rw [coe_closedWalkBall G hc]
  change G.dist o w ≤ G.dist o v
  simpa only [ho, hv] using (e.dist_eq o v).le

end MathlibExt.Probability.PercolationLocality
