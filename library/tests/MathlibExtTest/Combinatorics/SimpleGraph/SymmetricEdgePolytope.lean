/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SymmetricEdgePolytope
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace SymmetricEdgePolytopeTest
open SimpleGraph SimpleGraph.SymmetricEdgePolytope

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private def high (v : Fin 3) : ℤ := if v = 0 then 0 else 1
private def realHigh (v : Fin 3) : ℝ := high v
private theorem accepted : Label triangle 0 high := (check_iff ..).mp (by decide +kernel)

-- One facet of the hexagon contains the vectors from 1 and 2 to 0, not their negatives.
example : IsFacet triangle (face triangle realHigh) := by
  apply (facet_iff_connected connected_top realHigh ?_).mpr accepted.2.2
  intro a b h; unfold realHigh; exact_mod_cast accepted.2.1 a b h
example : edgeVector 1 0 ∈ face triangle realHigh ∧ edgeVector 0 1 ∉ face triangle realHigh := by
  rw [edge_mem_face_iff (G := triangle) (by decide : triangle.Adj 1 0),
    edge_mem_face_iff (G := triangle) (by decide : triangle.Adj 0 1)]
  norm_num [realHigh, high]
example : Nat.card {F // IsFacet triangle F} = 6 := by
  rw [← card_labels triangle connected_top 0]; decide +kernel

-- A path on four vertices has three independent edge signs, even though the same graph
-- can be labeled many ways. The theorem counts facet subsets, not spanning trees.
example : Nat.card {F // IsFacet (pathGraph 4) F} = 8 := by
  rw [tree_facet_count (isTree_pathGraph_add_one 3)]; decide

-- On a square, this potential is valid and every vertex lies on a tight edge, but the
-- tight graph consists of two disjoint edges. The face is a segment, not a facet.
private abbrev square := cycleGraph 4
private def band (v : Fin 4) : ℤ := if v = 1 ∨ v = 2 then 1 else 0
example : check square 0 band = false := by decide +kernel
example : ∀ v : Fin 4, ∃ w : Fin 4, square.Adj v w ∧ |band v - band w| = 1 := by decide +kernel
private def rise (v : Fin 4) : ℝ := band v
private theorem bandValid (a b : Fin 4) (h : square.Adj a b) : |rise a - rise b| ≤ 1 := by
  have bound : ∀ i j, square.Adj i j → |band i - band j| ≤ 1 := by decide +kernel
  unfold rise; exact_mod_cast bound a b h

example : Module.finrank ℝ (vectorSpan ℝ (face square rise)) = 1 := by
  let H := tight square band
  let _ : DecidableRel H.Adj := fun a b =>
    inferInstanceAs (Decidable (square.Adj a b ∧ |band a - band b| = 1))
  have two : Fintype.card H.ConnectedComponent = 2 := by decide +kernel
  have same : tight square rise = H := by
    ext a b; change (_ ∧ |(band a : ℝ) - band b| = 1) ↔ (_ ∧ |band a - band b| = 1)
    norm_cast
  have mem := (edge_mem_face_iff (by decide : square.Adj 1 0) rise).mpr
    (by norm_num [rise, band])
  have dim := face_dimension square rise bandValid ⟨_, mem⟩
  rw [same, Nat.card_eq_fintype_card, two, Fintype.card_fin] at dim; omega

example : ¬ IsFacet square (face square (fun v => (band v : ℝ))) := by
  have valid : ∀ a b, square.Adj a b → |band a - band b| ≤ 1 := by decide +kernel
  intro facet
  have conn := (facet_iff_connected connected_cycleGraph_add_one _ (fun a b h =>
    by exact_mod_cast valid a b h)).mp facet
  have ok : Label square 0 band := ⟨by decide, valid, conn⟩
  have no : check square 0 band = false := by decide +kernel
  rw [(check_iff ..).mpr ok] at no; contradiction

-- On a singleton the zero potential passes the graph check. There is no edge generator,
-- hence no nonempty facet. The geometric bijection really needs two vertices.
private abbrev one := (⊥ : SimpleGraph (Fin 1))
example : check one 0 (fun _ => 0) = true ∧ ∀ F, ¬ IsFacet one F := by
  constructor
  · decide +kernel
  · intro F h
    obtain ⟨x, hx⟩ := h.1
    have mem := h.2.1.subset hx
    simp [polytope, one] at mem

end SymmetricEdgePolytopeTest
