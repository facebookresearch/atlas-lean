/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.IntervalWedgeProduct
import MathlibExt.Topology.CWComplex.Product

/-!
# Tests for products of CW complexes
-/

open Topology Set Metric TopologicalSpace
open Topology.CWComplex

namespace MathlibExtTest.CWComplexProduct

universe u

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]

-- The closed cell of a pair is the product of the two closed cells, in every dimension.
example : ∃ (P : @CWComplex (X × Y) (compactlyGenerated.{u} (X × Y)) univ)
    (cells : ∀ n, ProdCell X Y n ≃ P.cell n), ∀ n (e : ProdCell X Y n),
      P.map n (cells n e) '' closedBall 0 1 =
        RelCWComplex.closedCell _ e.val.1.2 ×ˢ RelCWComplex.closedCell _ e.val.2.2 := by
  obtain ⟨-, -, ⟨P, cells, h⟩, -⟩ := exists_cwComplex_compactlyGenerated_prod X Y
  refine ⟨P, cells, fun n e ↦ ?_⟩
  obtain ⟨hdisk, hmap⟩ := h n e
  rw [← hdisk, image_image, RelCWComplex.closedCell, RelCWComplex.closedCell, prod_image_image_eq]
  exact image_congr fun p hp ↦ hmap p.1 hp.1 p.2 hp.2

-- Dimension zero: a vertex of `X` and a vertex of `Y` give the vertex at the pair of points.
example (i : RelCWComplex.cell (univ : Set X) 0) (j : RelCWComplex.cell (univ : Set Y) 0) :
    ∃ (P : @CWComplex (X × Y) (compactlyGenerated.{u} (X × Y)) univ) (k : P.cell 0),
      ∀ z, P.map 0 k z = (RelCWComplex.map 0 i 0, RelCWComplex.map 0 j 0) := by
  obtain ⟨-, -, ⟨P, cells, h⟩, -⟩ := exists_cwComplex_compactlyGenerated_prod X Y
  let e : ProdCell X Y 0 := ⟨(⟨0, i⟩, ⟨0, j⟩), rfl⟩
  refine ⟨P, cells 0 e, fun z ↦ ?_⟩
  rw [Subsingleton.elim z (Fin.appendIsometryOfEq e.2 (0, 0))]
  exact (h 0 e).2 0 (mem_closedBall_self zero_le_one) 0 (mem_closedBall_self zero_le_one)

-- An empty factor gives an empty complex, without cells in any dimension.
example : ∃ P : @CWComplex (PEmpty.{u + 1} × Y) (compactlyGenerated.{u} (PEmpty × Y)) univ,
    ∀ n, IsEmpty (P.cell n) := by
  obtain ⟨-, -, ⟨P, cells, -⟩, -⟩ := exists_cwComplex_compactlyGenerated_prod PEmpty.{u + 1} Y
  exact ⟨P, fun n ↦ ⟨fun k ↦ (RelCWComplex.map _ ((cells n).symm k).val.1.2 0).elim⟩⟩

-- With a locally compact factor the ordinary product has the cells, with no bound on their number.
example [LocallyCompactSpace Y] : ∃ P : CWComplex (univ : Set (X × Y)),
    ∀ n, Nonempty (ProdCell X Y n ≃ P.cell n) := by
  obtain ⟨-, -, h, heq⟩ := exists_cwComplex_compactlyGenerated_prod X Y
  rw [heq (.inr (.inl inferInstance))] at h
  obtain ⟨P, cells, -⟩ := h
  exact ⟨P, fun n ↦ ⟨cells n⟩⟩

-- The compactly generated topology and the conditions on the ordinary one are needed. For the
-- wedges of intervals indexed by the sequences of naturals and by the naturals, the product is a
-- CW complex with the former topology and has no CW structure at all with the latter. So the
-- wedge of countably many intervals is not locally compact.
open IntervalWedge in
example : (∃ _ : @CWComplex ProductSpace (compactlyGenerated.{0} ProductSpace) univ, True) ∧
    ¬ Nonempty (CWComplex (univ : Set ProductSpace)) ∧
    ¬ LocallyCompactSpace (IntervalWedge ℕ) := by
  let := graphCW (ℕ → ℕ)
  let := graphCW ℕ
  obtain ⟨-, -, ⟨P, -⟩, heq⟩ :=
    exists_cwComplex_compactlyGenerated_prod (IntervalWedge (ℕ → ℕ)) (IntervalWedge ℕ)
  refine ⟨⟨P, trivial⟩, no_cw_structure, fun h ↦ ?_⟩
  have := heq (.inr (.inl h))
  exact marks_closed_only_after_compact_generation.2
    (this ▸ marks_closed_only_after_compact_generation.1)

end MathlibExtTest.CWComplexProduct
