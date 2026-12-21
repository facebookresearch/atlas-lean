/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.CountableProduct
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for the ordinary countable CW product
-/

open Topology Set Metric
open Topology.CWComplex

noncomputable section

namespace MathlibExtTest.CountableCWProduct

-- Countably infinitely many vertices in both factors. The chosen structure on the grid is
-- the product structure, not the unrelated discrete CW instance on the same space.
private instance gridLabels : Countable (Σ n, RelCWComplex.cell (univ : Set ℕ) n) := by
  have (n : ℕ) : Countable (RelCWComplex.cell (univ : Set ℕ) n) := by
    cases n with
    | zero => exact inferInstanceAs (Countable (univ : Set ℕ))
    | succ _ => exact inferInstanceAs (Countable PEmpty)
  infer_instance

private def vertex (a b : ℕ) : ProdCell ℕ ℕ 0 :=
  ⟨(⟨0, (⟨a, trivial⟩ : (univ : Set ℕ))⟩, ⟨0, (⟨b, trivial⟩ : (univ : Set ℕ))⟩), rfl⟩

example (a b : ℕ) : letI := countableProd (X := ℕ) (Y := ℕ)
    RelCWComplex.closedCell (C := (univ : Set (ℕ × ℕ))) 0 (prodCellEquiv 0 (vertex a b)) =
      {(a, b)} := by
  rw [countableProd_closedCell]
  unfold vertex
  rw [closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
  exact singleton_prod_singleton

-- An empty factor remains empty, with no product cells in any dimension.
example (n : ℕ) : IsEmpty (ProdCell PEmpty ℕ n) := by
  refine ⟨fun e ↦ ?_⟩
  exact (RelCWComplex.map _ e.val.1.2 0).elim

-- The characteristic map on a product two-cell evaluates independently on its two one-cell
-- coordinates. Its center is not in the one-skeleton, even if the edges are not regular.
example {X Y : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set X) n)]
    [Countable (Σ n, RelCWComplex.cell (univ : Set Y) n)]
    (i : RelCWComplex.cell (univ : Set X) 1) (j : RelCWComplex.cell (univ : Set Y) 1) :
    letI := countableProd (X := X) (Y := Y)
    let e : ProdCell X Y 2 := ⟨(⟨1, i⟩, ⟨1, j⟩), rfl⟩
    let k := prodCellEquiv 2 e
    (∀ s t : Fin 1 → ℝ, RelCWComplex.map (C := (univ : Set (X × Y))) 2 k
      (Fin.appendIsometryOfEq e.2 (s, t)) = (RelCWComplex.map 1 i s, RelCWComplex.map 1 j t)) ∧
    (RelCWComplex.map 1 i 0, RelCWComplex.map 1 j 0) ∉
      RelCWComplex.skeleton (univ : Set (X × Y)) 1 ∧
    RelCWComplex.cellFrontier (C := (univ : Set (X × Y))) 2 k =
      (RelCWComplex.cellFrontier 1 i ×ˢ closedCell 1 j) ∪
      (closedCell 1 i ×ˢ RelCWComplex.cellFrontier 1 j) := by
  intro e k
  let := countableProd (X := X) (Y := Y)
  refine ⟨countableProd_map_append e, ?_, countableProd_cellFrontier e⟩
  apply (RelCWComplex.disjoint_skeleton_openCell (C := (univ : Set (X × Y))) (j := k)
    (by norm_num : (1 : ℕ∞) < (2 : ℕ))).notMem_of_mem_right
  rw [countableProd_openCell]
  exact ⟨RelCWComplex.map_zero_mem_openCell 1 i, RelCWComplex.map_zero_mem_openCell 1 j⟩

-- Merely covering a Hausdorff space by increasing compact sets is not enough. Finite
-- subsets exhaust the rationals, but their traces would make every singleton open.
example : ∃ K : ℕ → Set ℚ, Monotone K ∧ (∀ n, IsCompact (K n)) ∧
    (⋃ n, K n) = univ ∧ ¬ IsCoherentWith (range K) := by
  let E := (countable_univ (α := ℚ)).finiteExhaustion
  refine ⟨E, OrderHomClass.mono E, fun n ↦ (E.finite n).isCompact, E.iUnion_eq, ?_⟩
  intro hc
  have ho : IsOpen ({0} : Set ℚ) := hc.isOpen_iff.mpr (by
    rintro _ ⟨n, rfl⟩; exact isOpen_discrete _)
  have he := Rat.interior_compact_eq_empty (isCompact_singleton (x := (0 : ℚ)))
  rw [ho.interior_eq] at he; exact singleton_ne_empty _ he

end MathlibExtTest.CountableCWProduct
