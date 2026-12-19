/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionedGraphIsomorphismMemNP

/-!
# Partitioned graph isomorphism: endpoint consistency, empty parts and isolated vertices
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionedGraphIsomorphism

-- A path maps to a matching in two parts. In one part its middle vertex cannot have two images.
example :
    let E := [(0, 1), (1, 2)]
    let F := [(1, 0), (3, 2)]
    let rows := fun k : ℕ => [(0, (0, 1), (0, 1)), (0, (1, 0), (1, 0)),
      (k, (1, 2), (2, 3)), (k, (2, 1), (3, 2))]
    check E F 2 (rows 1) = true ∧ check E F 2 (rows 0) = false := by
  decide

-- Both orientations are needed, and the same edge cannot occur in two different parts.
example :
    let r : Row := (0, (0, 1), (1, 0))
    let s : Row := (1, (0, 1), (1, 0))
    let test := check [(0, 1)] [(1, 0)] 2
    test [r] = false ∧ test [r, rev r] = true ∧ test [r, rev r, s, rev s] = false := by
  decide

-- Arbitrarily many empty parts are allowed, but isolated vertices still count.
example (n m K : ℕ) (hK : 0 < K) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      let x := bitEncode ((n, [], m, [], K) : PartitionedGraphIsomorphismInstance)
      (∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true) ↔ n = m := by
  obtain ⟨p, R, hp, h⟩ := partitionedGraphIsomorphism_mem_NP
  refine ⟨p, R, hp, ?_⟩
  dsimp only
  rw [← h]
  simp only [partitionedGraphIsomorphismDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, G, H, -, -, -, -, iso⟩
    obtain ⟨f⟩ := iso ⟨0, hK⟩
    exact Fin.equiv_iff_eq.mp ⟨f.toEquiv⟩
  · rintro rfl
    have hu : (⨆ _ : Fin K, (⊥ : SimpleGraph (Fin n))) =
        Cslib.Complexity.Karp.edgeGraph n [] := by
      ext x y
      simp [Cslib.Complexity.Karp.edgeGraph]
    exact ⟨by simp [WellFormed, hK], fun _ => ⊥, fun _ => ⊥,
      fun _ _ _ => disjoint_bot_left, hu, fun _ _ _ => disjoint_bot_left, hu,
      fun _ => ⟨SimpleGraph.Iso.refl⟩⟩
