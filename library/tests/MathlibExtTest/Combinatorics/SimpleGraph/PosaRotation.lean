/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PosaRotation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph SimpleGraph.Posa

-- Start with the path 0–1–2–3–4 and add the two chords 0–2 and 1–4.
private def links (x y : Fin 5) : Prop := x.val + 1 = y.val ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 4)
private abbrev H := fromRel links
private instance : DecidableRel H.Adj := fun x y => by unfold H fromRel links; infer_instance
private def path : H.Walk 0 4 := Walk.ofSupport [0, 1, 2, 3, 4] (by decide) (by decide)

-- After the first turn 3 is still not the mobile endpoint. The second turn at 4
-- produces endpoint 3; vertex 4 remains fixed even when it is the pivot.
example : (replay path [2]).map (fun z => z.2.support) = some [1, 0, 2, 3, 4] := by decide +kernel
example : (replay path [2, 4]).map (fun z => z.2.support) = some [3, 2, 0, 1, 4] := by
  decide +kernel
example : (replay path [4]).isNone := by decide +kernel
example : (3 : Fin 5) ∈ ends path := by
  let q : H.Walk 3 4 := Walk.ofSupport [3, 2, 0, 1, 4] (by decide) (by decide)
  have ok : replay path [2, 4] = some ⟨3, q⟩ := by decide +kernel
  exact ⟨q, (replay_sound path [2, 4] ok).1⟩


-- On a shorter initial path, rotation at 2 exposes vertex 1 to the outside vertex 4.
private def initial : H.Walk 0 3 := Walk.ofSupport [0, 1, 2, 3] (by decide) (by decide)
private def turned : H.Walk 1 3 := Walk.ofSupport [1, 0, 2, 3] (by decide) (by decide)
private theorem extra : H.Adj 4 1 := by decide
example : (turned.cons extra).IsPath ∧ (turned.cons extra).length = initial.length + 1 := by
  apply extend_rotated (Q := turned)
  · apply (replay_sound initial [2] (z := ⟨1, turned⟩) (by decide +kernel)).1
  · rw [Walk.isPath_def]; decide +kernel
  · decide +kernel

-- Without maximality, 4 is an external neighbor of a mobile endpoint but lies on no
-- edge of the original path. The one-step extension above is precisely this obstruction.
example : (1 : Fin 5) ∈ ends initial ∧ (4 : Fin 5) ∉ ends initial ∧ H.Adj 1 4 ∧
    (∀ z : Fin 5, s(4,z) ∉ initial.edges) := by
  have rot := (replay_sound initial [2] (z := ⟨1, turned⟩) (by decide +kernel)).1
  refine ⟨⟨turned, rot⟩, ?_, extra.symm, by decide +kernel⟩
  rintro ⟨Q, hQ⟩
  have out : (4 : Fin 5) ∉ initial.support := by decide +kernel
  exact out ((support_perm hQ).subset Q.start_mem_support)

-- Two triangles connected by the single bridge 2–3 expand every singleton by two,
-- but not every two-element set. They satisfy the precise non-Hamiltonian booster
-- theorem, without meeting Dirac's minimum-degree threshold of three.
private def halves (x y : Fin 6) : Prop := (x < 3 ↔ y < 3) ∨ (x = 2 ∧ y = 3)
private abbrev bar := fromRel halves
private instance : DecidableRel bar.Adj := fun x y => by unfold bar fromRel halves; infer_instance
example : checkExpansion bar 1 = true ∧ checkExpansion bar 2 = false := by decide +kernel
private theorem noCycle : ¬bar.IsHamiltonian := by
  apply IsBridge.not_isHamiltonian (e := s((2 : Fin 6), 3))
  rw [isBridge_iff]; decide +kernel
example : 4 ≤ 2 * (boosters bar).card :=
  booster_bound bar (by decide +kernel) noCycle (k := 1) (by decide)
    ((checkExpansion_spec bar 1).mp (by decide +kernel))
private def spanning : bar.Walk 0 5 := Walk.ofSupport [0, 1, 2, 3, 4, 5] (by decide) (by decide)
example : s((0 : Fin 6), 5) ∈ boosters bar := by
  apply endpoint_booster bar (by decide +kernel) noCycle (P := spanning) _ (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]; decide +kernel
  · intro u v q simple
    have h := simple.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at h
    change q.length ≤ 5; omega
