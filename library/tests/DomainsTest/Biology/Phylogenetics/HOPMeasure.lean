/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.HOPMeasure

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open WantedExt.Biology.TreeChildHybridizationWanted (Network Arc Embeds DirectedPath Displays)
open Domains.Biology.Phylogenetics.HOPMeasure

-- The examples on HOP blocks and distances compute them with the module's private
-- `hopBlockEval` and `hopDistEval` (`hopBlock_eq_eval`, `hopDist_eq_eval`), which `decide` can
-- evaluate.

/-- A network whose arcs all increase the vertex number has no directed cycle. -/
private lemma not_transGen_self {N : Network} (h : ∀ e ∈ N.arcs, e.1 < e.2) (v : ℕ) :
    ¬ Relation.TransGen (Arc N) v v := fun hv =>
  lt_irrefl v (Relation.transGen_minimal (r' := (· < ·)) (fun a b hab => h (a, b) hab) v v hv)

-- The tree of Figure 4 of the source, `(((a, b), e), (d, c))` with ranks `a ↦ 0, …, e ↦ 4`, has
-- the HOP vector `[1, 3, 5, 2, 1̲, 2̲, 4, 3̲, 4̲, 5̲]` of the source, each label lowered by one.
example : hopVector 1 (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4))
    (.node (.leaf 3) (.leaf 2)) : PlaneTree (Fin 5)) =
      [.inl 0, .inl 2, .inl 4, .inl 1, .inr 0, .inr 1, .inl 3, .inr 2, .inr 3, .inr 4] := by
  unfold hopVector
  rw [hopBlock_eq_eval]
  decide

-- The same tree has the P2V vector `[0, 1, 4, 3, 7]` of Figure 3 of the source, with the labels of
-- coordinates `2` to `4` lowered by one.
example : p2vVector (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4))
    (.node (.leaf 3) (.leaf 2)) : PlaneTree (Fin 5)) 1 = ![0, 1, 3, 2, 6] := by
  decide

-- On two taxa the two planar trees have HOP and P2V measure `0`.
example : hopMeasure (.node (.leaf 0) (.leaf 1) : PlaneTree (Fin 2)) (.node (.leaf 1) (.leaf 0)) =
    0 :=
  Nat.le_zero.mp ((Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))).trans
    (hopDist_eq_eval ▸ (by decide : hopDistEval 1 (.node (.leaf 0) (.leaf 1) : PlaneTree (Fin 2))
      (.node (.leaf 1) (.leaf 0)) ≤ 0)))

example : p2vMeasure (.node (.leaf 0) (.leaf 1) : PlaneTree (Fin 2)) (.node (.leaf 1) (.leaf 0)) =
    0 := by
  decide

-- The two caterpillars `(((x₁, x₂), x₃), x₄)` and `(((x₁, x₃), x₂), x₄)` have HOP measure `1`.
example :
    let A : PlaneTree (Fin 4) := .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
    let B : PlaneTree (Fin 4) := .node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)
    hopMeasure A B = 1 := by
  intro A B
  have hle : ∃ σ : Equiv.Perm (Fin 4), hopDist σ A B ≤ 1 :=
    hopDist_eq_eval ▸ (by decide : ∃ σ : Equiv.Perm (Fin 4), hopDistEval σ A B ≤ 1)
  have hge : ∀ σ : Equiv.Perm (Fin 4), 1 ≤ hopDist σ A B :=
    hopDist_eq_eval ▸ (by decide : ∀ σ : Equiv.Perm (Fin 4), 1 ≤ hopDistEval σ A B)
  obtain ⟨σ, hσ⟩ := hle
  refine le_antisymm
    ((Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))).trans hσ)
    (Finset.le_min' _ _ _ fun d hd => ?_)
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hd
  exact hge τ

-- The tree on two taxa, as a network with root `0`, vertex `1` and leaves `2, 3`, displays both
-- planar trees with no reticulation, so their hybrid number is `0`.
example : hybridNumber (.node (.leaf 0) (.leaf 1) : PlaneTree (Fin 2))
    (.node (.leaf 1) (.leaf 0)) = 0 := by
  let N : Network := ⟨4, 0, [(0, 1), (1, 2), (1, 3)], [2, 3]⟩
  have hN : IsBinaryNetwork 2 N := by
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      fun v _ => not_transGen_self (by decide) v, by decide, by decide, by decide, by decide,
      by decide⟩
  have hp : ∀ u v, DirectedPath N u v [u, v] ↔ (u, v) ∈ N.arcs ∧ u ≠ v := by
    intro u v
    simp [DirectedPath, Arc, and_comm]
  have e₁ : Displays N (.node (.leaf 0) (.leaf 1)) :=
    ⟨1, _, Embeds.node _ _ 1 2 3 [1, 2] [1, 3] ∅ ∅ (Embeds.leaf 0 2 rfl) (Embeds.leaf 1 3 rfl)
      ((hp 1 2).2 (by decide)) ((hp 1 3).2 (by decide)) (by decide)⟩
  have e₂ : Displays N (.node (.leaf 1) (.leaf 0)) :=
    ⟨1, _, Embeds.node _ _ 1 3 2 [1, 3] [1, 2] ∅ ∅ (Embeds.leaf 1 3 rfl) (Embeds.leaf 0 2 rfl)
      ((hp 1 3).2 (by decide)) ((hp 1 2).2 (by decide)) (by decide)⟩
  exact Nat.le_zero.mp (Nat.sInf_le ⟨N, hN, e₁, e₂, by decide⟩)

-- A network with one reticulation, the vertex `5` with parents `2` and `4`, displays both
-- caterpillars `(((x₁, x₂), x₃), x₄)` and `(((x₁, x₃), x₂), x₄)`, so their hybrid number is at most
-- `1`; the taxa `x₁, …, x₄` sit at the vertices `6, …, 9`.
example : hybridNumber (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3) :
    PlaneTree (Fin 4)) (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)) ≤ 1 := by
  let N : Network := ⟨10, 0, [(0, 1), (1, 2), (1, 9), (2, 3), (2, 5), (3, 4), (3, 8), (4, 6),
    (4, 5), (5, 7)], [6, 7, 8, 9]⟩
  have hN : IsBinaryNetwork 4 N := by
    refine ⟨by decide, by decide, by decide, by decide, by decide,
      fun v _ => not_transGen_self (by decide) v, by decide, by decide, by decide, by decide,
      by decide⟩
  have e₁ : Displays N (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) :=
    ⟨1, _, Embeds.node _ _ 1 3 9 [1, 2, 3] [1, 9] _ ∅
      (Embeds.node _ _ 3 4 8 [3, 4] [3, 8] _ ∅
        (Embeds.node _ _ 4 6 7 [4, 6] [4, 5, 7] ∅ ∅ (Embeds.leaf 0 6 rfl) (Embeds.leaf 1 7 rfl)
          (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N]) (by decide))
        (Embeds.leaf 2 8 rfl) (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N])
        (by decide))
      (Embeds.leaf 3 9 rfl) (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N])
      (by decide)⟩
  have e₂ : Displays N (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)) :=
    ⟨1, _, Embeds.node _ _ 1 2 9 [1, 2] [1, 9] _ ∅
      (Embeds.node _ _ 2 3 7 [2, 3] [2, 5, 7] _ ∅
        (Embeds.node _ _ 3 6 8 [3, 4, 6] [3, 8] ∅ ∅ (Embeds.leaf 0 6 rfl) (Embeds.leaf 2 8 rfl)
          (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N]) (by decide))
        (Embeds.leaf 1 7 rfl) (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N])
        (by decide))
      (Embeds.leaf 3 9 rfl) (by simp [DirectedPath, Arc, N]) (by simp [DirectedPath, Arc, N])
      (by decide)⟩
  exact Nat.sInf_le ⟨N, hN, e₁, e₂, by decide⟩
