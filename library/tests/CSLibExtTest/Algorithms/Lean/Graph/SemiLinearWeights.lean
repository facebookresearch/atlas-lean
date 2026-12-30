/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.SemiLinearWeights

/-! # Boundary cases for semi-linear marker weights -/

open SimpleGraph Cslib.Algorithms.Lean.MinimumSpanningTree

-- A cheap enclosing edge invalidates semi-linearity in the identity order.
example : ¬ IsSemiLinearWeight (Equiv.refl (Fin 3))
    (fun e ↦ if e = s(0, 2) then 0 else 1) := by
  intro h
  have bad := h (a := 0) (i := 0) (j := 1) (b := 2) le_rfl (by decide) (by decide)
  norm_num at bad

-- Negative ties can give distinct minimum spanning trees on the same markers.
example : ¬ ∃! T : SimpleGraph (Fin 3), IsMinimumSpanningTree (G := ⊤) (fun _ ↦ -1) T := by
  intro hu
  have h (σ : Equiv.Perm (Fin 3)) : IsSemiLinearWeight σ (fun _ ↦ -1) :=
    fun _ _ _ _ _ _ _ ↦ le_rfl
  have he := hu.unique ((h (Equiv.refl _)).isMinimumSpanningTree (by decide))
    ((h (Equiv.swap 0 1)).isMinimumSpanningTree (by decide))
  have ha : ((pathGraph 3).comap (Equiv.refl (Fin 3))).Adj 1 2 := by
    simp [pathGraph_adj]
  rw [he] at ha
  simp [comap_adj, pathGraph_adj, Equiv.swap_apply_def] at ha

-- On a singleton, uniqueness holds even when the sole diagonal weight is arbitrary.
example (w : Sym2 (Fin 1) → ℝ) :
    (fromRel fun i j : Fin 1 ↦
      (Cslib.Algorithms.Lean.Prim.prim (Cslib.Algorithms.Lean.MetricTSP.completeAdjacency 1)
        w 0).ret[j] = some i) = (pathGraph 1).comap (Equiv.refl (Fin 1)) := by
  have h : IsSemiLinearWeight (Equiv.refl (Fin 1)) w := by
    intro a i j b _ hij _
    exact (hij.ne (Subsingleton.elim _ _)).elim
  have hu : ∃! T, IsMinimumSpanningTree (G := ⊤) (fun e ↦ w e.val) T :=
    ⟨_, h.isMinimumSpanningTree (by decide), fun _ _ ↦ Subsingleton.elim _ _⟩
  exact (h.prim_marker_order hu 0).1
