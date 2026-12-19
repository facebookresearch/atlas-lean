/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ClusterDepth
import Mathlib.Data.List.Range

/-! Exact examples for symmetric clusters, terminal worlds, unbounded depth and bimodal depth. -/

open Cslib.Modal.ClusterDepth

private def forward (x y : Bool) : Prop := x = false ∧ y = true

private def backward (x y : Bool) : Prop := forward y x

-- A pair of worlds in the same cluster contributes no strict edge.
example : pointDepth (fun (_ _ : Bool) => True) false = 0 := by
  apply (pointDepth_eq_natCast_iff _ _ 0).2
  refine ⟨⟨[], rfl, List.isChain_singleton false⟩, ?_⟩
  rintro ⟨tail, hlen, hc⟩
  cases tail with
  | nil => simp at hlen
  | cons y ys =>
    have h := (List.isChain_cons_cons.mp hc).1
    exact h.2 trivial

-- The starting vertex is not counted as an edge.
example : HasStrictPath (fun x y : Fin 3 => x < y) 0 2 := by
  refine ⟨[1, 2], rfl, ?_⟩
  rw [List.isChain_cons_cons, List.isChain_pair]
  unfold StrictStep
  decide

private theorem no_two_forward {x y z : Bool} (hxy : forward x y) (hyz : forward y z) : False := by
  have h : true = false := hxy.2.symm.trans hyz.1
  cases h

private theorem no_two_backward {x y z : Bool} (hxy : backward x y) (hyz : backward y z) : False :=
  no_two_forward hyz hxy

private theorem depth_one_of_no_two_steps {R : Bool → Bool → Prop} {x : Bool}
    (hR : ∀ ⦃a b c⦄, R a b → R b c → False) (hp : HasStrictPath R x 1) : frameDepth R = 1 := by
  apply le_antisymm
  · unfold frameDepth pointDepth
    refine iSup_le fun y => iSup_le fun m => ENat.natCast_le_natCast.mpr ?_
    rcases m.property with ⟨tail, hlen, hc⟩
    rw [← hlen]
    cases tail with
    | nil => decide
    | cons u rest =>
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons v rest =>
        have h₁ := List.isChain_cons_cons.mp hc
        have h₂ := List.isChain_cons_cons.mp h₁.2
        exact False.elim (hR h₁.1.1 h₂.1.1)
  · exact ((natCast_le_pointDepth_iff R x 1).mpr hp).trans (le_iSup (pointDepth R) x)

private theorem forward_has_path : HasStrictPath forward false 1 := by
  refine ⟨[true], rfl, List.isChain_pair.mpr ?_⟩
  unfold StrictStep forward
  decide

private theorem backward_has_path : HasStrictPath backward true 1 := by
  refine ⟨[false], rfl, List.isChain_pair.mpr ?_⟩
  unfold StrictStep backward forward
  decide

example : pointDepth forward false = 1 := by
  apply (pointDepth_eq_natCast_iff _ _ 1).2
  refine ⟨forward_has_path, fun hp => ?_⟩
  have h := (natCast_le_pointDepth_iff forward false 2).mpr hp
  have hb : pointDepth forward false ≤ 1 :=
    (le_iSup (pointDepth forward) false).trans_eq (depth_one_of_no_two_steps
      @no_two_forward forward_has_path)
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (h.trans hb)

-- The two relations achieve their depths at different starts.
example : bimodalDepth forward backward = 1 := by
  rw [bimodalDepth, depth_one_of_no_two_steps @no_two_forward forward_has_path,
    depth_one_of_no_two_steps @no_two_backward backward_has_path, min_self]

example : pointDepth (fun x y : ℕ => x < y) 0 = ⊤ := by
  apply (pointDepth_eq_top_iff _ _).2
  intro n
  refine ⟨List.range' 1 n, List.length_range', ?_⟩
  have hr : 0 :: List.range' 1 n = List.range (n + 1) := by
    simp only [List.range_succ_eq_map, List.range'_eq_map_range, Nat.one_add]
  rw [hr, List.isChain_range_succ]
  intro m _
  exact ⟨Nat.lt_succ_self m, not_lt_of_ge (Nat.le_succ m)⟩
