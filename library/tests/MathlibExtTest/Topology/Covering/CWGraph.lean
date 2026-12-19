/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.CWGraph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

open Set Topology Metric Topology.CWComplex

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]
  {C : Set X} [CWComplex C] (hd : ∀ n, IsEmpty (cell C (n + 2)))

-- For each base edge and each lift of its midpoint, the lifted open edge projects bijectively
-- to that particular open cell, not merely to some open subset of the base graph.
example {p : E → X} (hp : IsCoveringMap p) :
    ∃ c : CWComplex (p ⁻¹' C), ∀ (i : cell C 1) (y : p ⁻¹' {RelCWComplex.map 1 i 0}),
      ∃ j : c.cell 1, c.map 1 j 0 = y.val ∧
        BijOn p (c.map 1 j '' ball (0 : Fin 1 → ℝ) 1) (openCell 1 i) := by
  obtain ⟨c, f, _, h⟩ := hp.exists_cwComplex_preimage_of_graph hd
  refine ⟨c, fun i y ↦ ?_⟩
  let j := (f 1).symm ⟨i, y⟩
  have heq : f 1 j = ⟨i, y⟩ := (f 1).apply_symm_apply _
  obtain ⟨h0, hproj⟩ := h 1 j
  rw [heq] at h0 hproj
  refine ⟨j, h0, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hproj t (ball_subset_closedBall ht)).symm⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
    rw [hproj _ (ball_subset_closedBall hs), hproj _ (ball_subset_closedBall ht)] at he
    exact congrArg (c.map 1 j) ((RelCWComplex.map 1 i).injOn
      (source_eq 1 i ▸ hs) (source_eq 1 i ▸ ht) he)
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hproj _ (ball_subset_closedBall hs)⟩

-- On the trivial double cover, the one-cells occur in pairs; the entire lifted edge,
-- including the two endpoints, has the sheet label selected at its centre.
example : ∃ c : CWComplex ((Prod.fst : X × Fin 2 → X) ⁻¹' C),
    ∃ d : c.cell 1 ≃ cell C 1 × Fin 2, ∀ j t, t ∈ closedBall (0 : Fin 1 → ℝ) 1 →
      c.map 1 j t = (RelCWComplex.map 1 (d j).1 t, (d j).2) := by
  let p : X × Fin 2 → X := Prod.fst
  have hp : IsCoveringMap p := by
    intro x
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin 2)
    let H : ↥(p ⁻¹' (univ : Set X)) ≃ₜ ↥(univ : Set X) × Fin 2 :=
      (Homeomorph.Set.univ (X × Fin 2)).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl _))
    exact ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, H, fun _ ↦ rfl⟩
  obtain ⟨c, f, _, h⟩ := hp.exists_cwComplex_preimage_of_graph hd
  let sheet (i : cell C 1) : p ⁻¹' {RelCWComplex.map 1 i 0} ≃ Fin 2 :=
    { toFun := fun y ↦ y.val.2
      invFun := fun k ↦ ⟨(_, k), rfl⟩
      left_inv := fun y ↦ Subtype.ext (Prod.ext (Eq.symm y.2) rfl)
      right_inv := fun _ ↦ rfl }
  let d := (f 1).trans ((Equiv.sigmaCongrRight sheet).trans (Equiv.sigmaEquivProd _ _))
  refine ⟨c, d, fun j t ht ↦ Prod.ext ((h 1 j).2 t ht) ?_⟩
  let D := closedBall (0 : Fin 1 → ℝ) 1
  have : ContractibleSpace D := (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let tag (s : D) := (c.map 1 j s.val).2
  have hc : Continuous tag := continuous_snd.comp (c.continuousOn 1 j).domRestrict
  have h0 : (0 : Fin 1 → ℝ) ∈ D := by simp [D]
  have he := (isPreconnected_range hc).subsingleton (mem_range_self (⟨t, ht⟩ : D))
    (mem_range_self (⟨0, h0⟩ : D))
  calc
    _ = (c.map 1 j 0).2 := he
    _ = ((f 1 j).2.val).2 := congrArg (fun a : X × Fin 2 ↦ a.2) (h 1 j).1
    _ = _ := rfl
