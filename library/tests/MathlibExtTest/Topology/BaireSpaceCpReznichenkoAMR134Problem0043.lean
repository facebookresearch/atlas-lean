/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.BaireSpaceCpReznichenkoAMR134Problem0043

/-!
# Disjoint blocks of positive functions approximating zero on finite sets
-/

open MathlibExt.Topology.SelectionPrinciplesShared
open MathlibExt.Topology.BaireSpaceCpReznichenkoAMR134Problem0043Wanted
open Set Filter Topology

example :
    ∃ F : ℕ → Finset (Cp (ℕ → ℕ)),
      (∀ n, ∀ g ∈ F n, ∀ x, 0 < g.val x) ∧
      (∀ m n, ∀ g ∈ F m, g ∈ F n → m = n) ∧
      ∀ S : Finset (ℕ → ℕ), ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ g ∈ F n, ∀ x ∈ S, g.val x < ε := by
  let A := {g : Cp (ℕ → ℕ) | ∀ x, 0 < g.val x}
  let c : ℝ → Cp (ℕ → ℕ) := fun r => ⟨fun _ => r, continuous_const⟩
  have hc : Continuous c := (continuous_pi fun _ => continuous_id).subtype_mk _
  have hz : cpZero (ℕ → ℕ) ∈ closure A \ A := by
    refine ⟨?_, fun h => (lt_irrefl (0 : ℝ)) (h 0)⟩
    have h : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact le_rfl
    have hm : MapsTo c (Ioi 0) A := fun _ hr _ => hr
    exact hm.closure hc h
  obtain ⟨F, hF, hd, hlim⟩ := baireSpaceCpReznichenko_holds A _ hz
  refine ⟨F, fun n _ hg => hF n hg, ?_, ?_⟩
  · intro m n g hm hn
    exact of_not_not fun h => Finset.disjoint_left.mp (hd h) hm hn
  intro S ε hε
  let V := {g : Cp (ℕ → ℕ) | ∀ x ∈ S, g.val x < ε}
  have hv : V ∈ 𝓝 (cpZero (ℕ → ℕ)) := by
    change ∀ᶠ g in 𝓝 (cpZero (ℕ → ℕ)), ∀ x ∈ S, g.val x < ε
    rw [eventually_all_finset]
    intro x _
    have he : Continuous fun g : Cp (ℕ → ℕ) => g.val x :=
      (continuous_apply x).comp continuous_subtype_val
    exact he.continuousAt (gt_mem_nhds hε)
  exact hlim V hv
