/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.Fell
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

open Topology TopologicalSpace Set Filter
open scoped OnePoint

namespace FellTest

attribute [local instance] Fell.topology

-- The finite part disappears at infinity; it does not leave a residual point of ℕ.
private lemma escaping : Tendsto (fun n : ℕ ↦ ({n} : Closeds ℕ)) atTop (𝓝 ⊥) := by
  obtain ⟨p, hp, hi, hs, _⟩ := Fell.singleton_boundary (X := ℕ)
  have he : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  rw [← hi]
  exact ((hp.continuous.tendsto _).comp he).congr hs

-- Unlike the empty Vietoris compact, the empty Fell closed set here is not isolated.
example : ¬ IsOpen ({⊥} : Set (Closeds ℕ)) := by
  intro ho
  obtain ⟨n, hn⟩ := (escaping.eventually (ho.mem_nhds (mem_singleton _))).exists
  have he : ({n} : Closeds ℕ) = ⊥ := hn
  have hm : n ∈ ({n} : Closeds ℕ) := rfl
  rw [he] at hm; exact hm

-- A constant point map is continuous and closed, but properness cannot be dropped.
example : Continuous (fun _ : ℕ ↦ ()) ∧ IsClosedMap (fun _ : ℕ ↦ ()) ∧
    ¬ Continuous (fun F : Closeds ℕ ↦ Closeds.closure ((fun _ : ℕ ↦ ()) '' (F : Set ℕ))) := by
  refine ⟨continuous_const, fun _ _ ↦ isClosed_discrete _, ?_⟩
  rw [Fell.image_continuous_iff]
  intro h
  have hk := h.isCompact_preimage (isCompact_univ (X := Unit))
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℕ)
    (isCompact_univ_iff.mp (by simpa using hk))

-- The proper successor shifts all the escaping singletons and still maps their limit to ∅.
example : Continuous (fun F : Closeds ℕ ↦ Closeds.closure (Nat.succ '' (F : Set ℕ))) ∧
    Tendsto (fun n : ℕ ↦ ({n+1} : Closeds ℕ)) atTop (𝓝 ⊥) := by
  refine ⟨Fell.image_continuous_iff _ |>.mpr ?_, escaping.comp (tendsto_add_atTop_nat 1)⟩
  exact (isProperMap_iff_isClosedMap_of_inj continuous_of_discreteTopology Nat.succ_injective).mpr
    fun _ _ ↦ isClosed_discrete _

-- Check what the compact model does to both the empty and the total closed set.
example : ∃ e : Closeds ℕ ≃ₜ {K : Compacts (OnePoint ℕ) // (∞ : OnePoint ℕ) ∈ K},
    ((e ⊥).val : Set (OnePoint ℕ)) = {∞} ∧ ((e ⊤).val : Set (OnePoint ℕ)) = univ := by
  obtain ⟨e, he⟩ := Fell.marked_model (X := ℕ)
  refine ⟨e, ?_, ?_⟩ <;> rw [he] <;> simp

end FellTest
