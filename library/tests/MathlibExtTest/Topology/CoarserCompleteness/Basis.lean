/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CoarserCompleteness.Basis

/-! A singleton test, and the coarsening that leaves the topology unchanged. -/

open Topology Set CoarserCompleteness
open scoped Pointwise

example (F : Set ℤ) (hf : F.Finite) : ∃ x : ℤ, x ∉ F := by
  have h : ¬ Covered (range fun x : ℤ => (1 : ℤ) • x) ({0} - {0}) := by
    rintro ⟨t, ht, h⟩
    have := (ht.add ((finite_singleton (0 : ℤ)).sub (finite_singleton _))).subset h
    simp at this
    exact Set.infinite_univ this
  obtain ⟨x, hx⟩ := avoid {()} (finite_singleton _) (fun _ => 1) (fun _ => {(0 : ℤ)})
    (fun _ _ => h) (fun _ => F) (fun _ _ => hf)
  exact ⟨x, fun e => hx () rfl (by simpa using add_mem_add e (mem_singleton (0 : ℤ)))⟩

example {G : Type*} [AddCommGroup G] [τ : TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] : ∃ σ : TopologicalSpace G, τ ≤ σ ∧ @nhds G σ 0 = @nhds G τ 0 := by
  obtain ⟨σ, _, h, _, hb⟩ := coarsen (fun _ : Unit => {(0 : G)}) (by simp)
    (by simp) (by simp) (by simp) (by
      intro x hx
      by_contra hn
      have := hx {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hn)) ()
      simp at this)
  refine ⟨σ, h, Filter.ext fun A => ?_⟩
  rw [hb]
  simp only [Set.add_singleton, add_zero, image_id', exists_const]
  exact ⟨fun ⟨_, hu, hsub⟩ => Filter.mem_of_superset hu hsub, fun ha => ⟨A, ha, Subset.rfl⟩⟩
