/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactness.BoxProduct
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

open Set Function TopologicalSpace

namespace BoxProductTest

-- In the ordinary product the two constant sequences are joined; in the box they are not.
example : Joined (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ 1) ∧
    ¬ @Joined _ (BoxProduct.topology (fun _ : ℕ ↦ ℝ)) (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨Joined.pi (fun _ ↦ PathConnectedSpace.joined _ _),?_⟩
  rw [BoxProduct.joined_iff]; rintro ⟨_,h⟩; exact infinite_univ (α := ℕ) (by simpa using h)

-- For compact disconnected sources finitely many tails does not mean one tail. These two
-- points differ at EVERY coordinate, yet form a compact set in the box topology.
example : let K : Set (ℕ → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}
    @IsCompact _ (BoxProduct.topology (fun _ : ℕ ↦ ℝ)) K ∧
    ¬ ∃ D : Finset ℕ, ∀ a ∈ K, ∀ b ∈ K, ∀ i ∉ D, a i = b i := by
  dsimp only
  constructor
  · let : TopologicalSpace (ℕ → ℝ) := BoxProduct.topology (fun _ : ℕ ↦ ℝ)
    exact ((finite_singleton _).insert _).isCompact
  · rintro ⟨D,h⟩; obtain ⟨n,hn⟩ := infinite_univ.exists_notMem_finset D
    exact zero_ne_one (h _ (Or.inl rfl) _ (Or.inr rfl) n hn.2)

-- Positive intervals shrinking to a point in width do not make an infinite rectangle
-- box-compact. The identical set is compact in the ordinary product topology.
example (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    let U := fun n ↦ Icc (0 : ℝ) (r n)
    IsCompact (univ.pi U) ∧ ¬ @IsCompact _ (BoxProduct.topology (fun _ : ℕ ↦ ℝ)) (univ.pi U) := by
  dsimp only; refine ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc,?_⟩
  have hn : (univ.pi fun n ↦ Icc (0 : ℝ) (r n)).Nonempty := ⟨fun _ ↦ 0,
    mem_univ_pi.mpr fun n ↦ ⟨le_rfl,(hr n).le⟩⟩
  intro h; have hf := ((BoxProduct.rectangle_iff _ hn).mp h).2
  apply infinite_univ (α := ℕ); apply hf.subset; intro n _
  exact ⟨0,⟨le_rfl,(hr n).le⟩,r n,⟨(hr n).le,le_rfl⟩,(hr n).ne⟩

-- Finite intervals of coordinates can move independently along real paths.
example (D : Finset ℕ) : @Joined _ (BoxProduct.topology (fun _ : ℕ ↦ ℝ)) (fun _ ↦ 0)
    (fun n ↦ if n ∈ D then (1 : ℝ) else 0) := by
  apply (BoxProduct.joined_iff _ _).mpr
  exact ⟨fun _ ↦ PathConnectedSpace.joined _ _,D.finite_toSet.subset fun n hn ↦ by aesop⟩

-- The Sierpiński example is outside the T₁ hypothesis: an open neighborhood of False
-- cannot omit True. In particular the singleton {True} is not closed.
example : ¬ T1Space Prop := by
  intro h
  have hn := (isClosed_singleton (X := Prop) (x := True)).isOpen_compl.mem_nhds
    (show False ∈ ({True} : Set Prop)ᶜ by simp)
  rw [nhds_false, Filter.mem_top] at hn
  exact (show True ∉ ({True} : Set Prop)ᶜ by simp) (hn ▸ mem_univ True)

end BoxProductTest
