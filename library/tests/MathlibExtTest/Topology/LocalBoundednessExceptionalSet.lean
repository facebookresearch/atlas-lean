/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.LocalBoundednessExceptionalSet
import Mathlib.Topology.Baire.CompleteMetrizable

open Set Filter MathlibExt.LocalBoundedness
open scoped Topology

-- Every nonempty open set contains an open patch on which all members have one bound.
example {X E ι : Type*} [TopologicalSpace X] [BaireSpace X] [SeminormedAddGroup E]
    {f : ι → X → E} (hf : ∀ i, Continuous (f i)) (hb : ∀ x, ∃ M : ℝ, ∀ i, ‖f i x‖ ≤ M)
    {V : Set X} (hV : IsOpen V) (hV' : V.Nonempty) :
    ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ∃ M : ℝ, ∀ y ∈ W, ∀ i, ‖f i y‖ ≤ M := by
  obtain ⟨x, hxV, M, hM⟩ :=
    (open_dense_common_local_bound hf hb).2.inter_open_nonempty V hV hV'
  obtain ⟨T, hT, htOpen, hxT⟩ := mem_nhds_iff.mp hM
  exact ⟨V ∩ T, inter_subset_left, hV.inter htOpen, ⟨x, hxV, hxT⟩,
    M, fun y hy i ↦ hT hy.2 i⟩

-- One prescribed failure: no neighborhood of zero has a common bound, but every other point does.
example : ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ x, ∀ᶠ n in atTop, f n x = 0) ∧
    ∀ x, (¬∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, ‖f n y‖ ≤ M) ↔ x = 0 := by
  obtain ⟨f, hf, _, hz, hs⟩ := (closed_nowhereDense_iff_local_bound_failure {(0 : ℝ)}).mp
    ⟨isClosed_singleton, isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton _)⟩
  refine ⟨f, hf, hz, fun x ↦ ?_⟩
  exact Iff.symm (Set.ext_iff.mp hs x)

-- The closed interval [0,1] cannot be the whole exceptional set: its interior is nonempty.
example : ¬∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧
    (∀ x, ∀ᶠ n in atTop, f n x = 0) ∧
    Icc (0 : ℝ) 1 = {x | ¬∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, ‖f n y‖ ≤ M} := by
  intro H
  have hnd := ((closed_nowhereDense_iff_local_bound_failure _).mpr H).2
  have hi := isClosed_Icc.isNowhereDense_iff.mp hnd
  rw [interior_Icc] at hi
  exact (Set.nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1)).ne_empty hi
