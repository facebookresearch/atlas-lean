/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests of the relative compression criterion
-/

open Metric Set ContinuousMap RelativeHomotopy

namespace MathlibExtTest.RelativeHomotopyCompression

variable {X : Type*} [TopologicalSpace X] {A : Set X} {n : ℕ}

local notation "𝔻" => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "∂𝔻" => (Set.ofPred fun z : 𝔻 ↦ ‖Subtype.val z‖ = 1)

-- A map whose image is already in A need not be constant, even on the boundary.
example {s : ∂𝔻} {x : A} (f : DiskMap s x) (hg : ∀ z, f.val z ∈ A) : f.toClass = 0 :=
  f.toClass_eq_zero_iff.mpr ⟨f.val, hg, HomotopicRel.refl _⟩

-- In particular, the compression yields an A-valued extension of the original boundary map.
example {s : ∂𝔻} {x : A} (f : DiskMap s x) (h : f.toClass = 0) :
    ∃ g : C(𝔻, A), ∀ z ∈ ∂𝔻, (g z : X) = f.val z := by
  obtain ⟨g, hg, ⟨H⟩⟩ := f.toClass_eq_zero_iff.mp h
  exact ⟨(⟨fun z ↦ ⟨g z, hg z⟩, g.continuous.subtype_mk hg⟩ : C(𝔻, A)), fun _ hz ↦ (H.fst_eq_snd hz).symm⟩

-- In degree one, endpoints in different path components of A obstruct triviality.
example {s y : ∂𝔻} {x : A} (f : DiskMap s x)
    (h : ¬ Joined (⟨f.val s, f.property.1 s.2⟩ : A) ⟨f.val y, f.property.1 y.2⟩) :
    f.toClass ≠ 0 := by
  intro hzero
  obtain ⟨g, hg, ⟨H⟩⟩ := f.toClass_eq_zero_iff.mp hzero
  let gA := (⟨fun z ↦ ⟨g z, hg z⟩, g.continuous.subtype_mk hg⟩ : C(𝔻, A))
  have : PathConnectedSpace 𝔻 := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPathConnected ⟨s.1, s.1.2⟩)
  have hs : gA s = ⟨f.val s, f.property.1 s.2⟩ := Subtype.ext (H.fst_eq_snd s.2).symm
  have hy : gA y = ⟨f.val y, f.property.1 y.2⟩ := Subtype.ext (H.fst_eq_snd y.2).symm
  apply h
  rw [← hs, ← hy]
  exact (PathConnectedSpace.joined s.val y.val).map gA.continuous

end MathlibExtTest.RelativeHomotopyCompression
