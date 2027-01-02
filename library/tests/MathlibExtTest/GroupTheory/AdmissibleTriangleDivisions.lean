/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AdmissibleTriangleDivisions

/-!
# Tests for admissible triangle divisions

* The triangles `123, 124, 135, 146, 156, 236, 245, 256, 345, 346` and the other ten triangles form
  an admissible triangle division, written in either order.
* The ten triangles through `1` and the other ten satisfy every condition except the one on
  tetrahedra: the tetrahedron `1234` has three of its triangles through `1`. So they do not form an
  admissible triangle division.
* A pair with an empty set is not an admissible triangle division.
-/

open MathlibExt.GroupTheory

-- One set of an admissible triangle division.
local notation "c₀" => ({{1, 2, 3}, {1, 2, 4}, {1, 3, 5}, {1, 4, 6}, {1, 5, 6}, {2, 3, 6},
  {2, 4, 5}, {2, 5, 6}, {3, 4, 5}, {3, 4, 6}} : Finset (Finset ℕ))

-- The other ten triangles.
local notation "c₁" => ({{1, 2, 5}, {1, 2, 6}, {1, 3, 4}, {1, 3, 6}, {1, 4, 5}, {2, 3, 4},
  {2, 3, 5}, {2, 4, 6}, {3, 5, 6}, {4, 5, 6}} : Finset (Finset ℕ))

-- The ten triangles through `1`.
local notation "d₀" => ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 4}, {1, 3, 5},
  {1, 3, 6}, {1, 4, 5}, {1, 4, 6}, {1, 5, 6}} : Finset (Finset ℕ))

-- The ten triangles that miss `1`.
local notation "d₁" => ({{2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6}, {2, 5, 6},
  {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6}} : Finset (Finset ℕ))

example : s(c₀, c₁) ∈ admissibleTriangleDivisions :=
  mem_admissibleTriangleDivisions.mpr (by decide)

example : s(c₁, c₀) ∈ admissibleTriangleDivisions :=
  mem_admissibleTriangleDivisions.mpr (by decide)

example : Disjoint d₀ d₁ ∧ (d₀).card = 10 ∧ (d₁).card = 10 ∧
    d₀ ∪ d₁ = (Finset.Icc 1 6).powersetCard 3 ∧
    ∀ s ∈ (Finset.Icc 1 6).powersetCard 3, ∀ t ∈ (Finset.Icc 1 6).powersetCard 3,
      Disjoint s t → s ∈ d₀ ∧ t ∈ d₁ ∨ s ∈ d₁ ∧ t ∈ d₀ := by
  decide

example : ((({1, 2, 3, 4} : Finset ℕ).powersetCard 3).filter (· ∈ d₀)).card = 3 := by
  decide

example : s(d₀, d₁) ∉ admissibleTriangleDivisions := by
  rw [mem_admissibleTriangleDivisions]
  decide

example : s(∅, (Finset.Icc 1 6).powersetCard 3) ∉ admissibleTriangleDivisions := by
  rw [mem_admissibleTriangleDivisions]
  simp
