/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.InfiniteSphereSubcomplex

open EquatorialSphere Topology Set Metric

attribute [local instance] EquatorialSphere.decomposition

local notation "Z" => (univ : Set EquatorialSphere.limit)
local notation "SSub" => Topology.CWComplex.Subcomplex Z

example (A : Set EquatorialSphere.limit) : IsClosed A ↔ ∀ n, IsClosed (stage n ⁻¹' A) :=
  weak_closed A
example (n : ℕ) : IsClosedEmbedding (stage n) := stage_embedding n
example (n : ℕ) (p : EquatorialSphere.limit) : p ∈ range (stage n) ↔
    ∀ i, n < i → coordinates p i = 0 := range_stage n p
example (n : ℕ) : (Topology.CWComplex.skeleton Z n : Set _) = range (stage n) := skeleton_stage n
example (n : ℕ) (b : Bool) : Topology.CWComplex.closedCell (C := Z) n (index n b) =
    hemisphere n b := closed_cell n b
example (n : ℕ) : hemisphere (n + 1) true ∩ hemisphere (n + 1) false = range (stage n) := equator n
example (m n : ℕ) (h : m < n) : range (stage m) ⊆ hemisphere n false := lower_hemisphere h false
example (n : ℕ) (p : EquatorialSphere.limit) : p ∈ Topology.CWComplex.openCell (C := Z) n
    (index n false) ↔ p ∈ range (stage n) ∧ coordinates p n < 0 := open_cell_member n false p
example : Topology.CWComplex.FiniteType Z := finite_type

example (A : SSub) : ∃! u : Profile, (A : Set _) = u.carrier := unique_profile A
example : (classification .empty : Set EquatorialSphere.limit) = ∅ := classification_carrier _
example : (classification .whole : Set EquatorialSphere.limit) = univ := classification_carrier _
example (n : ℕ) : (classification (.last n none) : Set _) = range (stage n) :=
  classification_carrier _
example (n : ℕ) (b : Bool) : (classification (.last n (some b)) : Set _) = hemisphere n b :=
  classification_carrier _
example (n : ℕ) : classification (.last n none) = Topology.CWComplex.skeleton Z n :=
  sphere_profile n
example (n : ℕ) : ¬classification (.last n (some true)) ≤ classification (.last n (some false)) :=
  fun h ↦ by simpa [Profile.Below] using (classification_le _ _).mp h
example (m n : ℕ) (h : m < n) : classification (.last m none) ≤
    classification (.last n (some true)) := (classification_le _ _).mpr (.inl h)
example (n : ℕ) : Nat.card {A : SSub // A ≤ Topology.CWComplex.skeleton Z n} = 1 + 3 * (n + 1) :=
  finite_stage_count n
example : Nat.card {A : SSub // A ≤ Topology.CWComplex.skeleton Z 0} = 4 := finite_stage_count 0
example : Nat.card {A : SSub // A ≤ Topology.CWComplex.skeleton Z 1} = 7 := finite_stage_count 1
example (n : ℕ) (j : Fin (n + 1)) (b : Bool) :
    ((boundedClassification n (some (j, some b))).val : Set _) = hemisphere j.val b :=
  bounded_nonempty n j (some b)

example (A : SSub) : (A : Set EquatorialSphere.limit) = univ ↔
    ∀ k : ℕ, ∃ n > k, ∃ b : Bool, index n b ∈ A.I n := unbounded_cells A
example (n : ℕ) : Nat.card (Topology.CWComplex.cell Z n) = 2 := (skeletal_cells n).1
example (A : Set EquatorialSphere.limit) : (∃ B : SSub, (B : Set _) = A) ↔
    A = ∅ ∨ A = univ ∨ (∃ n, A = range (stage n)) ∨ ∃ n b, A = hemisphere n b :=
  subcomplex_carriers A
