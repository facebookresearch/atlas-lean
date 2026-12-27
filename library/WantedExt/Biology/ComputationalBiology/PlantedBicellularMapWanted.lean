/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Genus slicing for planted bicellular maps

Use the boundary order to number the darts of a planted map. The edge and vertex permutations
are `α` and `σ`; the face permutation is `α ∘ σ`, sending `x` to `α (σ x)`. The size counts
ordinary edges, not the plants. The last dart of each face is the singleton vertex at its plant.
These vertices count in the Euler formula and are not among the vertices marked by slicing.

Source: B. M. M. Fu, H. S. W. Han and C. M. Reidys, *On RNA–RNA interaction structures of fixed
topological genus*, Mathematical Biosciences (2015), Definitions 2–5, Lemma 2, Theorem 1 and
Corollary 1, https://www.sciencedirect.com/science/article/pii/S0025556415000139;
author copy https://arxiv.org/abs/1311.0684v2.
-/

@[expose] public section

namespace WantedExt.Biology.PlantedBicellularMap

open scoped BigOperators

/-- Darts of a size-`n` map with one plant for each of its `f` faces. -/
abbrev Dart (n f : ℕ) := Fin (2 * n + 2 * f)

/-- The two stored permutations of a map, in edge-then-vertex order. -/
abbrev Permutations (n f : ℕ) := Equiv.Perm (Dart n f) × Equiv.Perm (Dart n f)

/-- A cycle representative is its first dart in the boundary order. -/
def IsVertexMin {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) : Prop :=
  ∀ y, σ.SameCycle x y → x ≤ y

/-- The number of vertex cycles, including the singleton vertices of plant edges. -/
noncomputable def vertexCount {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  Nat.card { x : Fin d // IsVertexMin σ x }

/-- The face successor on two consecutive blocks, wrapping to the first label of each block.
For one block, take `split = 0`. -/
def faceNext (split total x : ℕ) : ℕ :=
  if x + 1 = split then 0 else if x + 1 = total then split else x + 1

/-- A bicellular map code has two planted face cycles, an edge between them, and the
vertex count specified by Euler's formula. -/
def IsPlantedBicellular (n g : ℕ) (code : Fin (2 * n + 1) × Permutations n 2) : Prop :=
  let split := code.1.val + 2
  let (α, σ) := code.2
  Function.Involutive α ∧ (∀ x, α x ≠ x) ∧
  (∀ x, (α (σ x)).val = faceNext split (2 * n + 4) x.val) ∧
  (∀ x, x.val = 0 → (α x).val = split - 1) ∧
  (∀ x, x.val = split → (α x).val = 2 * n + 3) ∧
  (∃ x, x.val < split ∧ split ≤ (α x).val) ∧
  vertexCount σ + 2 * g = n + 2

/-- Size-`n`, genus-`g` planted bicellular maps in canonical boundary labels. The first component
counts the ordinary darts in the first face; `IsPlantedBicellular` imposes both plant pairs, a
cross-face edge, and Euler's formula. -/
def Bicellular (n g : ℕ) := { code : Fin (2 * n + 1) × Permutations n 2 //
  IsPlantedBicellular n g code }

/-- A unicellular map code has one planted face cycle and the vertex count specified by
Euler's formula. -/
def IsPlantedUnicellular (n g : ℕ) (code : Permutations n 1) : Prop :=
  let (α, σ) := code
  Function.Involutive α ∧ (∀ x, α x ≠ x) ∧
  (∀ x, (α (σ x)).val = faceNext 0 (2 * n + 2) x.val) ∧
  (∀ x, x.val = 0 → (α x).val = 2 * n + 1) ∧
  vertexCount σ + 2 * g = n + 2

/-- Size-`n`, genus-`g` planted unicellular maps, with the single face in boundary order. -/
def Unicellular (n g : ℕ) := { code : Permutations n 1 // IsPlantedUnicellular n g code }

/-- Trisections are darts `x` with `σ x ≤ x` in boundary order, for which `σ x` is not the
minimum dart in its vertex cycle. -/
def Bicellular.Trisection {n g : ℕ} (b : Bicellular n g) :=
  { x : Dart n 2 // b.val.2.2 x ≤ x ∧ ¬ IsVertexMin b.val.2.2 (b.val.2.2 x) }

/-- A set of marked vertices is encoded by its set of cycle minima; `isPlant` specifies the
minima to exclude. Boundary order supplies the order of the marks without adding labels. -/
def VertexMarks {d : ℕ} (σ : Equiv.Perm (Fin d)) (isPlant : Fin d → Prop) (t : ℕ) :=
  { S : Finset (Fin d) // S.card = t ∧ ∀ x ∈ S, IsVertexMin σ x ∧ ¬ isPlant x }

/-- Marked ordinary vertices of a planted bicellular map. -/
def Bicellular.Marks {n g : ℕ} (b : Bicellular n g) (t : ℕ) :=
  VertexMarks b.val.2.2 (fun x => x.val = b.val.1.val + 1 ∨ x.val = 2 * n + 3) t

/-- Marked ordinary vertices of a planted unicellular map. -/
def Unicellular.Marks {n g : ℕ} (u : Unicellular n g) (t : ℕ) :=
  VertexMarks u.val.2 (fun x => x.val = 2 * n + 1) t

/-- Connected slices have smaller genus `i` and `2 * (g - i) + 1` marked vertices. -/
def ConnectedSlice (n g : ℕ) :=
  Σ i : Fin g, Σ b : Bicellular n i.val, b.Marks (2 * (g - i.val) + 1)

/-- Disconnected slices have two ordered unicellular components of total size `n` and total
genus `i ≤ g`, with `2 * (g - i) + 3` marks and at least one on each component. -/
def DisconnectedSlice (n g : ℕ) :=
  Σ i : Fin (g + 1), Σ j : Fin (i.val + 1), Σ m : Fin (n + 1),
    Σ u : Unicellular m.val j.val, Σ v : Unicellular (n - m.val) (i.val - j.val),
      Σ k : Fin (2 * (g - i.val) + 2),
        u.Marks (k.val + 1) × v.Marks (2 * (g - i.val) + 3 - (k.val + 1))

/-- **Trisection count for planted bicellular maps.** Each size-`n`, genus-`g` planted bicellular
map has exactly `2 (g + 1)` trisections.

Source: Fu–Han–Reidys, Lemma 2. -/
public theorem_wanted trisection_card {n g : ℕ} (b : Bicellular n g) :
    Nat.card b.Trisection = 2 * (g + 1)

/-- **Genus slicing for planted bicellular maps.** The type of size-`n`, genus-`g` planted
bicellular maps with a distinguished trisection is in bijection with the disjoint union of the
connected and disconnected slice types. This states existence of a finite combinatorial
bijection, not a sampling algorithm or a running-time statement.

Source: Fu–Han–Reidys, Theorem 1. -/
public theorem_wanted genusSlicing_bijection (n g : ℕ) :
    Nonempty ((Σ b : Bicellular n g, b.Trisection) ≃
      (ConnectedSlice n g ⊕ DisconnectedSlice n g))

/-- **Counting recurrence for planted bicellular maps.** Write `B(n,g)` and `U(n,g)` for the
numbers of size-`n`, genus-`g` planted bicellular and unicellular maps. The number
`2 (g + 1) B(n,g)` of choices of a marked trisection is the sum of:

* `choose (n - 2i) (2(g - i) + 1) B(n,i)` over `i < g`;
* `choose (m + 1 - 2j) (k + 1) * choose (n - m + 1 - 2(i - j)) (2(g - i) + 2 - k)
  * U(m,j) * U(n - m,i - j)` over `i ≤ g`, `j ≤ i`, `m ≤ n`, `k < 2(g - i) + 2`.

The reindexed `k + 1` is the number of marks on the first component. All subtractions are on
naturals. An inadmissible size/genus contributes zero through its map count.
Source: Fu–Han–Reidys, Corollary 1, equation (4.2). -/
public theorem_wanted bicellular_card_recurrence (n g : ℕ) :
    2 * (g + 1) * Nat.card (Bicellular n g) =
      (∑ i ∈ Finset.range g,
        (n - 2 * i).choose (2 * (g - i) + 1) * Nat.card (Bicellular n i)) +
      ∑ i ∈ Finset.range (g + 1), ∑ j ∈ Finset.range (i + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (2 * (g - i) + 2),
          (m + 1 - 2 * j).choose (k + 1) *
            (n - m + 1 - 2 * (i - j)).choose (2 * (g - i) + 2 - k) *
            Nat.card (Unicellular m j) * Nat.card (Unicellular (n - m) (i - j))

end WantedExt.Biology.PlantedBicellularMap
