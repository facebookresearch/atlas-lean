/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cofaciality of odd-degree vertices

A dart records an edge end, not just the two vertices of a traversal. This extends the
`IsRotationSystem`, `facePerm`, and `IsSpherical` conventions for simple graphs to allow
loops and parallel edges. The finite spherical maps are the data satisfying `OddFaces.spherical`.
-/

open Equiv Finset

@[expose] public section

namespace OddFaces

/-- **Paired edge ends with a vertex rotation.** A connected graph has vertices $V$ and darts $D$.
Each edge is a pair of distinct darts, possibly at the same vertex. The clockwise rotation
cycles through all darts at each vertex. Finiteness and the Euler test are imposed separately. -/
structure MapData (V D : Type*) where
  /-- The vertex at which a dart starts. -/
  start : D → V
  /-- Crossing an edge exchanges its two ends. -/
  flip : Perm D
  /-- Crossing back returns to the original end. -/
  paired : ∀ d, flip (flip d) = d
  /-- Even the two ends of a loop are distinct. -/
  noFixed : ∀ d, flip d ≠ d
  /-- Clockwise successor of a dart at its starting vertex. -/
  rot : Perm D
  /-- A rotation keeps the starting vertex. -/
  stays : ∀ d, start (rot d) = start d
  /-- The incident darts at each vertex form a single cycle when nonempty. -/
  cyclic : ∀ a b, start a = start b → ∃ k : ℕ, (rot ^ k) a = b
  /-- The vertex set is nonempty. -/
  inhabited : Nonempty V
  /-- Any two vertices are joined by a finite sequence of edge traversals. -/
  connected : ∀ u v, Relation.ReflTransGen
    (fun x y => ∃ d, start d = x ∧ start (flip d) = y) u v

variable {V D : Type*} (G : MapData V D)

/-- A facial walk crosses an edge and leaves along the clockwise successor of the arrival end. -/
def face : Perm D := G.rot * G.flip

/-- A vertex occurs on the walk from $d$ if it is visited before the first positive return
to $d$. The initial dart is included. Without such a return, this predicate is false. -/
def onFace (d : D) (v : V) : Prop :=
  ∃ k : ℕ, k < Function.minimalPeriod (face G) d ∧ G.start ((face G)^[k] d) = v

private theorem onFace_iff [Finite D] (d : D) (v : V) :
    onFace G d v ↔ ∃ k : ℕ, G.start ((face G)^[k] d) = v := by
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    have hp := Function.minimalPeriod_pos_of_mem_periodicPts ((face G).injective.mem_periodicPts d)
    exact ⟨_, Nat.mod_lt k hp, by rwa [Function.iterate_mod_minimalPeriod_eq]⟩

variable [Fintype D]

/-- **Spherical Euler test.** For a finite connected rotation system, require
$|V|-|D|/2+F=2$. The number of edges is half the dart count. Each dart contributes the
reciprocal of its face period to $F$, so each face cycle contributes one. The connected
map without darts has a single face. -/
def spherical [Fintype V] : Prop :=
  let F : ℚ := if Fintype.card D = 0 then 1 else
    ∑ d : D, (1 : ℚ) / Function.minimalPeriod (face G) d
  (Fintype.card V : ℚ) - Fintype.card D / 2 + F = 2

open scoped Classical in
/-- The incident ends at a vertex, counted as individual darts. Both ends of a loop at
that vertex belong to this finite set. -/
noncomputable def ends (v : V) : Finset D := univ.filter fun d => G.start d = v

/-- By `Finset.mem_filter`, a dart belongs to the ends at $v$ exactly when it starts at $v$. -/
theorem mem_ends (v : V) (d : D) : d ∈ ends G v ↔ G.start d = v := by
  simp [ends]

/-- The degree modulo two at a vertex, counting edge ends rather than distinct neighbors. -/
noncomputable abbrev parity (v : V) : ℕ := (ends G v).card % 2

/-- The vertices of odd degree, with each loop contributing two to the degree. -/
abbrev oddVertex := {v : V // Odd (ends G v).card}

variable [Fintype V]

/-- **Cofaciality graph of odd-degree vertices.** Let $G$ be a finite connected graph with
a cellular embedding in the sphere. Two distinct odd-degree vertices are adjacent exactly
when they occur on a common facial walk. The walk may repeat vertices or edges. A loop adds
two ends to the degree, and neither repeated visits nor multiple common faces give extra
edges. If all degrees are even the graph has no vertices.

The hypothesis `_sp` restricts the definition to spherical maps. The adjacency test itself
only uses the incident ends and the walks determined by the rotation.

Source: Bojan Mohar, *Bar-Magnet Polyhedra and NS-Orientations of Maps*, Discrete &
Computational Geometry 35 (2006), §2, facial walks on pp. 482–483 and the definition before
Theorem 2.2 on p. 483 (not read; unverified) -/
def cofacial (_sp : spherical G) : SimpleGraph (oddVertex G) :=
  SimpleGraph.fromRel fun u v => ∃ d, onFace G d u.val ∧ onFace G d v.val

/-- **Facial walks and adjacency.** In a finite spherical map each step flips a dart to its
distinct opposite end and then rotates. Every dart returns after a positive least period.
A vertex occurs before that return exactly when it occurs at some forward iterate. Two
odd-degree vertices are adjacent precisely when distinct and on one such walk. If every
degree is even there are no odd-degree vertices.

These rules use `Equiv.Perm.mul_apply`, `Function.Injective.mem_periodicPts`,
`Function.isPeriodicPt_minimalPeriod`, `Function.iterate_mod_minimalPeriod_eq`,
`SimpleGraph.fromRel_adj`, and `Nat.not_even_iff_odd`. -/
theorem rules (sp : spherical G) :
    (∀ d, face G d = G.rot (G.flip d) ∧ G.flip d ≠ d) ∧
    (∀ d, 0 < Function.minimalPeriod (face G) d ∧
      (face G)^[Function.minimalPeriod (face G) d] d = d) ∧
    (∀ d v, onFace G d v ↔ ∃ k : ℕ, G.start ((face G)^[k] d) = v) ∧
    (∀ u v : oddVertex G, (cofacial G sp).Adj u v ↔
      u ≠ v ∧ ∃ d, onFace G d u.val ∧ onFace G d v.val) ∧
    ((∀ v, Even (ends G v).card) → IsEmpty (oddVertex G)) := by
  refine ⟨fun d => ⟨Perm.mul_apply .., G.noFixed d⟩, ?_, onFace_iff G, ?_, ?_⟩
  · exact fun d => ⟨Function.minimalPeriod_pos_of_mem_periodicPts
      ((face G).injective.mem_periodicPts d), Function.isPeriodicPt_minimalPeriod _ _⟩
  · intro u v
    rw [cofacial, SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => or_iff_left_of_imp ?_
    rintro ⟨d, hv, hu⟩
    exact ⟨d, hu, hv⟩
  · exact fun h => ⟨fun v => (Nat.not_even_iff_odd.mpr v.property) (h v.val)⟩

end OddFaces
