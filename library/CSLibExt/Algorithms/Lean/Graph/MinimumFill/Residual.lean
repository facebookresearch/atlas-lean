/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Rel.PivotClosure
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset

/-!
# Residual edges after eliminating a vertex set

A Boolean matrix records all connections through eliminated vertices. On distinct
surviving endpoints it is exactly the residual adjacency after making each eliminated
vertex's neighbors a clique. Reflexive entries in the matrix are immaterial: only
strictly distinct endpoints may ever contribute an edge to the completion.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset Relation.PivotClosure
variable {n : ℕ}

/-- **Edge set on original bounded vertex IDs**, stored as ordered pairs; new
undirected edges below always use their increasing orientation.

Source: finite adjacency representation used here. -/
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

/-- **Canonical orientation of an unordered pair.** `key a b` is `(a, b)` if $a\le b$ and
`(b, a)` otherwise.

Source: increasing endpoint convention for fill witnesses. -/
def key (a b : Fin n) := if a ≤ b then (a, b) else (b, a)

/-- **Canonical pairs are independent of endpoint order.**

Source: totality of the vertex order. -/
theorem key_swap (a b : Fin n) : key a b = key b a := by unfold key; split_ifs <;> grind

/-- **Equality of edge keys is exactly equality of the two unordered endpoint pairs.**

Source: case split on the canonical ordering. -/
theorem key_eq {a b x y : Fin n} : key a b = key x y ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  unfold key; split_ifs <;> simp_all <;> grind

/-- **Compute the restricted connection matrix by Boolean pivots.** `matrix E []` is `E`, and
`matrix E (v :: q)` contains a pair `(a, b)` when `(a, b)` is in `matrix E q`, or both
`(a, v)` and `(v, b)` are. The diagonal may become populated, but is ignored by all
fill-edge tests.

Source: restricted-intermediate-vertex pivot identity in `Relation.PivotClosure`. -/
def matrix (E : Edges n) : List (Fin n) → Edges n
  | [] => E
  | v::q => let D := matrix E q
            univ.filter (fun z => z ∈ D ∨ (z.1, v) ∈ D ∧ (v, z.2) ∈ D)

-- In particular membership is independent of the order in which a prefix was eliminated.
/-- **Matrix membership by restricted walks.** `(a, b)` is in `matrix E q` if and only if some
nonempty `E`-walk from `a` to `b` has all its internal vertices in `q` (`Via`).

Source: induction over Boolean pivots and `via_insert`. -/
theorem matrix_spec (E : Edges n) (q : List (Fin n)) (a b : Fin n) :
    (a, b) ∈ matrix E q ↔ Via (fun x y => (x, y) ∈ E) q.toFinset a b := by
  induction q generalizing a b with
  | nil => simp [matrix,via_empty]
  | cons v q ih => simp [matrix,ih,via_insert]

/-- **Incident original nonedges exposed by a supplied residual matrix.**
`incident E D T v` is the set of pairs `key v a` over the vertices `a` of `T` other than `v`
with `(v, a)` in `D` and not in `E`.

Source: endpoint charge construction here. -/
def incident (E D : Edges n) (T : Finset (Fin n)) (v : Fin n) :=
  ((T.erase v).filter (fun a => (v, a) ∈ D ∧ (v, a) ∉ E)).image (key v)

/-- **Charge a missing edge at its first eliminated endpoint.** `star E T v` is
`incident E D T v`, where `D` is `matrix E` over the vertices outside `T`. That is, it is the
set of pairs `key v a` over the vertices `a` of `T` other than `v` with `(v, a)` in `D` and not
in `E`.

Source: minimum-fill objective; Wikipedia, *Chordal completion*, applications to
elimination, https://en.wikipedia.org/wiki/Chordal_completion; endpoint accounting here. -/
def star (E : Edges n) (T : Finset (Fin n)) (v : Fin n) :=
  incident E (matrix E (univ \ T).sort) T v

/-- **Literal endpoint characterization of one charged edge.** `e` is in `star E T v` if and
only if there is `a` in `T` with $a\ne v$, an `E`-walk from `v` to `a` whose internal vertices
all lie outside `T`, `(v, a)` not in `E`, and `e = key v a`.

Source: restricted path characterization and the original nonedge check. -/
theorem mem_star {E : Edges n} {T v e} : e ∈ star E T v ↔ ∃ a ∈ T, a ≠ v ∧
    Via (fun x y => (x, y) ∈ E) (univ \ T) v a ∧ (v, a) ∉ E ∧ key v a = e := by
  simp only [star,incident,mem_image,mem_filter,mem_erase,matrix_spec,sort_toFinset]; grind

/-- **The new residual relation after removing one surviving pivot.** There is a nonempty
`E`-walk from `a` to `b` with internal vertices outside `T.erase v` if and only if there is one
with internal vertices outside `T`, or there are such walks from `a` to `v` and from `v` to `b`.

Source: the permitted internal set grows by just that vertex. -/
theorem after {E : Edges n} {T : Finset (Fin n)} {v a b : Fin n} :
    Via (fun x y => (x, y) ∈ E) (univ \ T.erase v) a b ↔
    Via (fun x y => (x, y) ∈ E) (univ \ T) a b ∨
      Via (fun x y => (x, y) ∈ E) (univ \ T) a v ∧ Via (fun x y => (x, y) ∈ E) (univ \ T) v b := by
  have eq : univ \ T.erase v = insert v (univ \ T) := by ext; simp; grind
  rw [eq,via_insert]

end Cslib.Algorithms.Lean.MinimumFill
