/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

open SimpleGraph
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumLengthBoundedDisjointPathsInstance) :
    maximumLengthBoundedDisjointPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumLengthBoundedDisjointPathsFeasible i := by
  simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2`, asking for one path from `0` to `2` with at most `K` edges. -/
private abbrev path (K : ℕ) : MaximumLengthBoundedDisjointPathsInstance :=
  (3, [(0, 1), (1, 2)], 0, 2, 1, K)

/-- The path `0, 1, 2` in the graph of `path K`. -/
private def path02 (K : ℕ) : (Graph (path K)).Path ⟨0, by simp⟩ ⟨2, by simp⟩ :=
  ⟨.cons (v := ⟨1, by simp⟩) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil),
    by simp [Walk.cons_isPath_iff]⟩

/-- With a bound of at least two the path `0, 1, 2` witnesses feasibility. -/
private theorem path_feasible (K : ℕ) (hK : 2 ≤ K) :
    MaximumLengthBoundedDisjointPathsFeasible (path K) :=
  ⟨by simp, by simp, fun _ => path02 K, fun a b _ => Subsingleton.elim a b,
    fun i j h => (h (Subsingleton.elim i j)).elim, fun _ => by simpa [path02] using hK⟩

/-- The path instance with bound two is well formed. -/
private theorem path_wellFormed : WellFormed (path 2) := by unfold WellFormed; decide

/-- The path instance with bound two is accepted. -/
example : maximumLengthBoundedDisjointPathsDec (bitEncode (path 2)) = true := by
  simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, path_wellFormed,
    path_feasible 2 le_rfl]

/-- The bound is an upper bound: a path with two edges also meets the bound three. -/
example : maximumLengthBoundedDisjointPathsDec (bitEncode (path 3)) = true := by
  have hw : WellFormed (path 3) := by unfold WellFormed; decide
  simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, hw, path_feasible 3 (by decide)]

/-- With bound one a path from `0` to `2` would be the missing edge `0 - 2`. -/
private theorem path_not_feasible_one : ¬ MaximumLengthBoundedDisjointPathsFeasible (path 1) := by
  rintro ⟨hs, ht, P, -, -, hlen⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hlen ⟨0, by decide⟩) with h | h
  · exact absurd (congrArg Fin.val ((P ⟨0, by decide⟩).val.eq_of_length_eq_zero h)) (by simp)
  · have h' := (P ⟨0, by decide⟩).val.adj_of_length_eq_one h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h'

/-- With bound one the path instance is well formed but rejected. -/
example : WellFormed (path 1) ∧
    maximumLengthBoundedDisjointPathsDec (bitEncode (path 1)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, path_not_feasible_one]⟩

/-- Two walks of length one between the same vertices are equal. -/
private theorem walk_eq_of_length_one {V : Type} {G : SimpleGraph V} {u v : V}
    (p q : G.Walk u v) (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  cases p with
  | nil => simp at hp
  | cons h p' =>
    cases q with
    | nil => simp at hq
    | cons h' q' =>
      cases p' with
      | nil =>
        cases q' with
        | nil => rfl
        | cons _ _ => simp at hq
      | cons _ _ => simp at hp

/-- A path between distinct vertices with at most one edge has exactly one edge. -/
private theorem length_eq_one {V : Type} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (p : G.Walk u v) (hp : p.length ≤ 1) : p.length = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
  · exact absurd (p.eq_of_length_eq_zero h) huv
  · exact h

/-- A single edge `0 - 1`, asking for two paths with at most one edge. -/
private abbrev twoCopies : MaximumLengthBoundedDisjointPathsInstance := (2, [(0, 1)], 0, 1, 2, 1)

/-- The single-edge instance is well formed. -/
private theorem twoCopies_wellFormed : WellFormed twoCopies := by unfold WellFormed; decide

/-- Injectivity matters: the edge cannot count as two paths, so `twoCopies` is infeasible. -/
private theorem twoCopies_not_feasible : ¬ MaximumLengthBoundedDisjointPathsFeasible twoCopies := by
  rintro ⟨hs, ht, P, hinj, -, hlen⟩
  have hne : (⟨0, hs⟩ : Fin 2) ≠ ⟨1, ht⟩ := by simp
  have h := hinj (Subtype.ext (walk_eq_of_length_one (P ⟨0, by decide⟩).val (P ⟨1, by decide⟩).val
    (length_eq_one hne _ (hlen _)) (length_eq_one hne _ (hlen _))))
  exact absurd (congrArg Fin.val h) (by decide)

/-- The single-edge instance is rejected although it is well formed. -/
example : maximumLengthBoundedDisjointPathsDec (bitEncode twoCopies) = false := by
  simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, twoCopies_not_feasible]

/-- The edge `0 - 1` listed in both directions, asking for one path with at most one edge. -/
private abbrev reversed : MaximumLengthBoundedDisjointPathsInstance :=
  (2, [(0, 1), (1, 0)], 0, 1, 1, 1)

/-- The doubly listed edge still gives a path with one edge, so `reversed` is feasible. -/
private theorem reversed_feasible : MaximumLengthBoundedDisjointPathsFeasible reversed :=
  ⟨by decide, by decide,
    fun _ => ⟨.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil, by simp⟩,
    fun a b _ => Subsingleton.elim a b, fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => by simp⟩

/-- Listing an edge in both directions makes the instance malformed. -/
private theorem reversed_not_wellFormed : ¬ WellFormed reversed := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible instance `reversed` is rejected. -/
example : maximumLengthBoundedDisjointPathsDec (bitEncode reversed) = false := by
  simp [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, reversed_not_wellFormed]

/-- Malformed: the bound is zero. -/
example : ¬ WellFormed (2, [(0, 1)], 0, 1, 1, 0) := by unfold WellFormed; decide

/-- Malformed: the terminals coincide. -/
example : ¬ WellFormed (2, [(0, 1)], 1, 1, 1, 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumLengthBoundedDisjointPathsDec [true] = false := by
  have h : bitDecode (α := MaximumLengthBoundedDisjointPathsInstance) [true] = none := rfl
  simp [maximumLengthBoundedDisjointPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
