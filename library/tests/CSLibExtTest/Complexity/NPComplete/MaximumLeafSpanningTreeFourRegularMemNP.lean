/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularMemNP

/-!
# MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP: tests

The membership theorem in the form stated for the problem. On the octahedron, the decomposition
`dec_eq` of the decision problem into MAXIMUM LEAF SPANNING TREE and the raw test of the
restriction, evaluated by the kernel, accepts the instance asking for four leaves, also when the
bound is written with a non-canonical binary numeral, and rejects the instance asking for no leaf,
which MAXIMUM LEAF SPANNING TREE accepts. The raw test accepts the octahedron with an endpoint
written as a non-canonical numeral, and rejects a graph with a vertex of degree five whose endpoint
numerals differ but have the same value.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (MaximumLeafSpanningTreeInstance MaximumLeafSpanningTreeFeasible maximumLeafSpanningTreeDec)
open Cslib.Complexity.Karp (edgeGraph)

-- The theorem, in the form stated for the problem.
example : maximumLeafSpanningTreeFourRegularDec ∈ Cslib.Complexity.NP :=
  maximumLeafSpanningTreeFourRegular_mem_NP

/-- The octahedron: six vertices, each adjacent to all others but its opposite, the opposite pairs
being `0, 1`, `2, 3` and `4, 5`. -/
private abbrev octahedron : List (ℕ × ℕ) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]

/-- A spanning tree of the octahedron: the edges at `0`, and `1 - 2`. -/
private abbrev tree : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2)]

private theorem octahedron_wellFormed (K : ℕ) :
    MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree.WellFormed (6, octahedron, K) := by
  show 0 < 6 ∧ octahedron.Nodup ∧
    ∀ e ∈ octahedron, e.1 < 6 ∧ e.2 < 6 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ octahedron
  decide

-- Every vertex reaches `2` through the tree, so the tree is connected.
private theorem tree_connected : (edgeGraph 6 tree).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨2, fun w => ?_⟩
  have h20 : (edgeGraph 6 tree).Reachable 2 0 := SimpleGraph.Adj.reachable (by simp [edgeGraph])
  fin_cases w
  · exact h20
  · exact SimpleGraph.Adj.reachable (by simp [edgeGraph])
  · exact SimpleGraph.Reachable.refl _
  all_goals exact h20.trans (SimpleGraph.Adj.reachable (by simp [edgeGraph]))

-- An entry of a list is the only one with a property when the list has exactly one such entry.
private theorem existsUnique_of_filter {L : List (ℕ × ℕ)} {P : ℕ × ℕ → Prop} [DecidablePred P]
    (h : (L.filter fun e => decide (P e)).length = 1) : ∃! e ∈ L, P e := by
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp h
  have hmem : ∀ e', e' ∈ L.filter (fun e => decide (P e)) ↔ e' = e := by simp [he]
  refine ⟨e, ?_, fun e' h' => ?_⟩
  · simpa using (hmem e).mpr rfl
  · exact (hmem e').mp (List.mem_filter.mpr ⟨h'.1, decide_eq_true h'.2⟩)

-- The vertices `1, 3, 4, 5` are leaves of the tree.
private theorem tree_leaves : ∀ v ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
    ∃! e ∈ tree, e.1 = (v : ℕ) ∨ e.2 = (v : ℕ) := by
  have h : ∀ v ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
      (tree.filter fun e => decide (e.1 = (v : ℕ) ∨ e.2 = (v : ℕ))).length = 1 := by decide
  exact fun v hv => existsUnique_of_filter (h v hv)

/-- The octahedron, asking for four leaves. -/
private abbrev fourLeaves : MaximumLeafSpanningTreeInstance := (6, octahedron, 4)

/-- The octahedron, asking for no leaf. -/
private abbrev noLeaves : MaximumLeafSpanningTreeInstance := (6, octahedron, 0)

-- The octahedron instance is well formed for the restriction: by `regular_iff`, its graph is
-- regular of degree four because no endpoint occurs five times and it has twelve edges.
example : WellFormed fourLeaves :=
  ⟨octahedron_wellFormed 4, (regular_iff (octahedron_wellFormed 4)).mpr ⟨by decide, by decide⟩,
    by decide, by decide⟩

private theorem tree_feasible (K : ℕ) (hK : K ≤ 4) :
    MaximumLeafSpanningTreeFeasible (6, octahedron, K) :=
  ⟨tree, (by decide : tree.Sublist octahedron), by decide, rfl, tree_connected,
    ({1, 3, 4, 5} : Finset (Fin 6)),
    hK.trans (by decide : 4 ≤ ({1, 3, 4, 5} : Finset (Fin 6)).card), tree_leaves⟩

-- MAXIMUM LEAF SPANNING TREE accepts every bit string that decodes to the octahedron asking for at
-- most four leaves.
private theorem parent_accepts {x : List Bool} {K : ℕ} (hK : K ≤ 4)
    (hx : bitDecode (α := MaximumLeafSpanningTreeInstance) x = some (6, octahedron, K)) :
    maximumLeafSpanningTreeDec x = true := by
  classical
  unfold maximumLeafSpanningTreeDec
  rw [hx]
  exact decide_eq_true ⟨octahedron_wellFormed K, tree_feasible K hK⟩

/-- The encoding of `fourLeaves` with the bound `4` written as `false, false`, whose value is
also `4`, in place of its canonical numeral `false, false, true`. -/
private abbrev fourLeaves' : List Bool :=
  delimit (Computability.encodeNat 6) ++ (delimit (bitEncode octahedron) ++ [false, false])

-- Through `dec_eq`: both encodings of the octahedron asking for four leaves decode to it, the
-- parent problem accepts them, and so does the raw test; the restriction accepts them.
example : maximumLeafSpanningTreeFourRegularDec (bitEncode fourLeaves) = true ∧
    maximumLeafSpanningTreeFourRegularDec fourLeaves' = true := by
  have hd : bitDecode (α := MaximumLeafSpanningTreeInstance) fourLeaves' = some fourLeaves := by
    decide +kernel
  rw [dec_eq, dec_eq, parent_accepts le_rfl (bitDecode_bitEncode _), parent_accepts le_rfl hd]
  exact ⟨by decide +kernel, by decide +kernel⟩

-- The parent problem accepts the octahedron asking for no leaf; the raw test, which asks for
-- `0 < K`, rejects it, and so, through `dec_eq`, does the restriction.
example : maximumLeafSpanningTreeDec (bitEncode noLeaves) = true ∧
    maximumLeafSpanningTreeFourRegularDec (bitEncode noLeaves) = false := by
  have hp := parent_accepts (x := bitEncode noLeaves) (Nat.zero_le 4) (bitDecode_bitEncode _)
  have hs : sideCheck (bitEncode noLeaves) = false := by decide +kernel
  rw [dec_eq, hp, hs]
  exact ⟨rfl, rfl⟩

/-! ### The raw test of the restriction -/

/-- The encoding of `fourLeaves` with the endpoint `2` of the edge `(0, 2)` written as the
non-canonical numeral `false`, whose value is also `2`, in place of `false, true`. -/
private abbrev octahedronRaw : List Bool :=
  delimit (Computability.encodeNat 6) ++
    (delimit (delimit (delimit [] ++ [false]) ++ bitEncode octahedron.tail) ++
      Computability.encodeNat 4)

-- The test normalizes the endpoint numerals: it accepts this encoding as well.
example : sideCheck octahedronRaw = true := by
  decide +kernel

/-- The octahedron with the edge `(3, 4)` replaced by `(2, 3)`, listed first: twelve edges on six
vertices, with `2` an endpoint of five of them and `4` of three. -/
private abbrev skewed : List (ℕ × ℕ) :=
  (2, 3) :: octahedron.filter fun e => e ≠ (3, 4)

/-- The encoding of `(6, skewed, 4)` with the endpoint `2` of the edge `(2, 3)` written as the
non-canonical numeral `false`. Its four other occurrences are written `false, true`, so the
endpoint `2` occurs at most four times with either numeral, and five times by value. -/
private abbrev skewedRaw : List Bool :=
  delimit (Computability.encodeNat 6) ++
    (delimit (delimit (delimit [false] ++ Computability.encodeNat 3) ++
      bitEncode (skewed.tail)) ++ Computability.encodeNat 4)

-- The test counts the endpoints by value and rejects the vertex of degree five.
example : sideCheck skewedRaw = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
