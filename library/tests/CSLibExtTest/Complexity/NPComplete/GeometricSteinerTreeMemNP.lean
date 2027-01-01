/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeMemNP
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for GEOMETRIC STEINER TREE membership in NP

Covers boundary and geometric cases: empty terminal sets, zero bounds, distinct signed encodings of
the same point, negative coordinates, undecodable bitstrings, and a three-terminal instance where
an integer Steiner point lowers the total tree weight below any terminal-only spanning tree.
-/

namespace CSLibExtTest.Complexity.NPComplete.GeometricSteinerTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
open MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman (point toInt discreteDist)

example : geometricSteinerTreeDec ∈ Cslib.Complexity.NP :=
  geometricSteinerTree_mem_NP

private def emptyPos : GeometricSteinerTreeInstance := ([], 1)
private def emptyZero : GeometricSteinerTreeInstance := ([], 0)
private def dupSamePoint : GeometricSteinerTreeInstance :=
  ([((1, 0), (0, 0)), ((2, 1), (0, 0))], 1)
private def negPair : GeometricSteinerTreeInstance :=
  ([((0, 1), (0, 0)), ((1, 0), (0, 0))], 2)
-- Terminals `(0, 0)`, `(6, 0)`, `(3, 5)`: pairwise distances are `6`, so any spanning tree on the
-- terminals alone has weight `12`, while the star centered at Steiner point `(3, 2)` has weight
-- `⌈√13⌉ + ⌈√13⌉ + ⌈√9⌉ = 4 + 4 + 3 = 11`.
private def steinerTriple : GeometricSteinerTreeInstance :=
  ([((0, 0), (0, 0)), ((6, 0), (0, 0)), ((3, 0), (5, 0))], 11)

private theorem emptyPos_yes : geometricSteinerTreeDec (bitEncode emptyPos) = true := by
  classical
  simp only [geometricSteinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hV : points emptyPos ∪ ({(0, 0)} : Finset (ℤ × ℤ)) = {(0, 0)} := by
    simp [emptyPos, points]
  have : Nonempty {x // x ∈ points emptyPos ∪ ({(0, 0)} : Finset (ℤ × ℤ))} :=
    ⟨⟨(0, 0), by simp [hV]⟩⟩
  have : Subsingleton {x // x ∈ points emptyPos ∪ ({(0, 0)} : Finset (ℤ × ℤ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rw [hV, Finset.mem_singleton] at ha hb
      exact Subtype.ext (ha.trans hb.symm)⟩
  refine ⟨by simp [WellFormed, emptyPos], {(0, 0)}, ⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  refine (Finset.sum_congr (s₂ := ∅) (by convert SimpleGraph.edgeFinset_eq_empty.mpr rfl)
    fun _ _ => rfl).le.trans (by simp)

private theorem emptyZero_no : geometricSteinerTreeDec (bitEncode emptyZero) = false := by
  classical
  simp [geometricSteinerTreeDec, WellFormed, emptyZero]

private theorem dupSamePoint_yes : geometricSteinerTreeDec (bitEncode dupSamePoint) = true := by
  classical
  simp only [geometricSteinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hV : points dupSamePoint ∪ (∅ : Finset (ℤ × ℤ)) = {(1, 0)} := by
    ext p
    simp [dupSamePoint, points, point, toInt]
  have : Nonempty {x // x ∈ points dupSamePoint ∪ (∅ : Finset (ℤ × ℤ))} :=
    ⟨⟨(1, 0), by rw [hV]; exact Finset.mem_singleton_self _⟩⟩
  have : Subsingleton {x // x ∈ points dupSamePoint ∪ (∅ : Finset (ℤ × ℤ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
      rw [hV, Finset.mem_singleton] at ha hb
      exact Subtype.ext (ha.trans hb.symm)⟩
  refine ⟨by simp [WellFormed, dupSamePoint], ∅, ⊥, SimpleGraph.IsTree.of_subsingleton, ?_⟩
  refine (Finset.sum_congr (s₂ := ∅) (by convert SimpleGraph.edgeFinset_eq_empty.mpr rfl)
    fun _ _ => rfl).le.trans (by simp)

private theorem steinerTriple_yes : geometricSteinerTreeDec (bitEncode steinerTriple) = true := by
  classical
  simp only [geometricSteinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  let Q : Finset (ℤ × ℤ) := {(3, 2)}
  let V := points steinerTriple ∪ Q
  have hV : ∀ x, x ∈ V ↔ x = (0, 0) ∨ x = (6, 0) ∨ x = (3, 5) ∨ x = (3, 2) := by
    intro x
    simp only [V, Q, steinerTriple, points, point, toInt, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false]
    tauto
  let c : {x // x ∈ V} := ⟨(3, 2), (hV _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
  let a : {x // x ∈ V} := ⟨(0, 0), (hV _).2 (Or.inl rfl)⟩
  let b : {x // x ∈ V} := ⟨(6, 0), (hV _).2 (Or.inr (Or.inl rfl))⟩
  let d : {x // x ∈ V} := ⟨(3, 5), (hV _).2 (Or.inr (Or.inr (Or.inl rfl)))⟩
  refine ⟨by simp [WellFormed, steinerTriple], Q, SimpleGraph.starGraph c,
    SimpleGraph.isTree_starGraph c, ?_⟩
  refine (Finset.sum_le_sum_of_subset
    (t := ({s(c, a), s(c, b), s(c, d)} : Finset (Sym2 {x // x ∈ V}))) ?_).trans ?_
  · intro e he
    rw [@SimpleGraph.mem_edgeFinset _ _ _] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hall : ∀ z : {x // x ∈ V}, z = a ∨ z = b ∨ z = d ∨ z = c := by
        rintro ⟨z, hz⟩
        rcases (hV z).1 hz with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      obtain ⟨huv, rfl | rfl⟩ := SimpleGraph.starGraph_adj.mp he
      · rcases hall v with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp
        · exact absurd rfl huv
      · rcases hall u with rfl | rfl | rfl | rfl
        · simp [Sym2.eq_swap]
        · simp [Sym2.eq_swap]
        · simp [Sym2.eq_swap]
        · exact absurd rfl huv
  have hca : s(c, a) ≠ s(c, b) := by simp [c, a, b]
  have hcd : s(c, a) ≠ s(c, d) := by simp [c, a, d]
  have hbd : s(c, b) ≠ s(c, d) := by simp [c, b, d]
  rw [Finset.sum_insert (by simp [hca, hcd]), Finset.sum_insert (by simp [hbd]),
    Finset.sum_singleton]
  have h1 : edgeLength (s(c, a).map Subtype.val) ≤ 4 := by
    simp only [Sym2.map_mk, edgeLength, Sym2.lift_mk, c, a, discreteDist, Nat.ceil_le,
      Real.sqrt_le_iff]
    norm_num
  have h2 : edgeLength (s(c, b).map Subtype.val) ≤ 4 := by
    simp only [Sym2.map_mk, edgeLength, Sym2.lift_mk, c, b, discreteDist, Nat.ceil_le,
      Real.sqrt_le_iff]
    norm_num
  have h3 : edgeLength (s(c, d).map Subtype.val) ≤ 3 := by
    simp only [Sym2.map_mk, edgeLength, Sym2.lift_mk, c, d, discreteDist, Nat.ceil_le,
      Real.sqrt_le_iff]
    norm_num
  change _ ≤ 11
  omega

private theorem negPair_yes : geometricSteinerTreeDec (bitEncode negPair) = true := by
  classical
  simp only [geometricSteinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hV : ∀ x, x ∈ points negPair ∪ ∅ ↔ x = (-1, 0) ∨ x = (1, 0) := by
    intro x
    simp [negPair, points, point, toInt]
  let a : {x // x ∈ points negPair ∪ ∅} := ⟨(-1, 0), (hV _).2 (Or.inl rfl)⟩
  let b : {x // x ∈ points negPair ∪ ∅} := ⟨(1, 0), (hV _).2 (Or.inr rfl)⟩
  have hconn : (⊤ : SimpleGraph {x // x ∈ points negPair ∪ ∅}).Connected :=
    SimpleGraph.connected_top_iff.mpr ⟨a⟩
  obtain ⟨T, -, hT⟩ := hconn.exists_isTree_le
  refine ⟨by simp [WellFormed, negPair], ∅, T, hT, ?_⟩
  have hsub : T.edgeFinset ⊆ ({s(a, b)} : Finset (Sym2 {x // x ∈ points negPair ∪ ∅})) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv := he.ne
      rcases (hV u.val).1 u.property with hu | hu <;> rcases (hV v.val).1 v.property with hv | hv
      · exact absurd (Subtype.ext (hu.trans hv.symm)) huv
      · have hu' : u = a := Subtype.ext hu
        have hv' : v = b := Subtype.ext hv
        simp [hu', hv']
      · have hu' : u = b := Subtype.ext hu
        have hv' : v = a := Subtype.ext hv
        simp [hu', hv', Sym2.eq_swap]
      · exact absurd (Subtype.ext (hu.trans hv.symm)) huv
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  rw [Finset.sum_singleton]
  simp only [Sym2.map_mk, edgeLength, Sym2.lift_mk, a, b, discreteDist, Nat.ceil_le,
    Real.sqrt_le_iff, negPair]
  norm_num

-- Exercise the NP verifier across yes-instances, malformed instances, and empty bitstrings.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∀ x ∈ [bitEncode emptyPos, bitEncode dupSamePoint, bitEncode negPair,
        bitEncode steinerTriple],
      ∃ w, w.length ≤ p.eval x.length ∧ v (x, w) = true) ∧
    (∀ x ∈ [bitEncode emptyZero, ([] : List Bool)],
      ∀ w : List Bool, w.length ≤ p.eval x.length → v (x, w) = false) := by
  obtain ⟨p, v, hp, h⟩ := geometricSteinerTree_mem_NP
  refine ⟨p, v, hp, fun x hx => ?_, fun x hx w hw => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (h _).1 emptyPos_yes
    · exact (h _).1 dupSamePoint_yes
    · exact (h _).1 negPair_yes
    · exact (h _).1 steinerTriple_yes
  · have hn : geometricSteinerTreeDec x = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact emptyZero_no
      · rfl
    exact Bool.eq_false_iff.2 fun hv => Bool.false_ne_true (hn.symm.trans ((h _).2 ⟨w, hw, hv⟩))

end CSLibExtTest.Complexity.NPComplete.GeometricSteinerTreeMemNP
