/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedMemNP
import Mathlib.GroupTheory.Perm.Fin

/-!
# PARTITION INTO HAMILTONIAN SUBGRAPHS (undirected, at most K parts) NP membership tests

The tests extract the polynomial-time verifier provided by
`partitionIntoHamiltonianSubgraphsUndirectedBounded_mem_NP` and exercise it on a triangle (`K = 1`),
the empty graph (`K = 1`), two disjoint triangles with `K = 2` (accepted) and `K = 1` (insufficient
bound), zero bound `K = 0`, malformed edge lists (self-loop and reverse duplicate), and an
undecodable bit string.

The triangle and two-triangle decision helpers `tri_accepted` and `twoTri_one_rejected` are adapted
from `CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

private abbrev tri (K : ℕ) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], K)

private abbrev emptyGraph (K : ℕ) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance :=
  (0, [], K)

private abbrev twoTri (K : ℕ) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance :=
  (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)], K)

private theorem tri_accepted :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (tri 1)) = true := by
  classical
  simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, finRotate 3, fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert v
    change ∀ v : Fin 3, v ≠ finRotate 3 v ∧
      (((v : ℕ), ((finRotate 3 v : Fin 3) : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)) ∨
        (((finRotate 3 v : Fin 3) : ℕ), (v : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)))
    decide
  · revert v
    change ∀ v : Fin 3, finRotate 3 (finRotate 3 v) ≠ v
    decide
  · rw [(isCycle_finRotate (n := 1)).cycleFactorsFinset_eq_singleton, Finset.card_singleton]

private theorem emptyGraph_accepted :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (emptyGraph 1)) = true := by
  classical
  simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, 1, fun v => Fin.elim0 v, ?_⟩
  simp [Equiv.Perm.cycleFactorsFinset_one]

private theorem twoTri_two_accepted :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (twoTri 2)) = true := by
  classical
  simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  let c₁ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 4 5
  refine ⟨by unfold WellFormed; decide, c₁ * c₂, fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert v
    change ∀ v : Fin 6, v ≠ (c₁ * c₂) v ∧
      (((v : ℕ), (((c₁ * c₂) v : Fin 6) : ℕ)) ∈
          ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ)) ∨
        ((((c₁ * c₂) v : Fin 6) : ℕ), (v : ℕ)) ∈
          ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ)))
    decide
  · revert v
    change ∀ v : Fin 6, (c₁ * c₂) ((c₁ * c₂) v) ≠ v
    decide
  · have hc₁ : c₁.IsCycle := by
      refine ⟨0, by decide, fun x hx => ?_⟩
      revert hx
      revert x
      decide
    have hc₂ : c₂.IsCycle := by
      refine ⟨3, by decide, fun x hx => ?_⟩
      revert hx
      revert x
      decide
    have hdisj : Equiv.Perm.Disjoint c₁ c₂ := by
      intro x
      revert x
      decide
    rw [hdisj.cycleFactorsFinset_mul_eq_union, hc₁.cycleFactorsFinset_eq_singleton,
      hc₂.cycleFactorsFinset_eq_singleton]
    exact (Finset.card_union_le _ _).trans (by simp)

private theorem emptyGraph_zero_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (emptyGraph 0)) = false := by
  have hw : ¬ WellFormed (emptyGraph 0) := by unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, hw]

private theorem tri_zero_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (tri 0)) = false := by
  have hw : ¬ WellFormed (tri 0) := by unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, hw]

private theorem malformed_loop_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec
      (bitEncode ((1, [(0, 0)], 1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)) =
      false := by
  have hw : ¬ WellFormed
      ((1, [(0, 0)], 1) : PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, hw]

private theorem malformed_reverse_edge_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec
      (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (0, 2)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)) = false := by
  have hw : ¬ WellFormed
      ((3, [(0, 1), (1, 0), (1, 2), (0, 2)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) := by
    unfold WellFormed; decide
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode, hw]

private theorem twoTri_one_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (bitEncode (twoTri 1)) = false := by
  classical
  simp only [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, hσ, hcard⟩
  have hfix : ∀ v, σ v ≠ v := fun v e => (hσ v).1.ne e.symm
  have stay : ∀ w : Fin 6, (w : ℕ) < 3 → ((σ w : Fin 6) : ℕ) < 3 := by
    intro w hw
    have h := (hσ w).1
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    revert h hw
    generalize σ w = x
    revert w x
    change ∀ w x : Fin 6, (w : ℕ) < 3 → w ≠ x ∧
      (((w : ℕ), (x : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ)) ∨
        ((x : ℕ), (w : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)] : List (ℕ × ℕ))) →
      (x : ℕ) < 3
    decide
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero, Equiv.Perm.cycleFactorsFinset_eq_empty_iff] at h0
    exact hfix 0 (by rw [h0]; rfl)
  · obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp h1
    have hc := (Equiv.Perm.cycleFactorsFinset_eq_singleton_iff.mp hτ).1
    obtain ⟨i, -, hi⟩ := (hc.sameCycle (hfix 0) (hfix 3)).exists_pow_eq'
    have key : ∀ j : ℕ, (((σ ^ j) 0 : Fin 6) : ℕ) < 3 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact stay _ ih
    have := key i
    rw [hi] at this
    exact absurd this (by decide)

private theorem undecodable_rejected :
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec [true] = false := by
  have hd : bitDecode (α := PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance) [true] =
      none := rfl
  simp [partitionIntoHamiltonianSubgraphsUndirectedBoundedDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (tri 1)).length ∧
      R (bitEncode (tri 1), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (emptyGraph 1)).length ∧
      R (bitEncode (emptyGraph 1), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoTri 2)).length ∧
      R (bitEncode (twoTri 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (twoTri 1)).length →
      R (bitEncode (twoTri 1), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (emptyGraph 0)).length →
      R (bitEncode (emptyGraph 0), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (tri 0)).length →
      R (bitEncode (tri 0), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((1, [(0, 0)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)).length →
      R (bitEncode ((1, [(0, 0)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (0, 2)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance)).length →
      R (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (0, 2)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := partitionIntoHamiltonianSubgraphsUndirectedBounded_mem_NP
  refine ⟨p, R, hR, (h _).mp tri_accepted, (h _).mp emptyGraph_accepted,
    (h _).mp twoTri_two_accepted, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode (twoTri 1), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [twoTri_one_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (emptyGraph 0), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [emptyGraph_zero_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (tri 0), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [tri_zero_rejected] at ha
      contradiction
  · cases hr : R (bitEncode ((1, [(0, 0)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [malformed_loop_rejected] at ha
      contradiction
  · cases hr : R (bitEncode ((3, [(0, 1), (1, 0), (1, 2), (0, 2)], 1) :
        PartitionIntoHamiltonianSubgraphsUndirectedBoundedInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [malformed_reverse_edge_rejected] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [undecodable_rejected] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBoundedMemNP
