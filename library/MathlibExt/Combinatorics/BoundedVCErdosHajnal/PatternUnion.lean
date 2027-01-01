/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.VCBlockade
import MathlibExt.Combinatorics.Ramsey
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Homogeneous sets in the pattern of a blockade

A homogeneous index set in the pattern of an approximately pure blockade gives a restricted
union of blocks. The error at a vertex counts its own block and exceptions in the other blocks.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- All off-diagonal entries on `S` have color `c`. -/
@[expose] public def Hom {V : Type*} (R : V → V → Bool) (c : Bool) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y = c

/-- Every row on `S` has at most a `1/q` fraction of entries distinct from `c`, counting the
entry on the diagonal as well. -/
@[expose] public def Restricted {V : Type*} (R : V → V → Bool) (c : Bool) (q : ℕ)
    (S : Finset V) : Prop := ∀ x ∈ S, q * (S.filter fun y => R x y ≠ c).card ≤ S.card

/-- The finite Ramsey theorem for a symmetric Boolean table. The bound can be taken to be at
least any prescribed starting value `l`. -/
public theorem ramsey_table (r l : ℕ) : ∃ k ≥ l, ∀ R : Fin k → Fin k → Bool,
    (∀ i j, R i j = R j i) → ∃ I : Finset (Fin k), I.card = r ∧ ∃ c, Hom R c I := by
  classical
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (r := 2) (k := r) (by decide)
  let k := max N l
  let e : Fin N ↪ Fin k := (Fin.castLEOrderEmb (le_max_left N l)).toEmbedding
  refine ⟨k, le_max_right .., fun R sym => ?_⟩
  let f (p : Finset (Fin N)) : Fin 2 :=
    if ∃ i ∈ p, ∃ j ∈ p, i ≠ j ∧ R (e i) (e j) = true then 1 else 0
  obtain ⟨S, hS, c, hc⟩ := hN f
  refine ⟨S.map e, by simpa using hS, decide (c = 1), ?_⟩
  rintro _ hx _ hy ne
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  have nij : i ≠ j := fun eq => ne (congrArg e eq)
  have h := hc {i, j} (mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj),
    card_pair nij⟩)
  have ev : f {i, j} = if R (e i) (e j) then 1 else 0 := by
    simp [f, nij, nij.symm, sym (e j) (e i)]
  rw [ev] at h
  rw [← h]
  cases R (e i) (e j) <;> decide

/-- Assign a symmetric color to each pair of distinct blocks, with at most `1/k` of the
opposite block in error at every vertex, when every pair is `1/k`-pure. -/
public theorem exists_palette {V : Type*} {R : V → V → Bool} {k m : ℕ} (B : Fin m → Finset V)
    (hp : ∀ i j, i ≠ j → ReciprocalPure R k (B i) (B j)) :
    ∃ P : Fin m → Fin m → Bool, (∀ i j, P i j = P j i) ∧ ∀ i j, i ≠ j → ∀ x ∈ B i,
      k * ((B j).filter fun y => R x y ≠ P i j).card ≤ (B j).card := by
  classical
  let pal i j := if h : i = j then false else Classical.choose (hp i j h)
  let P (i j : Fin m) := pal (min i j) (max i j)
  refine ⟨P, fun i j => by simp [P, min_comm, max_comm], ?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with h | h
  · simpa only [P, min_eq_left h.le, max_eq_right h.le, pal, dite_eq_right ne] using
      (Classical.choose_spec (hp i j ne)).1
  · simpa only [P, min_eq_right h.le, max_eq_left h.le, pal, dite_eq_right ne.symm] using
      (Classical.choose_spec (hp j i ne.symm)).2

/-- Suppose the blocks are pairwise disjoint, each of size `w`, and every row has at most a
`1/k` fraction of errors toward each other block relative to the approximating color. If
`2q ≤ k`, the union of any homogeneous set of at least `2q` block indices is `1/q`-restricted
in its homogeneous color. -/
public theorem restricted_union {V : Type*} [DecidableEq V] {R : V → V → Bool} {k m q w : ℕ}
    (B : Fin m → Finset V) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hw : ∀ i, (B i).card = w)
    (P : Fin m → Fin m → Bool) (he : ∀ i j, i ≠ j → ∀ x ∈ B i,
      k * ((B j).filter fun y => R x y ≠ P i j).card ≤ (B j).card)
    (I : Finset (Fin m)) {c : Bool} (hI : Hom P c I) (hq : 2 * q ≤ k) (hi : 2 * q ≤ I.card) :
    Restricted R c q (I.biUnion B) := by
  intro x hx
  obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx
  let cnt (j) := ((B j).filter fun y => R x y ≠ c).card
  have few (j) (hj : j ∈ I.erase i) : 2 * q * cnt j ≤ w := by
    have ne := (ne_of_mem_erase hj).symm
    have hu := he i j ne x hxi
    rw [hI i hiI j (mem_of_mem_erase hj) ne, hw] at hu
    exact (Nat.mul_le_mul_right _ hq).trans hu
  have diag : cnt i ≤ w := (card_le_card (filter_subset ..)).trans (hw i).le
  have hdis : (I : Set (Fin m)).PairwiseDisjoint B := fun i _ j _ => dis i j
  have htotal : ((I.biUnion B).filter fun y => R x y ≠ c).card ≤ ∑ j ∈ I, cnt j := by
    rw [filter_biUnion]
    exact card_biUnion_le
  have total := Nat.mul_le_mul_left (2 * q) htotal
  rw [mul_sum, ← add_sum_erase _ _ hiI] at total
  have hl := sum_le_sum few
  simp only [sum_const, card_erase_of_mem hiI, smul_eq_mul] at hl
  have bound := Nat.mul_le_mul hi diag
  rw [card_biUnion hdis]
  simp only [hw, sum_const, smul_eq_mul]
  have le := Nat.mul_le_mul_right w (Nat.sub_le I.card 1)
  rw [mul_assoc] at total
  omega

end MathlibExt.Combinatorics.PureBlocks
