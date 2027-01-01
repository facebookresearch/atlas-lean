/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Restriction
import Mathlib.Data.List.MinMax

/-!
# Maximum agreement by a table of subtree pairs

Assume no leaf label is repeated within either input tree. A row has the shape of the second
tree. Each entry is a largest agreeing set for the first subtree and the second subtree rooted
at that node. Build rows bottom up
in the first tree and compute each new row bottom up in the second tree. Comparing all
six candidates is essential: skipping a root, or swapping its children, may be optimal.
-/

public section

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree

open Finset

variable {n : ℕ}
private abbrev T (n : ℕ) := FreeMagma (Fin n)
private abbrev S (n : ℕ) := Finset (Fin n)

private def Best (A B : T n) (X : S n) := Agrees A B X ∧ ∀ Y, Agrees A B Y → Y.card ≤ X.card
private def common (A B : T n) := leaves A ∩ leaves B

private theorem simple {A B : T n} (sm : (common A B).card ≤ 1) : Best A B (common A B) :=
  ⟨small_agrees inter_subset_left inter_subset_right sm,
    fun _ h => card_le_card (subset_inter h.1 h.2.1)⟩

private def choices (a b c d e f : S n) : List (S n) := [a,b,c,d,e,f]
private def largest (a b c d e f : S n) :=
  (choices a b c d e f).maxOn Finset.card (by simp [choices])

private theorem step {A B C D : T n} (ab : Disjoint (leaves A) (leaves B))
    (cd : Disjoint (leaves C) (leaves D)) {a b c d ac bd ad bc : S n}
    (ha : Best A (C * D) a) (hb : Best B (C * D) b) (hc : Best (A * B) C c)
    (hd : Best (A * B) D d) (hac : Best A C ac) (hbd : Best B D bd)
    (had : Best A D ad) (hbc : Best B C bc) :
    Best (A * B) (C * D) (largest a b c d (ac ∪ bd) (ad ∪ bc)) := by
  let terms := choices a b c d (ac ∪ bd) (ad ∪ bc)
  have ma : Agrees (A * B) (C * D) a := ((skip_iff ab).mp ha.1).1
  have mb : Agrees (A * B) (C * D) b := swap_agree.mpr ((skip_iff ab.symm).mp hb.1).1
  have mc : Agrees (A * B) (C * D) c := ((skip_iff cd).mp hc.1.symm).1.symm
  have md : Agrees (A * B) (C * D) d := (swap_agree.mpr ((skip_iff cd.symm).mp hd.1.symm).1).symm
  have me := join ab cd hac.1 hbd.1
  have mf := (swap_agree.mpr (join ab cd.symm had.1 hbc.1).symm).symm
  have valid (X) (m : X ∈ terms) : Agrees (A * B) (C * D) X := by
    simp only [terms,choices,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let z := largest a b c d (ac ∪ bd) (ad ∪ bc)
  have win {X} (m : X ∈ terms) : X.card ≤ z.card := List.le_apply_maxOn_of_mem (f := Finset.card) m
  refine ⟨valid _ List.maxOn_mem,?_⟩; intro Y h
  rcases alternatives ab cd h with h | h | h | h | ⟨X,Z,rfl,hx,hz⟩ | ⟨X,Z,rfl,hx,hz⟩
  · exact (ha.2 Y h).trans (win (by simp [terms,choices]))
  · exact (hb.2 Y h).trans (win (by simp [terms,choices]))
  · exact (hc.2 Y h).trans (win (by simp [terms,choices]))
  · exact (hd.2 Y h).trans (win (by simp [terms,choices]))
  · have dis := ab.mono hac.1.1 hbd.1.1
    apply le_trans _ (win (X := ac ∪ bd) (by simp [terms,choices]))
    rw [card_union_of_disjoint dis]
    exact (card_union_le X Z).trans (Nat.add_le_add (hac.2 X hx) (hbd.2 Z hz))
  · have dis := ab.mono had.1.1 hbc.1.1
    apply le_trans _ (win (X := ad ∪ bc) (by simp [terms,choices]))
    rw [card_union_of_disjoint dis]
    exact (card_union_le X Z).trans (Nat.add_le_add (had.2 X hx) (hbc.2 Z hz))

-- The recursive type stores actual child rows, so no lookup with a missing key is needed.
private def Row : T n → Type
  | .of _ => S n
  | .mul C D => S n × Row C × Row D
private def top : (B : T n) → Row B → S n
  | .of _,r => r
  | .mul _ _,r => r.1
private def seed (i : Fin n) : (B : T n) → Row B
  | .of j => common (.of i) (.of j)
  | .mul C D => (common (.of i) (C * D),seed i C,seed i D)
private def combine (A B : T n) : (U : T n) → Row U → Row U → Row U
  | .of i,_,_ => common (A * B) (.of i)
  | .mul C D,a,b =>
    let l := combine A B C a.2.1 b.2.1; let r := combine A B D a.2.2 b.2.2
    (largest a.1 b.1 (top C l) (top D r) (top C a.2.1 ∪ top D b.2.2)
      (top D a.2.2 ∪ top C b.2.1),l,r)
private def row (U : T n) : (A : T n) → Row U
  | .of x => seed x U
  | .mul A B => combine A B U (row U A) (row U B)

private def Good (A : T n) : (U : T n) → Row U → Prop
  | .of i,r => Best A (.of i) r
  | .mul C D,r => Best A (C * D) r.1 ∧ Good A C r.2.1 ∧ Good A D r.2.2
private theorem entry {A U : T n} {r : Row U} (h : Good A U r) : Best A U (top U r) := by
  cases U <;> first | exact h | exact h.1
private theorem seed_good (i : Fin n) (U : T n) : Good (.of i) U (seed i U) := by
  have single (B : T n) : Best (.of i) B (common (.of i) B) := simple
    ((card_le_card (inter_subset_left (s₁ := leaves (.of i)) (s₂ := leaves B))).trans
      (by simp [leaves]))
  induction U using FreeMagma.rec with
  | of j => exact single _
  | mul C D ih jh => exact ⟨single _,ih,jh⟩
private theorem combine_good {A B : T n} (ab : Disjoint (leaves A) (leaves B)) (U : T n)
    (ok : Unique U) (a b : Row U) (ha : Good A U a) (hb : Good B U b) :
    Good (A * B) U (combine A B U a b) := by
  induction U using FreeMagma.rec with
  | of i => exact simple ((card_le_card (inter_subset_right (s₁ := leaves (A * B))
      (s₂ := leaves (.of i)))).trans (by simp [leaves]))
  | mul C D ih jh =>
    have l := ih ok.2.1 a.2.1 b.2.1 ha.2.1 hb.2.1
    have r := jh ok.2.2 a.2.2 b.2.2 ha.2.2 hb.2.2
    exact ⟨step ab ok.1 ha.1 hb.1 (entry l) (entry r) (entry ha.2.1) (entry hb.2.2)
      (entry ha.2.2) (entry hb.2.1),l,r⟩
private theorem row_good (U : T n) (u : Unique U) (A : T n) (a : Unique A) :
    Good A U (row U A) := by
  induction A using FreeMagma.rec with
  | of i => exact seed_good i U
  | mul A B ih jh => exact combine_good a.1 U u _ _ (ih a.2.1) (jh a.2.2)

/-- **Maximum agreement leaf set for two rooted binary trees.** Assume each label occurs at
most once per input tree. Compute a row of
witness sets for every first-tree node against the second tree's nodes. A fork pair tries
four root skips and the unions for the two possible pairings of children. Original leaf
labels, not merely the best cardinality, are returned.

Source: Martin and Thatte, [§1.2, Proposition 2](https://arxiv.org/pdf/1201.5168v5#page=4),
for joining child agreement subtrees. The full maximizing table is proved here. -/
def solve (A B : FreeMagma (Fin n)) : Finset (Fin n) := top B (row B A)

/-- **Global maximum over original leaf subsets.** For inputs whose labels occur at
most once per tree, the returned labels occur in both trees and induce equal cluster families
after restriction. Their cardinality bounds every agreeing subset, even when the two input
alphabets are not identical.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for the rooted
maximum-agreement objective. The constructive optimality theorem is proved here. -/
theorem solve_spec {A B : FreeMagma (Fin n)} (a : Unique A) (b : Unique B) :
    Agrees A B (solve A B) ∧ IsGreatest {k | ∃ Y, Agrees A B Y ∧ Y.card = k} (solve A B).card := by
  obtain ⟨h,bound⟩ := entry (row_good B b A a)
  exact ⟨h,⟨_,h,rfl⟩,fun _ ⟨Y,m,eq⟩ => eq ▸ bound Y m⟩

end Cslib.Algorithms.Lean.BinaryAgreementSubtree
