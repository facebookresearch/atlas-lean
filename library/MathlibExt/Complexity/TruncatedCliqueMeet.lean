/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # Truncation in an AND approximation by clique indicators -/

@[expose] public section

namespace CliqueMeet

/-- **A support is a clique when every pair of distinct members is adjacent.**
For an adjacency predicate on vertices, the indicator on a finite support is true exactly
when all its distinct ordered pairs are edges. An empty or singleton support always passes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Lemma 13.11, approximate meet operation, pp. 244–245,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the support indicator used in
the monotone approximation. -/
abbrev holds {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  (S : Set V).Pairwise E

/-- **Candidate supports at a truncated conjunction.**
For a left and right family, form the union of each pair of supports. Drop unions having
more than $k$ vertices. The resulting family is a finite set, so repeated unions coalesce.
No sunflower replacement is made by this operation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Lemma 13.11, approximate meet operation, pp. 244–245,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the stage before sunflower
compression in the source's meet. -/
def truncated {V : Type*} [DecidableEq V] (L R : Finset (Finset V)) (k : Nat) : Finset (Finset V) :=
  ((L ×ˢ R).image fun p => p.1 ∪ p.2).filter fun U => U.card ≤ k

private theorem mem_trunc {V : Type*} [DecidableEq V] (L R : Finset (Finset V)) (k : Nat)
    (U : Finset V) : U ∈ truncated L R k ↔ ∃ s ∈ L, ∃ t ∈ R, U = s ∪ t ∧ U.card ≤ k := by
  simp [truncated,eq_comm,and_assoc]; aesop

/-- **No false positives before compression.**
For any adjacency relation and size cutoff, if a retained union is a clique then some left
support and some right support were cliques.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Lemma 13.11, approximate meet operation, pp. 244–245,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the source's one-sidedness
for the union and deletion stages. -/
theorem sound {V : Type*} [DecidableEq V] (E : V → V → Prop) (L R : Finset (Finset V)) (k : Nat)
    (h : ∃ U ∈ truncated L R k, holds E U) :
    (∃ s ∈ L, holds E s) ∧ (∃ t ∈ R, holds E t) := by
  obtain ⟨U,hm,hU⟩ := h; obtain ⟨s,hs,t,ht,rfl,_⟩ := (mem_trunc _ _ _ _).1 hm
  exact ⟨⟨s,hs,hU.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩,
    ⟨t,ht,hU.mono (Finset.coe_subset.2 Finset.subset_union_right)⟩⟩

private theorem planted {V : Type*} (K S : Finset V) (h : 2 ≤ S.card) :
    holds (fun x y => x ∈ K ∧ y ∈ K ∧ x ≠ y) S ↔ S ⊆ K := by
  constructor
  · intro ok x hx
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases e : x=a
    · subst x; exact (ok ha hb ne).1
    · exact (ok hx ha e).1
  · exact fun sub _ hx _ hy ne => ⟨sub hx,sub hy,ne⟩

/-- **Exact loss criterion on a planted clique.**
If every support in each family has at least two vertices, then both families contain a
clique of the graph with edges only inside $K$ exactly when both contain a support inside $K$.
Moreover, the truncated output accepts exactly when an input pair inside $K$ has union size
at most $k$. In particular, on a positive AND input a false negative means every such union
exceeds the cutoff. Supports with fewer than two vertices are excluded here; a singleton is a
clique by itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Lemma 13.11, approximate meet operation, pp. 244–245,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This states precisely the deterministic
planted-graph truncation condition. -/
theorem planted_iff {V : Type*} [DecidableEq V] (K : Finset V) (L R : Finset (Finset V)) (k : Nat)
    (hl : ∀ s ∈ L, 2 ≤ s.card) (hr : ∀ t ∈ R, 2 ≤ t.card) :
    ((∃ s ∈ L, holds (fun x y => x ∈ K ∧ y ∈ K ∧ x ≠ y) s) ∧
     (∃ t ∈ R, holds (fun x y => x ∈ K ∧ y ∈ K ∧ x ≠ y) t) ↔
      (∃ s ∈ L, s ⊆ K) ∧ (∃ t ∈ R, t ⊆ K)) ∧
    ((∃ U ∈ truncated L R k, holds (fun x y => x ∈ K ∧ y ∈ K ∧ x ≠ y) U) ↔
      ∃ s ∈ L, ∃ t ∈ R, s ⊆ K ∧ t ⊆ K ∧ (s ∪ t).card ≤ k) := by
  constructor
  · constructor
    · rintro ⟨⟨s,hs,a⟩,⟨t,ht,b⟩⟩
      exact ⟨⟨s,hs,(planted _ _ (hl _ hs)).1 a⟩,⟨t,ht,(planted _ _ (hr _ ht)).1 b⟩⟩
    · rintro ⟨⟨s,hs,a⟩,⟨t,ht,b⟩⟩
      exact ⟨⟨s,hs,(planted _ _ (hl _ hs)).2 a⟩,⟨t,ht,(planted _ _ (hr _ ht)).2 b⟩⟩
  · constructor
    · rintro ⟨U,hm,ok⟩; obtain ⟨s,hs,t,ht,rfl,sz⟩ := (mem_trunc _ _ _ _).1 hm
      have h := (planted K _ ((hl _ hs).trans (Finset.card_le_card Finset.subset_union_left))).1 ok
      exact ⟨s,hs,t,ht,fun _ hx => h (Finset.mem_union_left _ hx),
        fun _ hx => h (Finset.mem_union_right _ hx),sz⟩
    · rintro ⟨s,hs,t,ht,a,b,sz⟩; refine ⟨s ∪ t,(mem_trunc _ _ _ _).2 ⟨s,hs,t,ht,rfl,sz⟩,?_⟩
      exact fun _ hx _ hy ne => ⟨Finset.union_subset a b hx,Finset.union_subset a b hy,ne⟩

end CliqueMeet
