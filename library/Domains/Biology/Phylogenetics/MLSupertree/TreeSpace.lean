/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Sym2

/-! # Split coordinates of the unrooted BHV tree space -/

open Finset

@[expose] public section

namespace Domains.Biology.Phylogenetics.MLSupertree

variable {S : Type} [Fintype S] [DecidableEq S]

/-- An unordered split has two nonempty sides that partition the leaf set. Pendant branches
are included as splits with a singleton side.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1),
for the branch coordinates, and Semple and Steel, *Phylogenetics* (2003), §3.1, for edge splits. -/
def IsSplit (L : Finset S) (a : Sym2 (Finset S)) : Prop :=
  ∃ A B : Finset S, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = L ∧ a = s(A, B)

/-- A tree in unrooted split coordinates. A vanishing coordinate represents a contracted branch.
The positive coordinates come from compatible splits, with compatibility tested relative to `L`.
The two sides of an unordered split are never separate coordinates.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1),
and Semple and Steel, *Phylogenetics* (2003), §3.1 (the split-equivalence theorem). -/
structure Tree (L : Finset S) where
  /-- Branch length at each unordered pair of sides. -/
  length : Sym2 (Finset S) → ℝ
  /-- Branch lengths are nonnegative. -/
  nonneg : ∀ a, 0 ≤ length a
  /-- Only splits of `L` can carry positive length. -/
  split_of_pos : ∀ a, 0 < length a → IsSplit L a
  /-- Any two positive splits have an empty intersection between a side of each. -/
  compatible : ∀ A B C D : Finset S, 0 < length s(A, B) → 0 < length s(C, D) →
    Disjoint A C ∨ Disjoint A D ∨ Disjoint B C ∨ Disjoint B D

/-- The bounded parameter space: each branch length is at most `g₀`. Internal coordinates can
vanish, so the space includes the unresolved faces of its orthants.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
abbrev BoundedTree (L : Finset S) (g₀ : ℝ) := {T : Tree L // ∀ a, T.length a ≤ g₀}

/-- A resolved tree has a positive coordinate for each edge of a binary tree on `L`. For at
least three leaves this is `2 |L| − 3` positive coordinates, including all pendant branches.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Tree.Resolved {L : Finset S} (T : Tree L) : Prop := by
  classical
  exact (univ.filter (fun a => 0 < T.length a)).card = 2 * L.card - 3

/-- Two split profiles belong to a common closed orthant if their positive supports are both
contained in the positive support of a single tree. The straight segment between them then
lies in that orthant.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, BHV orthants](https://arxiv.org/abs/2105.01723v1). -/
def Tree.SameOrthant {L : Finset S} (T U : Tree L) : Prop :=
  ∃ W : Tree L, ∀ a, 0 < T.length a ∨ 0 < U.length a → 0 < W.length a

/-- The Euclidean length of a straight segment in split coordinates.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, BHV metric](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Tree.segmentLength {L : Finset S} (T U : Tree L) : ℝ :=
  Real.sqrt (∑ a : Sym2 (Finset S), (T.length a - U.length a) ^ 2)

/-- BHV distance, the infimum of the lengths of polygonal paths whose successive segments
stay in single orthants of the tree complex. The paths live in the whole tree space, not
only in the bounded parameter space.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, BHV metric](https://arxiv.org/abs/2105.01723v1). -/
noncomputable def Tree.bhvDistance {L : Finset S} (T U : Tree L) : ℝ :=
  sInf {d | ∃ n : ℕ, ∃ p : Fin (n + 1) → Tree L, p 0 = T ∧ p (Fin.last n) = U ∧
    (∀ i : Fin n, (p i.castSucc).SameOrthant (p i.succ)) ∧
    d = ∑ i : Fin n, (p i.castSucc).segmentLength (p i.succ)}

/-- Branch lengths on the restriction to a set of leaves: intersect both split sides with `A`,
discard splits that no longer split the retained leaves, and sum lengths when several original
edges restrict to the same split. Summing implements suppression of degree-two vertices.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2, restriction of an unrooted tree](https://arxiv.org/abs/2105.01723v1).

The split-coordinate formula is derived here from the connecting-subtree definition. -/
noncomputable def Tree.restrictedLength {L : Finset S} (T : Tree L) (A : Finset S)
    (a : Sym2 (Finset S)) : ℝ := by
  classical
  exact if IsSplit A a then
    ∑ b : Sym2 (Finset S), if Sym2.map (fun B => B ∩ A) b = a then T.length b else 0
    else 0

/-- The restriction map on all leaf subsets, represented at the interface by its split-coordinate
formula. No branch cap is imposed on a restricted tree.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1). -/
structure Restrictions (S : Type) [Fintype S] [DecidableEq S] where
  /-- A tree restricted to one leaf subset. -/
  restrict : (A : Finset S) → Tree (univ : Finset S) → Tree A
  /-- Restricted branch lengths are the sums of lengths of the contracted paths. -/
  length_eq : ∀ A T a, (restrict A T).length a = T.restrictedLength A a

/-- In the full leaf set, the compatibility condition for two positive coordinates is the
existing `Splits.Compatible` predicate on the chosen sides.

Source: Semple and Steel, *Phylogenetics* (2003), §3.1, split compatibility.

This bridge between the unordered coordinates and Atlas's chosen-side API is derived here. -/
theorem Tree.compatible_full (T : Tree (univ : Finset S)) (A B : Finset S)
    (hA : 0 < T.length s(A, Aᶜ)) (hB : 0 < T.length s(B, Bᶜ)) :
    Cslib.Bioinformatics.Phylogenetics.Splits.Compatible A B := T.compatible _ _ _ _ hA hB

private theorem restrictedLength_nonneg {L : Finset S} (T : Tree L) (A : Finset S)
    (a : Sym2 (Finset S)) : 0 ≤ T.restrictedLength A a := by
  classical
  unfold Tree.restrictedLength
  split_ifs with h
  · apply Finset.sum_nonneg
    intro b _
    split_ifs with hb
    · exact T.nonneg b
    · exact le_rfl
  · exact le_rfl

private theorem restrictedLength_pos_witness {L : Finset S} (T : Tree L) (A : Finset S)
    {a : Sym2 (Finset S)} (h : 0 < T.restrictedLength A a) :
    ∃ b : Sym2 (Finset S), Sym2.map (fun B => B ∩ A) b = a ∧ 0 < T.length b := by
  classical
  unfold Tree.restrictedLength at h
  split_ifs at h with hs
  · by_contra hbad
    have hn : ∑ b : Sym2 (Finset S),
        (if Sym2.map (fun B => B ∩ A) b = a then T.length b else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro b _
      split_ifs with hb
      · exact le_of_not_gt (fun hp => hbad ⟨b, hb, hp⟩)
      · exact le_rfl
    exact hn.not_gt h
  · exact (lt_irrefl 0 h).elim

omit [Fintype S] in
private theorem disjoint_after_inter {A B C : Finset S} (h : Disjoint A B) :
    Disjoint (A ∩ C) (B ∩ C) := by
  rw [Finset.disjoint_left] at h ⊢
  exact fun _ ha hb => h (mem_inter.mp ha).1 (mem_inter.mp hb).1

/-- Restrict an unrooted tree to a subset by pushing forward its split coordinates. Compatibility
is preserved because intersecting both sides with the retained set preserves disjointness.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2](https://arxiv.org/abs/2105.01723v1), for the restriction.

This construction of its compatible split coordinates is derived here. -/
noncomputable def Restrictions.canonical (S : Type) [Fintype S] [DecidableEq S] :
    Restrictions S where
  restrict A T :=
    { length := T.restrictedLength A
      nonneg := by exact restrictedLength_nonneg T A
      split_of_pos := by
        classical
        intro a h
        unfold Tree.restrictedLength at h
        split_ifs at h with hs
        · exact hs
        · exact (lt_irrefl 0 h).elim
      compatible := by
        intro P Q U V hPQ hUV
        obtain ⟨p, hp, hpl⟩ := restrictedLength_pos_witness T A hPQ
        obtain ⟨q, hq, hql⟩ := restrictedLength_pos_witness T A hUV
        induction p using Sym2.inductionOn with
        | _ p₁ p₂ =>
          induction q using Sym2.inductionOn with
          | _ q₁ q₂ =>
            have hc := T.compatible p₁ p₂ q₁ q₂ hpl hql
            have hi : Disjoint (p₁ ∩ A) (q₁ ∩ A) ∨ Disjoint (p₁ ∩ A) (q₂ ∩ A) ∨
                Disjoint (p₂ ∩ A) (q₁ ∩ A) ∨ Disjoint (p₂ ∩ A) (q₂ ∩ A) := by
              rcases hc with h | h | h | h
              · exact Or.inl (disjoint_after_inter h)
              · exact Or.inr (Or.inl (disjoint_after_inter h))
              · exact Or.inr (Or.inr (Or.inl (disjoint_after_inter h)))
              · exact Or.inr (Or.inr (Or.inr (disjoint_after_inter h)))
            rw [Sym2.map_mk, Sym2.eq_iff] at hp hq
            rcases hp with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩ <;>
              rcases hq with ⟨hq₁, hq₂⟩ | ⟨hq₁, hq₂⟩ <;>
              rw [hp₁, hp₂, hq₁, hq₂] at hi <;> tauto }
  length_eq := fun _ _ _ => rfl

end Domains.Biology.Phylogenetics.MLSupertree
