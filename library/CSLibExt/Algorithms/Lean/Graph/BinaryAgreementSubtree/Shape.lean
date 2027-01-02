/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Witness

/-!
# Isomorphism of the represented agreement subtrees

The cluster certificate identifies unordered rooted shapes. Recover the matching of
the two child splits inductively and apply it to the actual pruned outputs.
-/

public section

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree

open Finset

variable {n : ℕ}
private abbrev Tree (n : ℕ) := FreeMagma (Fin n)
local notation "trim" =>
  MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees.restrict

/-- **Rooted label-preserving isomorphism of full binary trees.** Leaves must carry
identical labels; at each internal node match the two children either directly or after
a swap. The root is preserved, but the planar ordering of siblings is not.

Source: Martin and Thatte, [§1.2, p. 3](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
labeled isomorphism. Its recursive binary form is used here. -/
@[expose] def SameShape : FreeMagma (Fin n) → FreeMagma (Fin n) → Prop
  | .of i,.of j => i = j
  | .mul A B,.mul C D => (SameShape A C ∧ SameShape B D) ∨ (SameShape A D ∧ SameShape B C)
  | _,_ => False

private lemma hasLeaf (T : Tree n) : (leaves T).Nonempty := by
  induction T using FreeMagma.rec with
  | of i => simp [leaves]
  | mul l r ih _ => exact ih.mono subset_union_left

private theorem fork_large {A B : Tree n} (ord : Unique (A * B)) :
    1 < (leaves (A * B)).card := by
  change 1 < (leaves A ∪ leaves B).card; rw [card_union_of_disjoint ord.1]
  have a := card_pos.mpr (hasLeaf A); have b := card_pos.mpr (hasLeaf B); omega

/-- **Cluster equality is isomorphism when the leaf labels are unique.** On two
full binary trees with the same leaf set, equal cluster families are equivalent to
matching all nodes recursively up to label-preserving sibling swaps.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for the rooted
isomorphism notion. The cluster characterization is proved here on binary expressions. -/
theorem family_eq_iff {A U : FreeMagma (Fin n)} (a : Unique A) (b : Unique U)
    (labels : leaves A = leaves U) : family A = family U ↔ SameShape A U := by
  have entire (T : Tree n) (ok : Unique T) : trim (family T) (leaves T) = family T := by
    have h := hierarchy ok; ext K; constructor
    · intro m; obtain ⟨C,mc,rfl⟩ := mem_image.mp (mem_filter.mp m).1
      rwa [inter_eq_left.mpr (h.2.1 C mc).2]
    · intro m
      exact mem_filter.mpr ⟨mem_image.mpr ⟨K,m,inter_eq_left.mpr (h.2.1 K m).2⟩,(h.2.1 _ m).1⟩
  have sameLabels {T U : Tree n} (h : SameShape T U) : leaves T = leaves U := by
    induction T using FreeMagma.rec generalizing U with
    | of i => cases U with
              | of j => exact congrArg (fun a : Fin n => ({a} : Finset _)) h
              | mul => contradiction
    | mul L R ih jh =>
      cases U with
      | of => contradiction
      | mul C D =>
        change leaves L ∪ leaves R = leaves C ∪ leaves D
        rcases h with ⟨p,q⟩ | ⟨p,q⟩
        · rw [ih p,jh q]
        · rw [ih p,jh q,union_comm]
  induction A using FreeMagma.rec generalizing U with
  | of i =>
    cases U with
    | of j =>
      have eq : i = j := by simpa [leaves] using labels
      subst j; exact ⟨fun _ => rfl,fun _ => rfl⟩
    | mul C D =>
      have sz := fork_large b; change 1 < (leaves (C.mul D)).card at sz
      rw [← labels] at sz; simp [leaves] at sz
  | mul A B ih jh =>
    cases U with
    | of j =>
      have sz := fork_large a; change 1 < (leaves (A.mul B)).card at sz
      rw [labels] at sz; simp [leaves] at sz
    | mul C D =>
      have eq : leaves A ∪ leaves B = leaves C ∪ leaves D := labels
      let Y := leaves (A * B)
      have noSide (L R : Tree n) (d : Disjoint (leaves L) (leaves R)) :
          ¬ leaves L ∪ leaves R ⊆ leaves L := by
        obtain ⟨x,m⟩ := hasLeaf R
        exact fun sub => disjoint_left.mp d (sub (mem_union_right _ m)) m
      have fromMatch {L R U V : Tree n} {X Z : Finset (Fin n)}
          (d : Disjoint (leaves L) (leaves R)) (e : Disjoint (leaves U) (leaves V))
          (u : Unique L) (v : Unique U) (left : Y = leaves L ∪ leaves R)
          (right : Y = leaves U ∪ leaves V) (cov : Y = X ∪ Z)
          (p : Agrees L U X) (q : Agrees R V Z) :
          leaves L = leaves U ∧ family L = family U := by
        have fills {H K : Finset (Fin n)} (full : Y = H ∪ K) (dis : Disjoint H K)
            (xh : X ⊆ H) (zk : Z ⊆ K) : H = X := by
          apply Subset.antisymm _ xh; intro x m
          have mem : x ∈ Y := full ▸ mem_union_left _ m
          rcases mem_union.mp (cov ▸ mem) with l | r
          · exact l
          · exact (disjoint_left.mp dis m (zk r)).elim
        have l := fills left d p.1 q.1; have r := fills right e p.2.1 q.2.1
        have t := p.2.2; rw [← l,entire L u,l,← r,entire U v] at t
        exact ⟨l.trans r.symm,t⟩
      constructor
      · intro t; have h : Agrees (A * B) (C * D) Y :=
          ⟨Subset.rfl,labels ▸ Subset.rfl,congrArg (fun H => trim H Y) t⟩
        rcases alternatives a.1 b.1 h with l | r | l | r | ⟨X,Z,z,p,q⟩ | ⟨X,Z,z,p,q⟩
        · exact (noSide A B a.1 l.1).elim
        · exact (noSide B A a.1.symm (union_comm (leaves A) (leaves B) ▸ r.1)).elim
        · exact (noSide C D b.1 (eq ▸ l.2.1)).elim
        · exact (noSide D C b.1.symm ((eq.trans (union_comm ..)) ▸ r.2.1)).elim
        · have l := fromMatch a.1 b.1 a.2.1 b.2.1 rfl eq z p q
          have r := fromMatch a.1.symm b.1.symm a.2.2 b.2.2 (union_comm ..)
            (eq.trans (union_comm ..))
            (z.trans (union_comm ..)) q p
          exact .inl ⟨(ih a.2.1 b.2.1 l.1).mp l.2,(jh a.2.2 b.2.2 r.1).mp r.2⟩
        · have l := fromMatch a.1 b.1.symm a.2.1 b.2.2 rfl (eq.trans (union_comm ..)) z p q
          have r := fromMatch a.1.symm b.1 a.2.2 b.2.1 (union_comm ..) eq
            (z.trans (union_comm ..)) q p
          exact .inr ⟨(ih a.2.1 b.2.2 l.1).mp l.2,(jh a.2.2 b.2.1 r.1).mp r.2⟩
      · intro h; change insert (leaves A ∪ leaves B) (family A ∪ family B) =
                          insert (leaves C ∪ leaves D) (family C ∪ family D)
        rcases h with ⟨p,q⟩ | ⟨p,q⟩
        · rw [eq,(ih a.2.1 b.2.1 (sameLabels p)).mpr p,(jh a.2.2 b.2.2 (sameLabels q)).mpr q]
        · rw [eq,(ih a.2.1 b.2.2 (sameLabels p)).mpr p,(jh a.2.2 b.2.1 (sameLabels q)).mpr q,
            union_comm (family D)]

/-- **The maximizing labels give isomorphic pruned trees.** If no label repeats within
either input, the restrictions are both absent, or both present and recursively label-isomorphic,
allowing independent sibling swaps. The first restriction is returned by `witness`.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for the rooted
agreement objective. The explicit isomorphism criterion for the computed output is proved here. -/
theorem witness_shape {A B : FreeMagma (Fin n)} (a : Unique A) (b : Unique B) :
    match witness A B, prune (solve A B) B with
    | none,none => True
    | some t,some u => SameShape t u
    | _,_ => False := by
  let Y := solve A B; have ok := (solve_spec a b).1
  have cert := witness_spec a b; have right := (prune_spec Y B).1.trans (inter_eq_right.mpr ok.2.1)
  cases l : witness A B with
  | none =>
    cases r : prune (solve A B) B with
    | none => trivial
    | some u =>
      have none : Y = ∅ := by simpa [l] using cert.1.symm
      have eq : leaves u = Y := by simpa [Y,r] using right
      exact (hasLeaf u).ne_empty (eq.trans none)
  | some t =>
    cases r : prune (solve A B) B with
    | none =>
      have none : Y = ∅ := by simpa [Y,r] using right.symm
      have eq : leaves t = Y := by simpa [l,Y] using cert.1
      exact (hasLeaf t).ne_empty (eq.trans none)
    | some u =>
      have land : leaves t = Y := by simpa [l,Y] using cert.1
      have rand : leaves u = Y := by simpa [r,Y] using right
      apply (family_eq_iff (prune_unique Y a l) (prune_unique Y b r) (land.trans rand.symm)).mp
      simpa [l,r] using cert.2

end Cslib.Algorithms.Lean.BinaryAgreementSubtree
