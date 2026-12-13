/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Free
public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs

/-!
# Rooted binary trees and agreement on their leaf labels

Assume no label is repeated within either input. In particular, siblings have disjoint sets
of leaf labels. Children may be interchanged. Compare trees by their restricted cluster
families: discard empty intersections and count equal clusters only once. Thus unary chains
introduced by deleting leaves are suppressed, and comparison retains the original labels.
-/

public section

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree

open Finset

local notation "trim" =>
  MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees.restrict

variable {n : ℕ}

/-- **Original leaf labels below a node.** A full rooted binary tree is represented by a
free magma expression whose generators are the leaf labels.

Source: Martin and Thatte, [§1.2, p. 3](https://arxiv.org/pdf/1201.5168v5#page=3), for
rooted binary trees on labeled leaves. -/
@[expose] def leaves : FreeMagma (Fin n) → Finset (Fin n)
  | .of x => {x}
  | .mul A B => leaves A ∪ leaves B

/-- **No repeated leaf labels.** At every binary node the two child label sets are
disjoint, and the same condition holds within each child.

Source: Martin and Thatte, [§§1.1–1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for
bijectively labeled leaves; we also allow two input trees to have different label sets. -/
@[expose] def Unique : FreeMagma (Fin n) → Prop
  | .of _ => True
  | .mul A B => Disjoint (leaves A) (leaves B) ∧ Unique A ∧ Unique B

/-- **All descendant clusters.** Each node contributes the set of its descendant
leaf labels. The family forgets the order of siblings but not the identities of leaves.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for labeled
rooted subtrees. The cluster representation here uses the existing restriction model. -/
@[expose] def family : FreeMagma (Fin n) → Finset (Finset (Fin n))
  | .of x => {{x}}
  | .mul A B => insert (leaves A ∪ leaves B) (family A ∪ family B)

/-- **Agreement of two rooted trees on original labels.** The selected labels lie in
both trees and the families of nonempty restricted clusters coincide. For uniquely labeled
inputs this compares the homeomorphic restrictions, not ordered syntax trees or forests.

Source: Martin and Thatte, [§1.2, p. 3](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
agreement. Equality uses the cluster-restriction operator of the three-tree decision model. -/
@[expose] def Agrees (A B : FreeMagma (Fin n)) (Y : Finset (Fin n)) :=
  Y ⊆ leaves A ∧ Y ⊆ leaves B ∧ trim (family A) Y = trim (family B) Y

private theorem root_mem (A : FreeMagma (Fin n)) : leaves A ∈ family A := by
  cases A <;> simp [leaves,family]
private theorem bounded (A : FreeMagma (Fin n)) {K} (h : K ∈ family A) : K ⊆ leaves A := by
  induction A using FreeMagma.rec with
  | of i => obtain rfl := mem_singleton.mp h; exact Subset.rfl
  | mul A B ih jh => rcases mem_insert.mp h with rfl | m
                     · exact Subset.rfl
                     · exact (mem_union.mp m).elim (fun l => (ih l).trans subset_union_left)
                         (fun r => (jh r).trans subset_union_right)

private lemma member {H : Finset (Finset (Fin n))} {Y K} :
    K ∈ trim H Y ↔ K.Nonempty ∧ ∃ C ∈ H, C ∩ Y = K := by
  simp [MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees.restrict,and_comm]

private lemma rroot {A : FreeMagma (Fin n)} {Y} (h : Y.Nonempty) (sub : Y ⊆ leaves A) :
    Y ∈ trim (family A) Y := member.mpr ⟨h,_,root_mem A,inter_eq_right.mpr sub⟩

private theorem restrict_twice (H : Finset (Finset (Fin n))) {S Y} (sub : S ⊆ Y) :
    trim (trim H Y) S = trim H S := by
  ext K; constructor
  · intro m; obtain ⟨ne,C,h,e⟩ := member.mp m; obtain ⟨_,D,md,rfl⟩ := member.mp h
    exact member.mpr ⟨ne,D,md,by simpa [inter_assoc,inter_eq_right.mpr sub] using e⟩
  · intro m; obtain ⟨ne,C,mc,rfl⟩ := member.mp m; obtain ⟨v,mv⟩ := ne
    have ncy : (C ∩ Y).Nonempty := ⟨v,mem_inter.mpr ⟨(mem_inter.mp mv).1,sub (mem_inter.mp mv).2⟩⟩
    exact member.mpr ⟨⟨v,mv⟩,_,member.mpr ⟨ncy,C,mc,rfl⟩,by rw [inter_assoc,inter_eq_right.mpr sub]⟩

/-- **Removing more labels preserves agreement.** Restricting already equal cluster
families to a smaller selected set is the same as restricting both inputs directly.

Source: the rooted restriction of Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3);
the composition identity is proved here for the cluster encoding. -/
theorem Agrees.mono {A B : FreeMagma (Fin n)} {S Y} (h : Agrees A B Y) (sub : S ⊆ Y) :
    Agrees A B S :=
  ⟨sub.trans h.1,sub.trans h.2.1,by rw [← restrict_twice (family A) sub,h.2.2,restrict_twice _ sub]⟩

/-- **Restricted clusters at a fork.** Every surviving cluster lies in a restricted
child family or is the nonempty surviving root cluster, and all these clusters occur.

Source: proved here for the rooted restriction of Martin and Thatte,
[§1.2](https://arxiv.org/pdf/1201.5168v5#page=3). -/
theorem fork_mem (A B : FreeMagma (Fin n)) (Y : Finset (Fin n)) {K} :
    K ∈ trim (family (A * B)) Y ↔
      (K.Nonempty ∧ K = (leaves A ∪ leaves B) ∩ Y) ∨
        K ∈ trim (family A) Y ∨ K ∈ trim (family B) Y := by
  constructor
  · intro m; obtain ⟨ne,C,mc,rfl⟩ := member.mp m; rcases mem_insert.mp mc with rfl | h
    · exact .inl ⟨ne,rfl⟩
    · exact .inr ((mem_union.mp h).imp (fun a => member.mpr ⟨ne,C,a,rfl⟩)
        (fun b => member.mpr ⟨ne,C,b,rfl⟩))
  · rintro (⟨ne,rfl⟩ | a | b)
    · exact member.mpr ⟨ne,_,mem_insert_self ..,rfl⟩
    · obtain ⟨ne,C,mc,rfl⟩ := member.mp a
      exact member.mpr ⟨ne,C,mem_insert_of_mem (mem_union_left _ mc),rfl⟩
    · obtain ⟨ne,C,mc,rfl⟩ := member.mp b
      exact member.mpr ⟨ne,C,mem_insert_of_mem (mem_union_right _ mc),rfl⟩

private theorem restrict_dep (A : FreeMagma (Fin n)) {X Y : Finset (Fin n)}
    (eq : ∀ v ∈ leaves A, v ∈ X ↔ v ∈ Y) : trim (family A) X = trim (family A) Y := by
  have help {C} (m : C ∈ family A) : C ∩ X = C ∩ Y := by
    ext x; by_cases mc : x ∈ C
    · simp [mc,eq x (bounded A m mc)]
    · simp [mc]
  ext K; simp only [member]; constructor <;> rintro ⟨h,C,m,same⟩ <;>
    exact ⟨h,C,m,by first | rwa [← help m] | rwa [help m]⟩

private theorem empty_restrict (A : FreeMagma (Fin n)) {Y} (apart : Disjoint (leaves A) Y) :
    trim (family A) Y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro K m; obtain ⟨ne,C,mc,rfl⟩ := member.mp m
  obtain ⟨v,h⟩ := ne
  exact disjoint_left.mp apart (bounded A mc (mem_inter.mp h).1) (mem_inter.mp h).2

private theorem swap_family (A B : FreeMagma (Fin n)) : family (A * B) = family (B * A) := by
  change insert (leaves A ∪ leaves B) (family A ∪ family B) =
    insert (leaves B ∪ leaves A) (family B ∪ family A)
  simp [union_comm]

/-- **Suppress a root with only one surviving child.** Assume the children have disjoint leaf
labels. When all retained labels lie in the first child, the restricted family of the fork is
that of the first child: neither the root nor the other child contributes a new cluster.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
restriction. The cluster equality is proved here. -/
theorem suppress {A B : FreeMagma (Fin n)} (h : Disjoint (leaves A) (leaves B)) {Y}
    (sub : Y ⊆ leaves A) : trim (family (A * B)) Y = trim (family A) Y := by
  have none := empty_restrict B (h.symm.mono_right sub)
  have all : (leaves A ∪ leaves B) ∩ Y = Y := inter_eq_right.mpr (sub.trans subset_union_left)
  ext K; rw [fork_mem,none,all]; simp only [notMem_empty,or_false]
  constructor
  · rintro (⟨ne,rfl⟩ | m)
    · exact rroot ne sub
    · exact m
  · exact Or.inr

/-- **Swapping the first tree’s children preserves agreement.** Sibling order is not
part of the rooted labeled topology.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3). -/
theorem swap_agree {A B C : FreeMagma (Fin n)} {Y} :
    Agrees (A * B) C Y ↔ Agrees (B * A) C Y := by
  unfold Agrees; rw [swap_family A B]; change (_ ⊆ leaves A ∪ leaves B ∧ _) ↔
    (_ ⊆ leaves B ∪ leaves A ∧ _); rw [union_comm]

/-- **Symmetry of agreement on a label set.** The two restricted families enter equally.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3). -/
theorem Agrees.symm {A B : FreeMagma (Fin n)} {Y} (h : Agrees A B Y) : Agrees B A Y :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

/-- **Lift child agreement through a suppressed root.** If the children have disjoint leaf
labels, agreement with either child gives agreement with the parent. Conversely, an agreement
supported in that child can be read there without changing its selected labels.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
restriction; this is the single-surviving-child case. -/
theorem skip_iff {A B C : FreeMagma (Fin n)} {Y} (h : Disjoint (leaves A) (leaves B)) :
    Agrees A C Y ↔ Agrees (A * B) C Y ∧ Y ⊆ leaves A := by
  constructor
  · intro a; exact ⟨⟨a.1.trans subset_union_left,a.2.1,(suppress h a.1).trans a.2.2⟩,a.1⟩
  · rintro ⟨a,sub⟩; exact ⟨sub,a.2.1,(suppress h sub).symm.trans a.2.2⟩

/-- **Empty and singleton selections always agree when shared.** A common label yields
one singleton cluster on either side; selecting no labels gives the empty family.

Source: Martin and Thatte, [§1.2, p. 3](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
single-leaf restriction. The empty set is allowed here for disjoint subtree pairs. -/
theorem small_agrees {A B : FreeMagma (Fin n)} {Y : Finset (Fin n)} (a : Y ⊆ leaves A)
    (b : Y ⊆ leaves B) (small : Y.card ≤ 1) : Agrees A B Y := by
  refine ⟨a,b,?_⟩
  have desc (T : FreeMagma (Fin n)) (sub : Y ⊆ leaves T) (K) :
      K ∈ trim (family T) Y ↔ K.Nonempty ∧ K = Y := by
    constructor
    · intro m; obtain ⟨ne,C,_,rfl⟩ := member.mp m
      exact ⟨ne,eq_of_subset_of_card_le inter_subset_right (small.trans (card_pos.mpr ne))⟩
    · rintro ⟨ne,rfl⟩; exact rroot ne sub
  ext K; rw [desc A a,desc B b]

/-- **Join disjoint matched children.** Assume the two children of each parent have disjoint
leaf labels. If one selection agrees on one pair of children and the other selection agrees
on the other pair, their union agrees on the parents. Either selection may be empty.

Source: Martin and Thatte, [§1.2, Proposition 2, p. 4](https://arxiv.org/pdf/1201.5168v5#page=4),
for joining agreement subtrees. This version also covers a suppressed root. -/
theorem join {A B C D : FreeMagma (Fin n)} {X Z} (ab : Disjoint (leaves A) (leaves B))
    (cd : Disjoint (leaves C) (leaves D)) (a : Agrees A C X) (b : Agrees B D Z) :
    Agrees (A * B) (C * D) (X ∪ Z) := by
  have same {P Q : FreeMagma (Fin n)} {S T : Finset (Fin n)}
      (dis : Disjoint (leaves P) (leaves Q)) (sub : T ⊆ leaves Q) :
      trim (family P) (S ∪ T) = trim (family P) S := by
    apply restrict_dep; intro v m; simp [show v ∉ T from fun t => disjoint_left.mp dis m (sub t)]
  have left := union_subset_union a.1 b.1; have right := union_subset_union a.2.1 b.2.1
  refine ⟨left,right,?_⟩; ext K; rw [fork_mem,fork_mem,inter_eq_right.mpr left,
    inter_eq_right.mpr right,same ab b.1,same cd b.2.1,a.2.2]
  rw [union_comm X Z,same ab.symm a.1,same cd.symm a.2.1,b.2.2]

/-- **Possible root splits of any agreement.** If no root can be skipped, the selected
labels split across both child pairs, either straight across or with siblings interchanged.
The two sets in a paired alternative are disjoint because the first tree's children are.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
agreement and joining. Exhaustiveness for restricted cluster families is proved here. -/
theorem alternatives {A B C D : FreeMagma (Fin n)} {Y} (ab : Disjoint (leaves A) (leaves B))
    (cd : Disjoint (leaves C) (leaves D)) (h : Agrees (A * B) (C * D) Y) :
    Agrees A (C * D) Y ∨ Agrees B (C * D) Y ∨ Agrees (A * B) C Y ∨ Agrees (A * B) D Y ∨
    (∃ X Z, Y = X ∪ Z ∧ Agrees A C X ∧ Agrees B D Z) ∨
    (∃ X Z, Y = X ∪ Z ∧ Agrees A D X ∧ Agrees B C Z) := by
  by_cases a : Y ⊆ leaves A
  · exact .inl ((skip_iff ab).mpr ⟨h,a⟩)
  right; by_cases b : Y ⊆ leaves B
  · exact .inl ((skip_iff ab.symm).mpr ⟨swap_agree.mp h,b⟩)
  right; by_cases c : Y ⊆ leaves C
  · exact .inl (Agrees.symm ((skip_iff cd).mpr ⟨Agrees.symm h,c⟩))
  right; by_cases d : Y ⊆ leaves D
  · exact .inl (Agrees.symm ((skip_iff cd.symm).mpr ⟨swap_agree.mp (Agrees.symm h),d⟩))
  right
  let X := leaves A ∩ Y; let Z := leaves B ∩ Y
  have cover : Y = X ∪ Z := by
    ext v; constructor
    · intro m; rcases mem_union.mp (h.1 m) with l | r
      · exact mem_union_left _ (mem_inter.mpr ⟨l,m⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨r,m⟩)
    · intro m
      exact (mem_union.mp m).elim (fun z => (mem_inter.mp z).2) (fun z => (mem_inter.mp z).2)
  have which {U V : FreeMagma (Fin n)} (sub : Y ⊆ leaves U ∪ leaves V)
      (notU : ¬Y ⊆ leaves U) (notV : ¬Y ⊆ leaves V)
      (part : ∀ K ∈ family U, K ∈ family (A * B)) :
      leaves U ∩ Y ⊆ leaves C ∨ leaves U ∩ Y ⊆ leaves D := by
    have ne : (leaves U ∩ Y).Nonempty := by
      by_contra none; apply notV; intro v m; rcases mem_union.mp (sub m) with l | r
      · exact (none ⟨v,mem_inter.mpr ⟨l,m⟩⟩).elim
      · exact r
    have ma : leaves U ∩ Y ∈ trim (family (A * B)) Y :=
      member.mpr ⟨ne,leaves U,part _ (root_mem _),rfl⟩
    rw [h.2.2] at ma; rcases (fork_mem C D Y).mp ma with top | l | r
    · rw [inter_eq_right.mpr (show Y ⊆ leaves C ∪ leaves D from h.2.1)] at top
      exact (notU (top.2 ▸ inter_subset_left)).elim
    · obtain ⟨_,K,mK,eq⟩ := member.mp l; exact .inl (eq ▸ inter_subset_left.trans (bounded C mK))
    · obtain ⟨_,K,mK,eq⟩ := member.mp r; exact .inr (eq ▸ inter_subset_left.trans (bounded D mK))
  have lx : X ⊆ leaves C ∨ X ⊆ leaves D :=
    which h.1 a b (fun _ m => mem_insert_of_mem (mem_union_left _ m))
  have rz : Z ⊆ leaves C ∨ Z ⊆ leaves D := which (union_comm (leaves A) (leaves B) ▸ h.1) b a
    (fun _ m => mem_insert_of_mem (mem_union_right _ m))
  have hx := (skip_iff ab).mpr ⟨h.mono inter_subset_right,inter_subset_left (s₂ := Y)⟩
  have hz := (skip_iff ab.symm).mpr
    ⟨swap_agree.mp (h.mono inter_subset_right),inter_subset_left (s₂ := Y)⟩
  rcases lx with ac | ad <;> rcases rz with bc | bd
  · exact (c (cover ▸ union_subset ac bc)).elim
  · exact .inl ⟨X,Z,cover,Agrees.symm ((skip_iff cd).mpr ⟨Agrees.symm hx,ac⟩),
      Agrees.symm ((skip_iff cd.symm).mpr ⟨swap_agree.mp (Agrees.symm hz),bd⟩)⟩
  · exact .inr ⟨X,Z,cover,Agrees.symm ((skip_iff cd.symm).mpr ⟨swap_agree.mp (Agrees.symm hx),ad⟩),
      Agrees.symm ((skip_iff cd).mpr ⟨Agrees.symm hz,bc⟩)⟩
  · exact (d (cover ▸ union_subset ad bd)).elim

end Cslib.Algorithms.Lean.BinaryAgreementSubtree
