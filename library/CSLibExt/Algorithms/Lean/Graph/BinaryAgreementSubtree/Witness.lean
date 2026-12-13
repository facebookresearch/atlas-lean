/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree
import Mathlib.Data.Finset.Sort

/-!
# A concrete pruned tree and the restricted-cluster decision threshold

Delete unselected leaves, collapse a fork with only one surviving child, and treat a tree
with no remaining leaves as absent. The resulting descendant clusters are exactly the
nonempty intersections in the existing maximum-agreement-subtree decision model.
-/

public section

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree

open Finset
open MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

variable {n : ℕ}
private abbrev Tree (n : ℕ) := FreeMagma (Fin n)
local notation "trim" =>
  MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees.restrict

private def graft : Option (Tree n) → Option (Tree n) → Option (Tree n)
  | none,R => R
  | L,none => L
  | some A,some B => some (A * B)

/-- **Prune a rooted binary tree to a set of original labels.** Delete missing leaves
and suppress the root of any fork retaining just one child. Return no tree if no leaf
survives. Left-right order in this representative is inherited from the input.

Source: Martin and Thatte, [§1.2, p. 3](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
restriction; unary suppression and the empty convention are made explicit here. -/
def prune (Y : Finset (Fin n)) : FreeMagma (Fin n) → Option (FreeMagma (Fin n))
  | .of i => if i ∈ Y then some (.of i) else none
  | .mul A B => graft (prune Y A) (prune Y B)

private def tips (t : Option (Tree n)) := (t.map leaves).getD ∅
private def clades (t : Option (Tree n)) := (t.map family).getD ∅
private def rooted (S : Finset (Fin n)) (H : Finset (Finset (Fin n))) :=
  if S = ∅ then H else insert S H
private lemma rootProp (A : Tree n) : (leaves A).Nonempty ∧ leaves A ∈ family A := by
  cases A with
  | of i => simp [leaves,family]
  | mul L R =>
    have existsLeaf (t : Tree n) : (leaves t).Nonempty := by
      induction t using FreeMagma.rec with
      | of i => simp [leaves]
      | mul l r ih _ => exact ih.mono subset_union_left
    exact ⟨existsLeaf _,mem_insert_self ..⟩

private lemma graft_spec (a b : Option (Tree n)) :
    tips (graft a b) = tips a ∪ tips b ∧
    clades (graft a b) = rooted (tips a ∪ tips b) (clades a ∪ clades b) := by
  cases a with
  | none =>
    cases b with
    | none => simp [tips,clades,graft,rooted]
    | some y => simp [tips,clades,graft,rooted,(rootProp y).1.ne_empty,(rootProp y).2]
  | some x =>
    cases b with
    | none => simp [tips,clades,graft,rooted,(rootProp x).1.ne_empty,(rootProp x).2]
    | some y =>
      have non := ((rootProp x).1.mono (subset_union_left (s₂ := leaves y))).ne_empty
      change leaves x ∪ leaves y = _ ∧ insert (leaves x ∪ leaves y) (family x ∪ family y) = _
      simp [tips,clades,rooted,non]

/-- **Pruning realizes restricted clusters exactly.** The surviving labels are precisely
the intersection with the selected set, and the surviving cluster family equals the
existing restriction operator. Repeated clusters from suppressed unary ancestors appear
only once. The absent tree has empty support and cluster family.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
restriction. Its equivalence with the cluster encoding is proved here. -/
theorem prune_spec (Y : Finset (Fin n)) (A : FreeMagma (Fin n)) :
    ((prune Y A).map leaves).getD ∅ = leaves A ∩ Y ∧
    ((prune Y A).map family).getD ∅ = trim (family A) Y := by
  change tips (prune Y A) = _ ∧ clades (prune Y A) = _
  induction A using FreeMagma.rec with
  | of i =>
    constructor
    · by_cases h : i ∈ Y <;> simp [tips,prune,h,leaves]
    · ext K; by_cases h : i ∈ Y <;> by_cases eq : K = {i} <;> by_cases e : K = ∅ <;>
        simp [prune,clades,family,h,eq,e,
          MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees.restrict]
  | mul A B ih jh =>
    obtain ⟨a,b⟩ := graft_spec (prune Y A) (prune Y B)
    rw [ih.1,jh.1,← union_inter_distrib_right] at a b; rw [ih.2,jh.2] at b
    refine ⟨a,b.trans ?_⟩
    ext K; apply Iff.trans _ (fork_mem A B Y).symm; unfold rooted; split
    next empty =>
      simp only [empty,mem_union,iff_or_self,and_imp]; exact fun h eq => (h.ne_empty eq).elim
    next non => simp [Finset.nonempty_iff_ne_empty]; grind

/-- **Recover a maximum agreement subtree itself.** For inputs with no repeated leaf label
in either tree, prune the first input to the maximizing labels. The second input pruned to
those labels has the same clusters, possibly in a different child order. Empty agreement
is returned as none.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
maximum agreement. The representative is built here from the table witness. -/
@[expose] def witness (A B : FreeMagma (Fin n)) := prune (solve A B) A

/-- **The reconstructed subtree is labeled by the optimal selection.** When each label occurs
at most once in each input, both restrictions have the same descendant clusters. The first
has exactly the leaf set whose cardinality is certified by the optimizer.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3); the link from
the computed witness to the restricted cluster families is proved here. -/
theorem witness_spec {A B : FreeMagma (Fin n)} (a : Unique A) (b : Unique B) :
    ((witness A B).map leaves).getD ∅ = solve A B ∧
    ((witness A B).map family).getD ∅ = ((prune (solve A B) B).map family).getD ∅ := by
  let Y := solve A B; have h := (solve_spec a b).1
  exact ⟨(prune_spec Y A).1.trans (inter_eq_right.mpr h.1),
    (prune_spec Y A).2.trans (h.2.2.trans (prune_spec Y B).2.symm)⟩

/-- **Unique-label binary trees give valid hierarchies.** Their node clusters contain
the full label set and all singletons and are pairwise nested or disjoint. Thus the
cluster restriction is applied to actual rooted-tree hierarchies.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
leaf-labeled trees; validity in the existing hierarchy model is proved here. -/
theorem hierarchy {A : FreeMagma (Fin n)} (ok : Unique A) : IsHierarchy (leaves A) (family A) := by
  induction A using FreeMagma.rec with
  | of x =>
    refine ⟨rootProp _ |>.2,?_,?_,?_⟩
    · intro C m; obtain rfl := mem_singleton.mp m; simp [leaves]
    · intro i m; obtain rfl := mem_singleton.mp m; exact mem_singleton_self _
    · intro C m D k; obtain rfl := mem_singleton.mp m; obtain rfl := mem_singleton.mp k
      exact .inl Subset.rfl
  | mul L R ih jh =>
    obtain ⟨dis,hL,hR⟩ := ok; have l := ih hL; have r := jh hR
    have bound {C} (m : C ∈ family (L * R)) : C.Nonempty ∧ C ⊆ leaves L ∪ leaves R := by
      rcases mem_insert.mp m with rfl | m
      · exact ⟨(rootProp (L * R)).1,Subset.rfl⟩
      · rcases mem_union.mp m with ml | mr
        · exact ⟨(l.2.1 C ml).1,(l.2.1 C ml).2.trans subset_union_left⟩
        · exact ⟨(r.2.1 C mr).1,(r.2.1 C mr).2.trans subset_union_right⟩
    refine ⟨rootProp _ |>.2,fun _ m => bound m,?_,?_⟩
    · intro x m; apply mem_insert_of_mem; rcases mem_union.mp m with a | b
      · exact mem_union_left _ (l.2.2.1 _ a)
      · exact mem_union_right _ (r.2.2.1 _ b)
    · intro C mc D md; have bc := (bound mc).2; have bd := (bound md).2
      rcases mem_insert.mp mc with rfl | c
      · exact .inr (.inl bd)
      rcases mem_insert.mp md with rfl | d
      · exact .inl bc
      rcases mem_union.mp c with a | b <;> rcases mem_union.mp d with e | f
      · exact l.2.2.2 _ a _ e
      · exact .inr (.inr (dis.mono (l.2.1 _ a).2 (r.2.1 _ f).2))
      · exact .inr (.inr (dis.symm.mono (r.2.1 _ b).2 (l.2.1 _ e).2))
      · exact r.2.2.2 _ b _ f

private def nodeSets : Tree n → List (Finset (Fin n))
  | .of i => [{i}]
  | .mul A B => (leaves A ∪ leaves B) :: (nodeSets A ++ nodeSets B)
private lemma mem_nodeSets_iff (A : Tree n) (K) : K ∈ nodeSets A ↔ K ∈ family A := by
  induction A using FreeMagma.rec with
  | of i => simp [nodeSets,family]
  | mul A B ih jh => simp [nodeSets,family,ih,jh]
private def encode (A : Tree n) : List (List ℕ) :=
  (nodeSets A).map fun K => (K.sort (· ≤ ·)).map Fin.val
private theorem read_encode (A : Tree n) : clusters n (encode A) = family A := by
  have back (K : Finset (Fin n)) :
      (univ.filter fun i : Fin n => i.val ∈ (K.sort (· ≤ ·)).map Fin.val) = K := by
    ext i; simp [Fin.val_inj]
  ext K; constructor
  · intro h; obtain ⟨l,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨C,mc,rfl⟩ := List.mem_map.mp m; rw [back]; exact (mem_nodeSets_iff A C).mp mc
  · intro h; exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨K,(mem_nodeSets_iff A K).mpr h,rfl⟩,back K⟩)

/-- **Encode the two-tree problem by repeating the second tree.** Serialize the two
cluster families in the existing three-tree decision format, with a duplicate of the
second family and the requested lower bound. This is a binary special case only.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for the
two-tree objective. The repeated-tree encoding is given here. -/
def decisionInstance (A B : FreeMagma (Fin n)) (k : ℕ) :
    MaximumAgreementSubtreeThreeTreesInstance :=
  (n,encode A,encode B,encode B,k)

/-- **Sharp decision threshold in the cluster representation.** For uniquely labeled
trees covering the specified common alphabet, the repeated-tree instance is well formed
and is feasible exactly when the computed maximum meets its requested lower bound.
This makes no claim about arbitrary third trees or multifurcations.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for the rooted
two-tree optimum; the equivalence with the existing decision predicate is proved here. -/
theorem decision_iff {A B : FreeMagma (Fin n)} (a : Unique A) (b : Unique B)
    (allA : leaves A = univ) (allB : leaves B = univ) (k : ℕ) :
    WellFormed (decisionInstance A B k) ∧
      (MaximumAgreementSubtreeThreeTreesFeasible (decisionInstance A B k) ↔
        k ≤ (solve A B).card) := by
  have bounds (T : Tree n) {l} (m : l ∈ encode T) {i} (h : i ∈ l) : i < n := by
    obtain ⟨C,_,rfl⟩ := List.mem_map.mp m; obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact j.isLt
  constructor
  · simp only [WellFormed,decisionInstance,read_encode]; refine ⟨?_,allA ▸ hierarchy a,
      allB ▸ hierarchy b,allB ▸ hierarchy b⟩
    intro T m l ml i mi; simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl <;> exact bounds _ ml mi
  · simp only [MaximumAgreementSubtreeThreeTreesFeasible,decisionInstance,read_encode,
      eq_self,and_true]
    obtain ⟨h,maximum⟩ := solve_spec a b; constructor
    · rintro ⟨Y,le,eq⟩; apply le.trans; apply maximum.2
      exact ⟨Y,⟨allA ▸ subset_univ _,allB ▸ subset_univ _,eq⟩,rfl⟩
    · intro le; exact ⟨_,le,h.2.2⟩

private def checkUnique : (A : Tree n) → Decidable (Unique A)
  | .of _ => isTrue trivial
  | .mul A B =>
    let _ := checkUnique A; let _ := checkUnique B
    inferInstanceAs (Decidable (Disjoint (leaves A) (leaves B) ∧ Unique A ∧ Unique B))

/-- **Checked maximum agreement witness.** Reject repeated leaf labels in either input.
Otherwise return a maximum set of original labels and its pruned first-tree representative.
Disjoint valid inputs succeed with an empty set and no representative; this differs from
rejecting a malformed input.

Source: Martin and Thatte, [§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), for rooted
agreement of labeled trees. Validation and the disjoint-input convention are given here. -/
def checked (A B : FreeMagma (Fin n)) : Option (Finset (Fin n) × Option (FreeMagma (Fin n))) :=
  let _ := checkUnique A; let _ := checkUnique B
  if Unique A ∧ Unique B then let Y := solve A B; some (Y,prune Y A) else none

/-- **Checked input and output certificate.** A failure means a label is repeated in
at least one tree. On success the selected original leaves achieve a global maximum, the
representative has precisely those leaves, and its clusters also represent the restriction
of the second tree to the same selection.

Source: the maximum agreement objective of Martin and Thatte,
[§1.2](https://arxiv.org/pdf/1201.5168v5#page=3), certified here for the returned data. -/
theorem checked_spec (A B : FreeMagma (Fin n)) : match checked A B with
    | none => ¬ (Unique A ∧ Unique B)
    | some (Y,R) => Unique A ∧ Unique B ∧ Agrees A B Y ∧
        IsGreatest {k | ∃ Z, Agrees A B Z ∧ Z.card = k} Y.card ∧
        (R.map leaves).getD ∅ = Y ∧ (R.map family).getD ∅ = trim (family B) Y := by
  by_cases ok : Unique A ∧ Unique B
  · simp only [checked,ite_eq_left ok]
    obtain ⟨a,b⟩ := ok; obtain ⟨valid,opt⟩ := solve_spec a b
    have cert := witness_spec a b
    exact ⟨a,b,valid,opt,cert.1,(prune_spec _ A).2.trans valid.2.2⟩
  · simpa only [checked,ite_eq_right ok] using ok

/-- **Pruning never duplicates a label.** Any nonempty restriction of a uniquely labeled
tree is again uniquely labeled after deleting branches and contracting unary nodes.

Source: the restriction operation of Martin and Thatte,
[§1.2](https://arxiv.org/pdf/1201.5168v5#page=3). -/
theorem prune_unique (Y : Finset (Fin n)) {A : FreeMagma (Fin n)} (a : Unique A) {R}
    (eq : prune Y A = some R) : Unique R := by
  induction A using FreeMagma.rec generalizing R with
  | of i =>
    rw [prune] at eq; split at eq
    next => obtain rfl := Option.some.inj eq; trivial
    next => contradiction
  | mul A B ih jh =>
    rw [prune] at eq; cases l : prune Y A with
    | none =>
      cases r : prune Y B with
      | none => simp [l,r,graft] at eq
      | some v => have e : some v = some R := by simpa [l,r,graft] using eq
                  obtain rfl := Option.some.inj e; exact jh a.2.2 r
    | some u =>
      cases r : prune Y B with
      | none => have e : some u = some R := by simpa [l,r,graft] using eq
                obtain rfl := Option.some.inj e; exact ih a.2.1 l
      | some v =>
        have e : some (u * v) = some R := by simpa [l,r,graft] using eq
        obtain rfl := Option.some.inj e
        have m := (prune_spec Y A).1; have k := (prune_spec Y B).1
        simp only [l,Option.map_some,Option.getD_some] at m
        simp only [r,Option.map_some,Option.getD_some] at k
        refine ⟨a.1.mono (m ▸ inter_subset_left) (k ▸ inter_subset_left),ih a.2.1 l,jh a.2.2 r⟩


end Cslib.Algorithms.Lean.BinaryAgreementSubtree
