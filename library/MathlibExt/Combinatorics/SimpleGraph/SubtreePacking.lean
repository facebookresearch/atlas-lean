/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Bounds.Basic

/-!
# Subtree packing and vertex piercing

Process the top vertices of a family of subtrees deepest first. Keep a subtree when
no previously chosen vertex hits it, and add its top to the piercing set. In a tree,
any preceding intersecting subtree would have hit this one. Thus the chosen subtrees
are disjoint. The scan returns their indices; their respective tops are the dual
certificate. Repeated indices and ties in depth do not affect the optimality proof.
-/

@[expose] public section

namespace SimpleGraph.SubtreePacking

open Finset

variable {V I : Type*} {T : SimpleGraph V}

/-- **Top of a rooted subtree.** A top is a member at smallest graph distance from the
root. This definition does not require computing distances to unreachable vertices: it
is used with connected sets in a tree.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the subtree
family. The rooted greedy certificate is developed here. -/
def IsTop (T : SimpleGraph V) (r : V) (S : Set V) (x : V) : Prop :=
  x ∈ S ∧ ∀ v ∈ S, T.dist r x ≤ T.dist r v

/-- **Vertex piercing of a finite indexed family.** The chosen vertices meet every
indexed set. A vertex may meet several subtrees, and need not be a leaf or branch point.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the
definition of a piercing set. -/
def Pierces (A : I → Set V) (F : Finset I) (H : Finset V) : Prop :=
  ∀ i ∈ F, ∃ x ∈ H, x ∈ A i

/-- **Weak duality for packing and piercing.** Any family of pairwise disjoint sets
has at most as many members as a set of vertices meeting all of them. This part needs
no tree or connectivity hypothesis.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the packing
and piercing parameters; the bound follows by assigning distinct representatives. -/
theorem card_le_of_packing_piercing {A : I → Set V} {P F : Finset I} {H : Finset V}
    (sub : P ⊆ F) (disj : (P : Set I).PairwiseDisjoint A) (hit : Pierces A F H) :
    P.card ≤ H.card := by
  classical
  choose f mem belongs using fun i : P => hit i.val (sub i.property)
  let inject (i : P) : H := ⟨f i, mem i⟩
  have inj : Function.Injective inject := by
    intro i j eq; by_contra ne
    have neq : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    have e : f i = f j := congrArg Subtype.val eq
    exact (Set.disjoint_left.mp (disj i.property j.property neq)) (belongs i) (e ▸ belongs j)
  simpa using Fintype.card_le_of_injective inject inj

/-- **Greedy scan of an ordered family.** The list is in nondecreasing order of top
depth, so process its tail first. Select the head exactly when the previously selected
tops all miss it. For connected sets in a tree, with nearest-root tops, correct depths and
membership tests, the returned indices give a packing and their tops pierce the input.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for packing
versus piercing. The ordered scan is proved correct here. -/
def scan (top : I → V) (contains : I → V → Bool) : List I → List I
  | [] => []
  | i :: rest =>
    let chosen := scan top contains rest
    if chosen.any (fun j => contains i (top j)) then chosen else i :: chosen

private theorem scan_sub (top : I → V) (contains : I → V → Bool) (l : List I) :
    ∀ j ∈ scan top contains l, j ∈ l := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    intro j hj; simp only [scan] at hj; split at hj
    · exact List.mem_cons_of_mem _ (ih j hj)
    · rcases List.mem_cons.mp hj with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

private theorem scan_proof (hT : T.IsTree) (r : V) (A : I → Set V) (top : I → V)
    (contains : I → V → Bool) (l : List I)
    (correct : ∀ i ∈ l, ∀ x, contains i x = true ↔ x ∈ A i)
    (conn : ∀ i ∈ l, (T.induce (A i)).Connected) (ht : ∀ i ∈ l, IsTop T r (A i) (top i))
    (ord : l.Pairwise fun i j => T.dist r (top i) ≤ T.dist r (top j)) :
    (scan top contains l).Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i ∈ l, ∃ j ∈ scan top contains l, top j ∈ A i := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    have tailMem {j} (hj : j ∈ l) := List.mem_cons_of_mem i hj
    obtain ⟨pw, hit⟩ := ih (fun j h => correct j (tailMem h)) (fun j h => conn j (tailMem h))
      (fun j h => ht j (tailMem h))
      (List.pairwise_cons.mp ord).2
    simp only [scan]; split
    next yes =>
      refine ⟨pw, ?_⟩; intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨j,hj,hx⟩ := List.any_eq_true.mp yes
        exact ⟨j,hj,(correct _ List.mem_cons_self _).mp hx⟩
      · exact hit _ hz
    next no =>
      have miss (j) (hj : j ∈ scan top contains l) : top j ∉ A i := fun hv =>
        no (List.any_eq_true.mpr ⟨j,hj,(correct _ List.mem_cons_self _).mpr hv⟩)
      refine ⟨List.pairwise_cons.mpr ⟨?_,pw⟩, ?_⟩
      · intro j hj; apply Set.disjoint_left.mpr; intro z zi zj
        have mem := scan_sub top contains l j hj
        have hi := ht i List.mem_cons_self
        have hj' := ht j (tailMem mem)
        apply miss j hj
        exact hT.deeper_top_mem_of_inter (conn j (tailMem mem)) (conn i List.mem_cons_self)
          hj'.1 hi.1 hj'.2 hi.2 ⟨z,zj,zi⟩ ((List.pairwise_cons.mp ord).1 _ mem)
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨_,List.mem_cons_self,(ht _ List.mem_cons_self).1⟩
        · obtain ⟨j,hj,hx⟩ := hit _ hz; exact ⟨j,List.mem_cons_of_mem _ hj,hx⟩

/-- **Every deepest-first order gives equal packing and piercing certificates.** For
connected subtrees of a common rooted tree, use exact membership tests and nearest-root
tops. Scanning a nondecreasing-depth list from right to left returns a pairwise disjoint
subfamily whose tops pierce the input. No two selected indices have the same top. Ties need
no special ordering.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the
packing–piercing equality on trees. The tie-independent scan specification is proved here. -/
theorem scan_certificates [DecidableEq I] [DecidableEq V] (hT : T.IsTree) (r : V)
    (A : I → Set V) (top : I → V) (contains : I → V → Bool) (l : List I)
    (correct : ∀ i ∈ l, ∀ x, contains i x = true ↔ x ∈ A i)
    (conn : ∀ i ∈ l, (T.induce (A i)).Connected)
    (ht : ∀ i ∈ l, IsTop T r (A i) (top i))
    (ord : l.Pairwise fun i j => T.dist r (top i) ≤ T.dist r (top j)) :
    let P := (scan top contains l).toFinset
    P ⊆ l.toFinset ∧ (P : Set I).PairwiseDisjoint A ∧ Pierces A l.toFinset (P.image top) ∧
      (P.image top).card = P.card := by
  classical
  let P := (scan top contains l).toFinset
  obtain ⟨pw,hit⟩ := scan_proof hT r A top contains l correct conn ht ord
  have sub : P ⊆ l.toFinset := fun i hi => List.mem_toFinset.mpr
    (scan_sub top contains l i (List.mem_toFinset.mp hi))
  have disj : (P : Set I).PairwiseDisjoint A := by
    intro i hi j hj ne
    let _ : Std.Symm (fun i j : I => Disjoint (A i) (A j)) := ⟨fun _ _ h => h.symm⟩
    exact pw.forall (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) ne
  have pierce : Pierces A l.toFinset (P.image top) := by
    intro i hi; obtain ⟨j,hj,hx⟩ := hit i (List.mem_toFinset.mp hi)
    exact ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hj),hx⟩
  refine ⟨sub,disj,pierce,le_antisymm card_image_le (card_le_of_packing_piercing sub disj pierce)⟩


/-- **Greedy subtree packing with a depth sort.** Given a membership test, a top vertex
and its depth for each index, sort by nondecreasing depth and run the right-to-left
scan. The implementation needs no ordering on vertices or subtree identifiers.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for subtree
packing and piercing. This comparison-sort implementation is verified here. -/
def greedy (top : I → V) (depth : I → ℕ) (contains : I → V → Bool) (input : List I) : List I :=
  scan top contains (input.mergeSort (fun i j => decide (depth i ≤ depth j)))

/-- **Correctness from unsorted input.** If the supplied top vertices, depths and
membership tests describe connected sets in a rooted tree, the selected indices form a
packing, their tops pierce the input, and the two finite sets have equal cardinality.
Duplicate indices are allowed in the input.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the
subtree packing–piercing theorem. Correctness of this implementation is proved here. -/
theorem greedy_certificates [DecidableEq I] [DecidableEq V] (hT : T.IsTree) (r : V)
    (A : I → Set V) (top : I → V) (depth : I → ℕ) (contains : I → V → Bool) (input : List I)
    (correct : ∀ i ∈ input, ∀ x, contains i x = true ↔ x ∈ A i)
    (conn : ∀ i ∈ input, (T.induce (A i)).Connected)
    (ht : ∀ i ∈ input, IsTop T r (A i) (top i)) (hd : ∀ i ∈ input, depth i = T.dist r (top i)) :
    let P := (greedy top depth contains input).toFinset
    P ⊆ input.toFinset ∧ (P : Set I).PairwiseDisjoint A ∧ Pierces A input.toFinset (P.image top) ∧
      (P.image top).card = P.card := by
  let cmp (i j : I) := decide (depth i ≤ depth j)
  let l := input.mergeSort cmp
  have eq (i : I) : i ∈ l ↔ i ∈ input := (List.mergeSort_perm input cmp).mem_iff
  have same : l.toFinset = input.toFinset := by ext i; simpa only [List.mem_toFinset] using eq i
  have sorted : l.Pairwise fun i j => depth i ≤ depth j := by
    have law := List.pairwise_mergeSort (le := cmp)
      (fun i j k h₁ h₂ => by
        simpa [cmp] using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
      (fun i j => by simpa [cmp] using le_total (depth i) (depth j)) input
    simpa [l,cmp] using law
  have cert := scan_certificates hT r A top contains l (fun i hi => correct i ((eq i).mp hi))
    (fun i hi => conn i ((eq i).mp hi)) (fun i hi => ht i ((eq i).mp hi))
    (sorted.imp_of_mem fun {i j} hi hj le => by
      rwa [← hd i ((eq i).mp hi), ← hd j ((eq j).mp hj)])
  dsimp only at cert ⊢; rw [same] at cert; exact cert

/-- **Packing equals piercing for connected vertex sets of a tree.** There is a common
attained value: some pairwise vertex-disjoint subfamily has that many members, and some
vertex set of the same size meets every member. The value bounds all competing packings
from above and all competing finite piercing sets from below. Only the indexing family
must be finite; neither the tree nor the subtrees need have finitely many vertices.

Source: Rao, Eom and Kim, [§1, p. 1](https://arxiv.org/pdf/2610.16703v1#page=1), for the
finite-tree theorem. The same certificate construction applies here to arbitrary trees. -/
theorem packing_piercing (hT : T.IsTree) (A : I → Set V) (F : Finset I)
    (conn : ∀ i ∈ F, (T.induce (A i)).Connected) :
    ∃ k, IsGreatest {n : ℕ | ∃ P ⊆ F, (P : Set I).PairwiseDisjoint A ∧ P.card = n} k ∧
      IsLeast {n : ℕ | ∃ H : Finset V, Pierces A F H ∧ H.card = n} k := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have topExists (i : I) : ∃ x, i ∈ F → IsTop T r (A i) x := by
    by_cases h : i ∈ F
    · obtain ⟨⟨v,hv⟩⟩ := (conn i h).nonempty
      have ex : ∃ d, ∃ y ∈ A i, T.dist r y = d := ⟨_,v,hv,rfl⟩
      obtain ⟨y,hy,eq⟩ := Nat.find_spec ex
      exact ⟨y,fun _ => ⟨hy,fun z hz => eq.trans_le (Nat.find_min' ex ⟨z,hz,rfl⟩)⟩⟩
    · exact ⟨r,fun hi => (h hi).elim⟩
  choose top ht using topExists
  let contains (i : I) (x : V) := decide (x ∈ A i)
  obtain ⟨sub,disj,pierce,equal⟩ := greedy_certificates hT r A top (fun i => T.dist r (top i))
    contains F.toList (by simp [contains]) (fun i hi => conn i (mem_toList.mp hi))
    (fun i hi => ht i (mem_toList.mp hi)) (fun _ _ => rfl)
  have same : F.toList.toFinset = F := by ext; simp
  rw [same] at sub pierce
  refine ⟨_, ⟨⟨_,sub,disj,rfl⟩, ?_⟩, ⟨⟨_,pierce,equal⟩, ?_⟩⟩
  · rintro _ ⟨Q,s,d,rfl⟩; exact (card_le_of_packing_piercing s d pierce).trans_eq equal
  · rintro _ ⟨H,h,rfl⟩; exact card_le_of_packing_piercing sub disj h

end SimpleGraph.SubtreePacking
