/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PathRuns
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Universal terminal menus from single packets of bounded size
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem partition_packets {E : Type*} [DecidableEq E] (q : ℕ) (hq : 0 < q) (L : Finset E)
    (div : q ∣ L.card) : ∃ P ⊆ L.powersetCard q, (↑P : Set (Finset E)).PairwiseDisjoint id ∧
      P.biUnion id = L := by
  classical
  by_cases no : L = ∅
  · subst L; exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩
  have size := Nat.le_of_dvd (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr no)) div
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq size
  have proper := Finset.sdiff_ssubset sub (Finset.card_pos.mp (eq.symm ▸ hq))
  obtain ⟨P,pk,sep,all⟩ := partition_packets q hq (L \ S) (by
    rw [Finset.card_sdiff_of_subset sub,eq]; exact Nat.dvd_sub div dvd_rfl)
  have embed {s} (h : s ∈ P) := (Finset.mem_powersetCard.mp (pk h)).1
  have dis {s} (h : s ∈ P) : Disjoint S s :=
    (Finset.sdiff_disjoint (s := S) (t := L)).symm.mono_right (embed h)
  refine ⟨insert S P,Finset.insert_subset (Finset.mem_powersetCard.mpr ⟨sub,eq⟩) (fun s hs ↦
    Finset.mem_powersetCard.mpr ⟨(embed hs).trans Finset.sdiff_subset,(Finset.mem_powersetCard.mp
      (pk hs)).2⟩),?_,?_⟩
  · intro i hi j hj ij; by_cases a : i = S
    · subst i; exact dis ((Finset.mem_insert.mp hj).resolve_left ij.symm)
    · have ip := (Finset.mem_insert.mp hi).resolve_left a
      by_cases b : j = S
      · subst j; exact (dis ip).symm
      · exact sep ip ((Finset.mem_insert.mp hj).resolve_left b) ij
  · rw [Finset.biUnion_insert,all]; exact (Finset.union_sdiff_of_subset sub)
termination_by L.card
decreasing_by exact Finset.card_lt_card proper

/-- **Combining all bounded packets into a universal terminal menu.** Let $K$ be
any finite family of allowed terminal edges and $q>0$. For each $q$-edge packet $Z$ in
$K$, set aside a private family $A_Z$ disjoint from $K$ and from every other private
family. If both $A_Z$ and $A_Z\cup Z$ partition into $q$-edge paths of rank $r$, their
union absorbs every $q$-divisible subfamily of $K$. No individual absorber needs to
be rooted at more than $q$ edges, whatever the size of $K$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: terminal absorbers; uniform packet construction)][glockKuhnLoOsthus2023]. -/
public theorem combine_packet_menus {V : Type*} [DecidableEq V] (r q : ℕ) (hq : 0 < q)
    (K : Finset (Finset V)) (A : Finset (Finset V) → Finset (Finset V)) :
    let J := K.powersetCard q
    (↑J : Set (Finset (Finset V))).PairwiseDisjoint A →
    (∀ z ∈ J, Disjoint (A z) K ∧ HasPathPartition r q (A z) ∧ HasPathPartition r q (A z ∪ z)) →
    ∀ L ⊆ K, q ∣ L.card → HasPathPartition r q (J.biUnion A ∪ L) := by
  classical
  intro J apart legal L sub div
  obtain ⟨P,pp,sep,cover⟩ := partition_packets q hq L div
  have inJ : P ⊆ J := fun z hz ↦ Finset.mem_powersetCard.mpr
    ⟨(Finset.mem_powersetCard.mp (pp hz)).1.trans sub,(Finset.mem_powersetCard.mp (pp hz)).2⟩
  let extra (z : Finset (Finset V)) := if z ∈ P then z else ∅
  have sup (z) (hz : z ∈ J) : extra z ⊆ K := by
    dsimp only [extra]; split_ifs; · exact (Finset.mem_powersetCard.mp hz).1
    · exact Finset.empty_subset _
  have bound : (↑J : Set (Finset (Finset V))).PairwiseDisjoint extra := by
    intro i _ j _ ne; change Disjoint (extra i) (extra j)
    dsimp only [extra]; split_ifs with hi hj hj
    · exact sep hi hj ne
    all_goals simp
  have eq : J.biUnion (fun z ↦ A z ∪ extra z) = J.biUnion A ∪ L := by
    ext e; constructor
    · intro h; obtain ⟨z,hz,hit⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_union.mp hit with left | right
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,hz,left⟩)
      · by_cases hp : z ∈ P
        · have ez : e ∈ z := by simpa only [extra,ite_eq_left hp] using right
          exact Finset.mem_union_right _ (cover ▸ Finset.mem_biUnion.mpr ⟨z,hp,ez⟩)
        · simp [extra,hp] at right
    · intro h; rcases Finset.mem_union.mp h with old | new
      · obtain ⟨z,hz,hit⟩ := Finset.mem_biUnion.mp old
        exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_left _ hit⟩
      · obtain ⟨z,hz,hit⟩ := Finset.mem_biUnion.mp (cover.symm ▸ new)
        exact Finset.mem_biUnion.mpr ⟨z,inJ hz,Finset.mem_union_right _ (by
          simpa only [extra,ite_eq_left hz,id_eq] using hit)⟩
  rw [← eq]; apply path_partition_union
  · intro i hi j hj ne; exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨apart hi hj ne,(legal i hi).1.mono_right (sup j hj)⟩, Finset.disjoint_union_right.mpr
        ⟨((legal j hj).1.mono_right (sup i hi)).symm,bound hi hj ne⟩⟩
  · intro z hz; by_cases used : z ∈ P
    · simpa only [extra,ite_eq_left used] using (legal z hz).2.2
    · simpa only [extra,ite_eq_right used, Finset.union_empty] using (legal z hz).2.1

/-- **Choosing disjoint bounded packet supports.** For a finite packet list $J$, assume
that each packet can choose an acceptable support in $Y$ of size at most $s$ after any
forbidden subset of $Y$ of size at most $s|J|$ is excluded. All the choices can be
made with pairwise disjoint supports. The total number of letters used is at most
$s|J|$; no disjointness of the old roots of the packets is required.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: absorber placement; auxiliary support allocation)][glockKuhnLoOsthus2023]. -/
public theorem disjoint_packet_supports {V Z : Type*} [DecidableEq V] (J : Finset Z) (Y : Finset V)
    (s : ℕ) (Good : Z → Finset V → Prop) (build : ∀ z ∈ J, ∀ F ⊆ Y, F.card ≤ J.card * s →
      ∃ T ⊆ Y \ F, T.card ≤ s ∧ Good z T) :
    ∃ T : Z → Finset V, (∀ z ∈ J, T z ⊆ Y ∧ (T z).card ≤ s ∧ Good z (T z)) ∧
      (↑J : Set Z).PairwiseDisjoint T ∧ (J.biUnion T).card ≤ J.card * s := by
  classical
  have go (L : Finset Z) (sub : L ⊆ J) : ∃ T : Z → Finset V,
      (∀ z ∈ L, T z ⊆ Y ∧ (T z).card ≤ s ∧ Good z (T z)) ∧ (↑L : Set Z).PairwiseDisjoint T := by
    induction L using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ ∅,by simp,by simp⟩
    | insert z L fresh ih =>
      have lj := (Finset.subset_insert z L).trans sub
      obtain ⟨T,old,sep⟩ := ih lj
      let F := L.biUnion T
      have cap : F.card ≤ L.card * s := Finset.card_biUnion_le.trans (by
        simpa using Finset.sum_le_sum (s := L) (fun i hi ↦ (old i hi).2.1))
      obtain ⟨U,uf,uc,ok⟩ := build z (sub (Finset.mem_insert_self ..)) F
        (fun v hv ↦ by obtain ⟨i,hi,vi⟩ := Finset.mem_biUnion.mp hv; exact (old i hi).1 vi)
        (cap.trans (Nat.mul_le_mul_right _ (Finset.card_le_card lj)))
      let R := Function.update T z U
      have me : R z = U := Function.update_self ..
      have keep (i) (hi : i ∈ L) : R i = T i := Function.update_of_ne
        (fun eq : i = z ↦ fresh (eq ▸ hi)) ..
      have cross (i) (hi : i ∈ L) : Disjoint U (T i) := Finset.disjoint_left.mpr fun v vu vi ↦
        (Finset.mem_sdiff.mp (uf vu)).2 (Finset.mem_biUnion.mpr ⟨i,hi,vi⟩)
      refine ⟨R,fun i hi ↦ ?_,?_⟩
      · rcases Finset.mem_insert.mp hi with eq | h
        · subst i; rw [me]; exact ⟨uf.trans Finset.sdiff_subset,uc,ok⟩
        · rw [keep i h]; exact old i h
      · intro i hi j hj ne; change Disjoint (R i) (R j)
        by_cases hit : i = z
        · subst i; have h := (Finset.mem_insert.mp hj).resolve_left ne.symm
          rw [me,keep j h]; exact cross _ h
        · have h := (Finset.mem_insert.mp hi).resolve_left hit
          by_cases tag : j = z
          · subst j; rw [me,keep i h]; exact (cross i h).symm
          · have h' := (Finset.mem_insert.mp hj).resolve_left tag
            rw [keep i h,keep j h']; exact sep h h' ne
  obtain ⟨T,ok,sep⟩ := go J Finset.Subset.rfl
  exact ⟨T,ok,sep,Finset.card_biUnion_le.trans (by
    simpa using Finset.sum_le_sum (s := J) (fun i hi ↦ (ok i hi).2.1))⟩

end MathlibExt.Combinatorics.UniversalCycles
