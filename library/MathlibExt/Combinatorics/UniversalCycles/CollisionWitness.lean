/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleRound
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Disjoint proposal-index witnesses for wasted test edges
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Colliding proposal pairs relevant to a test.** A directed pair of distinct indices
is relevant if its first tile hits the test $T$ and the two physical tiles intersect.
Indices, not physical tiles, must be distinct. Neither mark is imposed in this definition.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; collision witnesses)][glockKuhnLoOsthus2023]. -/
@[expose] public def conflictPairs {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (T : Finset E) : Finset (I × I) := Finset.univ.filter fun z ↦
      z.1 ≠ z.2 ∧ ¬Disjoint (P z.1) T ∧ ¬Disjoint (P z.1) (P z.2)

/-- **Actual collision waste on a test.** Count only edges of the test $T$ hit by a marked proposal
but not covered by any isolated mark. Edges untouched by all proposals are not waste.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble)][glockKuhnLoOsthus2023]. -/
@[expose] public def collisionWaste {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (T : Finset E) (b : I → Bool) :=
  T ∩ ((Finset.univ.filter fun i ↦ b i = true).biUnion P \ (isolatedTiles P b).biUnion P)

private theorem maximal_hits {X Y : Type*} [DecidableEq Y]
    (A : Finset X) (F : X → Finset Y) (ne : ∀ z ∈ A, (F z).Nonempty) :
    ∃ B ⊆ A, (↑B : Set X).PairwiseDisjoint F ∧ ∀ z ∈ A, ¬Disjoint (F z) (B.biUnion F) := by
  classical
  let G := A.powerset.filter fun B : Finset X ↦ (↑B : Set X).PairwiseDisjoint F
  obtain ⟨B,hB,best⟩ := G.exists_max_image Finset.card ⟨∅,by simp [G]⟩
  obtain ⟨inside,sep⟩ := Finset.mem_filter.mp hB
  refine ⟨B,Finset.mem_powerset.mp inside,sep,fun z hz dis ↦ ?_⟩
  have out : z ∉ B := fun h ↦ by
    obtain ⟨v,hv⟩ := ne z hz
    exact Finset.disjoint_left.mp dis hv (Finset.mem_biUnion.mpr ⟨z,h,hv⟩)
  have legal : insert z B ∈ G := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hz
      (Finset.mem_powerset.mp inside)),?_⟩
    have cross (u) (hu : u ∈ B) : Disjoint (F z) (F u) := dis.mono_right
      (fun _ hv ↦ Finset.mem_biUnion.mpr ⟨u,hu,hv⟩)
    intro i hi j hj ij
    by_cases a : i = z
    · subst i; exact cross j ((Finset.mem_insert.mp hj).resolve_left ij.symm)
    · have ib := (Finset.mem_insert.mp hi).resolve_left a
      by_cases b : j = z
      · subst j; exact (cross i ib).symm
      · exact sep ib ((Finset.mem_insert.mp hj).resolve_left b) ij
  have cap := best _ legal; rw [Finset.card_insert_of_notMem out] at cap; omega

private theorem count_union {X Y : Type*} [DecidableEq Y] (S : Finset X) (P : X → Finset Y)
    (k : ℕ) (bound : ∀ i ∈ S, (P i).card ≤ k) : (S.biUnion P).card ≤ S.card * k :=
  Finset.card_biUnion_le.trans (by simpa using Finset.sum_le_sum bound)

/-- **Disjoint witnesses for collision waste.** For a test $T$ and any marked proposals
of size at most $k$, there is a matching of marked conflict pairs, disjoint in proposal
indices, of size $s$ with at most $2k(k+1)s$ actually wasted test edges. Two different
pairs need not have disjoint physical supports. No assumption on the number of proposals
through any one edge is needed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; matching certificate for collision waste)][glockKuhnLoOsthus2023]. -/
public theorem collision_witness_matching {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (T : Finset E) (b : I → Bool) (k : ℕ) (size : ∀ i, (P i).card ≤ k) :
    ∃ B ⊆ conflictPairs P T, (∀ z ∈ B, b z.1 = true ∧ b z.2 = true) ∧
      (↑B : Set (I × I)).PairwiseDisjoint (fun z ↦ ({z.1,z.2} : Finset I)) ∧
      (collisionWaste P T b).card ≤ 2 * k * (k + 1) * B.card := by
  classical
  let ends (z : I × I) := ({z.1,z.2} : Finset I)
  let A := (conflictPairs P T).filter fun z ↦ b z.1 = true ∧ b z.2 = true
  obtain ⟨B,sub,sep,hit⟩ := maximal_hits A ends (fun z _ ↦ ⟨z.1,Finset.mem_insert_self ..⟩)
  let used := B.biUnion ends
  let C := A.image Prod.fst
  let loose := C \ used
  have hits (z : I × I) (hz : z ∈ A) : z.1 ∈ used ∨ z.2 ∈ used := by
    obtain ⟨i,hi,hu⟩ := Finset.not_disjoint_iff.mp (hit z hz)
    rcases Finset.mem_insert.mp hi with h | h
    · exact Or.inl (h ▸ hu)
    · exact Or.inr ((Finset.mem_singleton.mp h) ▸ hu)
  have root (i : I) (hi : i ∈ C) : b i = true ∧ ¬Disjoint (P i) T := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨legal,marks⟩ := Finset.mem_filter.mp hz
    exact ⟨marks.1,(Finset.mem_filter.mp legal).2.2.1⟩
  have isolated : (↑loose : Set I).PairwiseDisjoint P := by
    intro i hi j hj ne; by_contra overlap
    obtain ⟨ic,iu⟩ := Finset.mem_sdiff.mp hi; obtain ⟨jc,ju⟩ := Finset.mem_sdiff.mp hj
    have a : (i,j) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ne,(root i ic).2,overlap⟩,(root i ic).1,(root j jc).1⟩
    exact (hits _ a).elim iu ju
  let U := used.biUnion P
  have pay (i : ↥loose) : ∃ e ∈ P i.val, e ∈ U := by
    obtain ⟨ic,out⟩ := Finset.mem_sdiff.mp i.property
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp ic
    have used₂ := (hits _ hz).resolve_left (fun h ↦ out (eq ▸ h))
    have overlap := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.2
    obtain ⟨e,ei,ej⟩ := Finset.not_disjoint_iff.mp overlap
    exact ⟨e,eq ▸ ei,Finset.mem_biUnion.mpr ⟨z.2,used₂,ej⟩⟩
  choose f hf hU using pay
  have small : loose.card ≤ U.card := by
    have inj : Function.Injective f := fun i j eq ↦ by
      apply Subtype.ext; by_contra ne
      exact Finset.disjoint_left.mp (isolated i.property j.property ne) (hf i) (eq.symm ▸ hf j)
    simpa using Fintype.card_le_of_injective (fun i ↦ (⟨f i,hU i⟩ : ↥U))
      (fun i j eq ↦ inj (congrArg Subtype.val eq))
  have cover : collisionWaste P T b ⊆ C.biUnion P := by
    intro e he; obtain ⟨test,wasted⟩ := Finset.mem_inter.mp he
    obtain ⟨proposed,uncovered⟩ := Finset.mem_sdiff.mp wasted
    obtain ⟨i,marked,ei⟩ := Finset.mem_biUnion.mp proposed
    have chosen := (Finset.mem_filter.mp marked).2
    have existsRival : ∃ j, i ≠ j ∧ ¬Disjoint (P i) (P j) ∧ b j = true := by
      by_contra! none
      apply uncovered; refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,chosen,?_⟩,ei⟩; intro j hj
      obtain ⟨ne,overlap⟩ := (Finset.mem_filter.mp hj).2
      simpa using none j ne.symm overlap
    obtain ⟨j,ne,overlap,hj⟩ := existsRival
    have a : (i,j) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,
      Finset.not_disjoint_iff.mpr ⟨e,ei,test⟩,overlap⟩,chosen,hj⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_image_of_mem Prod.fst a, ei⟩
  have csize : C.card ≤ used.card + loose.card := by
    have inc : C ⊆ used ∪ loose := fun i hi ↦ by
      by_cases h : i ∈ used
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    exact (Finset.card_le_card inc).trans (Finset.card_union_le ..)
  have two := count_union B ends 2 (fun z _ ↦ Finset.card_le_two)
  refine ⟨B,fun z hz ↦ (Finset.mem_filter.mp (sub hz)).1,
    fun z hz ↦ (Finset.mem_filter.mp (sub hz)).2,sep,?_⟩
  calc
    _ ≤ C.card * k := (Finset.card_le_card cover).trans (count_union C P k (fun i _ ↦ size i))
    _ ≤ (used.card + used.card * k) * k := Nat.mul_le_mul_right _
      (csize.trans (Nat.add_le_add_left (small.trans (count_union used P k (fun i _ ↦ size i))) _))
    _ = used.card * ((k + 1) * k) := by ring
    _ ≤ (B.card * 2) * ((k + 1) * k) := Nat.mul_le_mul_right _ two
    _ = _ := by ring

end MathlibExt.Combinatorics.UniversalCycles
