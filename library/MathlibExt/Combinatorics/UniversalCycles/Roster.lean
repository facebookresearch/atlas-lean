/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Storage
import Mathlib.Data.Fintype.Option

/-!
# Combining central transitions and storage permutations
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def boundary {I U L : Type*} [Fintype I] [DecidableEq I] [DecidableEq U] [DecidableEq L]
    (c : Bool × I → U) (z a b : I → L) (flag : Bool) : Option (Bool × I) → Finset (U ⊕ I × L)
  | none => (Finset.univ.filter fun i ↦ a i ≠ b i).image (fun i ↦ Sum.inr (i, b i))
  | some s => {Sum.inl (c s), Sum.inr (s.2, if s.1 = flag then z s.2 else a s.2)}

private theorem bd_dis {I U L : Type*} [Fintype I] [DecidableEq I] [DecidableEq U] [DecidableEq L]
    (c : Bool × I → U) (z a b : I → L) (flag : Bool) (ci : Function.Injective c)
    (hza : ∀ i, z i ≠ a i) (hzb : ∀ i, z i ≠ b i) :
    (Set.univ : Set (Option (Bool × I))).PairwiseDisjoint (boundary c z a b flag) := by
  intro s _ t _ hne
  apply Finset.disjoint_left.mpr
  intro v hs ht
  cases s with
  | none =>
    cases t with
    | none => exact hne rfl
    | some t =>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      simp only [boundary, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq] at ht
      rcases t with ⟨j, l⟩
      obtain ⟨rfl, he⟩ := ht
      split_ifs at he <;> first | exact hzb _ he.symm | exact (Finset.mem_filter.mp hi).2 he.symm
  | some s =>
    cases t with
    | none =>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      simp only [boundary, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq] at hs
      rcases s with ⟨j, l⟩
      obtain ⟨rfl, he⟩ := hs
      split_ifs at he <;> first | exact hzb _ he.symm | exact (Finset.mem_filter.mp hi).2 he.symm
    | some t =>
      rcases s with ⟨i, u⟩; rcases t with ⟨j, v⟩
      rcases Finset.mem_insert.mp hs with rfl | h₁
      · rcases Finset.mem_insert.mp ht with h | h
        · exact hne (congrArg some (ci (Sum.inl.inj h)))
        · simp at h
      · obtain rfl := Finset.mem_singleton.mp h₁
        rcases Finset.mem_insert.mp ht with h | h
        · simp at h
        · obtain ⟨hu, hv⟩ := Prod.mk.inj (Sum.inr.inj (Finset.mem_singleton.mp h))
          change u = v at hu; subst v
          have hn := (hza u).symm
          cases flag <;> cases i <;> cases j <;> simp_all

private def stash {I U L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L] [DecidableEq U]
    (z a b : I → L) : Finset (U ⊕ I × L) := Finset.univ.biUnion fun i ↦
      {Sum.inr (i, z i), Sum.inr (i, a i), Sum.inr (i, b i)}

private theorem bd_union {I U L : Type*} [Fintype I] [DecidableEq I] [DecidableEq U] [DecidableEq L]
    (c : Bool × I → U) (z a b : I → L) (flag : Bool) :
    Finset.univ.biUnion (boundary c z a b flag) =
      (Finset.univ.image c).image Sum.inl ∪ stash z a b := by
  ext v
  constructor
  · intro h
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp h
    cases i with
    | none =>
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp⟩)
    | some p =>
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p.2, Finset.mem_univ _, by split_ifs <;> simp⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨some p, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      have hz : Sum.inr (i, z i) ∈ Finset.univ.biUnion (boundary c z a b flag) :=
        Finset.mem_biUnion.mpr ⟨some (flag, i), Finset.mem_univ _, by simp [boundary]⟩
      have ha : Sum.inr (i, a i) ∈ Finset.univ.biUnion (boundary c z a b flag) :=
        Finset.mem_biUnion.mpr ⟨some (!flag, i), Finset.mem_univ _, by
          cases flag <;> simp [boundary]⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hz
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      obtain rfl := Finset.mem_singleton.mp hi
      by_cases eq : a i = b i
      · exact eq ▸ ha
      · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_univ _, Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, eq⟩)⟩

/-- **Disjoint buffered schedule.** Each slot has red and blue labels and a buffer different from
both. The before and after central keys are each injectively indexed by the two transitions per
slot, with images $M\cup A$ and $M\cup B$. All central keys and all slot-label keys share an
injective encoding as edges. Every encoded key in $M$, and the encoded storage edge for every
slot and every label, has a vertex outside $O$. Suppose that off every finite forbidden set there
are exclusive transformers for each individual transition and for exchanging the changed storage
labels. Then a transformer with a vertex outside $O$ in each edge gives cycle partitions with
either encoded boundary $A$ or $B$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; buffered scheduling)][glockKuhnLoOsthus2023]. -/
public theorem buffered_switch_schedule {I U L V : Type*} [Fintype I] [DecidableEq U]
    [DecidableEq L] [DecidableEq V] (k : ℕ) (z red blue : I → L) (hzr : ∀ i, z i ≠ red i)
    (hzb : ∀ i, z i ≠ blue i) (before after : Bool × I → U) (h1 : Function.Injective before)
    (h2 : Function.Injective after) (M A B : Finset U) (hab : Finset.univ.image before = M ∪ A)
    (hba : Finset.univ.image after = M ∪ B) (enc : (U ⊕ I × L) ↪ Finset V) (O : Finset V)
    (hm : ∀ u ∈ M, ∃ v ∈ enc (.inl u), v ∉ O) (hs : ∀ i l, ∃ v ∈ enc (.inr (i, l)), v ∉ O)
    (single : ∀ p : Bool × I, ∀ W : Finset V, ∃ T : Finset (Finset V),
      (∀ e ∈ T, ∃ v ∈ e, v ∉ W) ∧ HasCyclePartition k (T ∪ {enc (.inl (before p)),
        enc (.inr (p.2, if p.1 then blue p.2 else z p.2))}) ∧
      HasCyclePartition k (T ∪ {enc (.inl (after p)),
        enc (.inr (p.2, if p.1 then z p.2 else red p.2))}))
    (permute : ∀ W : Finset V, ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ W) ∧
      HasCyclePartition k (T ∪ ((Finset.univ.filter (fun i ↦ red i ≠ blue i)).image
        fun i ↦ enc (.inr (i, red i)))) ∧ HasCyclePartition k (T ∪ ((Finset.univ.filter
          (fun i ↦ red i ≠ blue i)).image fun i ↦ enc (.inr (i, blue i))))) :
    ∃ T : Finset (Finset V), (∀ e ∈ T, ∃ v ∈ e, v ∉ O) ∧
      HasCyclePartition k (T ∪ A.image (fun i ↦ enc (.inl i))) ∧
      HasCyclePartition k (T ∪ B.image (fun i ↦ enc (.inl i))) := by
  classical
  let R := boundary before z blue red false
  let S := boundary after z red blue true
  let Q := (M.image Sum.inl ∪ stash z red blue).image enc
  have symm : stash (U := U) z blue red = stash z red blue := by
    apply Finset.biUnion_congr rfl
    intro i _; rw [Finset.pair_comm (Sum.inr (i, blue i))]
  have dis (C : Option (Bool × I) → Finset (U ⊕ I × L)) (hc : Set.univ.PairwiseDisjoint C) :
      (↑(Finset.univ : Finset (Option (Bool × I))) : Set _).PairwiseDisjoint
        (fun p ↦ (C p).image enc) :=
    fun i _ j _ h ↦ (Finset.disjoint_image enc.injective).mpr
      (hc (Set.mem_univ _) (Set.mem_univ _) h)
  apply glue_exclusive_transformers Finset.univ _ _ _ _ Q O (dis R (bd_dis _ _ _ _ _ h1 hzb hzr))
    (dis S (bd_dis _ _ _ _ _ h2 hzr hzb))
  · rw [← Finset.biUnion_image, show Finset.univ.biUnion R = _ from bd_union .., hab, symm]
    simp only [Q, Finset.image_union, Finset.image_image, Function.comp_def,
      Finset.union_right_comm]
  · rw [← Finset.biUnion_image, show Finset.univ.biUnion S = _ from bd_union .., hba]
    simp only [Q, Finset.image_union, Finset.image_image, Function.comp_def,
      Finset.union_right_comm]
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h; exact hm u hu
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hs _ _
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hs _ _
      · obtain rfl := Finset.mem_singleton.mp hi; exact hs _ _
  · intro i _ W
    cases i with
    | none =>
      have hn (i : I) : blue i ≠ red i ↔ red i ≠ blue i := ne_comm
      simpa only [R, S, boundary, Finset.image_image, Function.comp_def, hn]
        using permute W
    | some p =>
      rcases p with ⟨b, i⟩
      have h := single (b, i) W
      cases b <;> simpa [R, S, boundary] using h

end MathlibExt.Combinatorics.UniversalCycles
