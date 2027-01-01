/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingPermutations
public import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingPermutationsDowlingEqSum
public import MathlibExt.Combinatorics.Enumerative.QRWhitneyNumbers
public import MathlibExt.NumberTheory.QRDowlingPolynomial
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingTypeBBijection
import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingTypeBRuns

/-!
# Flattened Stirling permutations counted by Dowling numbers

Insertion of a signed pair counts type B set partitions by their nonzero block pairs.
The resulting counts satisfy the Whitney recurrence, and the existing bijection transfers
their row sum to flattened Stirling permutations.

## References

* Adam Buck, Jennifer Elder, Azia A. Figueroa, Pamela E. Harris, Kimberly J. Harry, and
  Anthony Simpson, *Flattened Stirling Permutations*, INTEGERS 24 (2024), Article A104,
  Corollary 1.
-/

namespace MetaMathlibExt

@[expose] public section

private def liftBlock (n : ℕ) (b c : Finset ℤ) : Finset ℤ :=
  c ∪ (if c = b then {((n + 1 : ℕ) : ℤ)} else ∅) ∪
    (if c = b.image (fun x => -x) then {-((n + 1 : ℕ) : ℤ)} else ∅)
private theorem liftBlock_mem (n : ℕ) (b c : Finset ℤ) (x : ℤ) :
    x ∈ liftBlock n b c ↔ x ∈ c ∨
      (c = b ∧ x = (n + 1 : ℕ)) ∨
      (c = b.image (fun x => -x) ∧ x = -((n + 1 : ℕ) : ℤ)) := by
  classical
  unfold liftBlock
  split_ifs <;> simp_all only [Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or, false_and, true_and]; tauto
private theorem liftBlock_inter (n : ℕ) (b c : Finset ℤ)
    (hc : c ⊆ Finset.Icc (-(n : ℤ)) n) :
    liftBlock n b c ∩ Finset.Icc (-(n : ℤ)) n = c := by
  ext x
  rw [Finset.mem_inter, liftBlock_mem]
  constructor
  · rintro ⟨hx | ⟨_, hx⟩ | ⟨_, hx⟩, hi⟩
    · exact hx
    · have := Finset.mem_Icc.mp hi
      omega
    · have := Finset.mem_Icc.mp hi
      omega
  · intro hx
    exact ⟨Or.inl hx, hc hx⟩
private def joinPair (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (hP : IsTypeBSetPartition P) (b : Finset ℤ) (hb : b ∈ P.parts) :
    Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)) := by
  classical
  have hbn : b.image (fun x => -x) ∈ P.parts := hP.1 b hb
  have old (c : Finset ℤ) (hc : c ∈ P.parts) (x : ℤ) (hx : x ∈ c) :
      x ≠ (n + 1 : ℕ) ∧ x ≠ -((n + 1 : ℕ) : ℤ) := by
    have := Finset.mem_Icc.mp (P.subset hc hx)
    omega
  refine Finpartition.ofExistsUnique (P.parts.image (liftBlock n b)) ?_ ?_ ?_
  · intro c hc x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [liftBlock_mem] at hx
    rcases hx with hx | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have := Finset.mem_Icc.mp (P.subset hd hx)
      simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc]; omega
  · intro x hx
    by_cases hp : x = (n + 1 : ℕ)
    · subst x
      refine ⟨liftBlock n b b, ⟨Finset.mem_image_of_mem _ hb, ?_⟩, ?_⟩
      · rw [liftBlock_mem]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc.1
        have hm := (liftBlock_mem n b d _).mp hc.2
        rcases hm with hm | ⟨hd', _⟩ | ⟨_, he⟩
        · exact ((old d hd _ hm).1 rfl).elim
        · rw [hd']
        · omega
    · by_cases hn : x = -((n + 1 : ℕ) : ℤ)
      · subst x
        refine ⟨liftBlock n b (b.image (fun x => -x)),
          ⟨Finset.mem_image_of_mem _ hbn, ?_⟩, ?_⟩
        · rw [liftBlock_mem]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · intro c hc
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc.1
          have hm := (liftBlock_mem n b d _).mp hc.2
          rcases hm with hm | ⟨_, he⟩ | ⟨hd', _⟩
          · exact ((old d hd _ hm).2 rfl).elim
          · omega
          · rw [hd']
      · have hxo : x ∈ Finset.Icc (-(n : ℤ)) n := by
          have := Finset.mem_Icc.mp hx
          simp only [Finset.mem_Icc]
          omega
        refine ⟨liftBlock n b (P.part x),
          ⟨Finset.mem_image_of_mem _ (P.part_mem.mpr hxo), ?_⟩, ?_⟩
        · rw [liftBlock_mem]
          exact Or.inl (P.mem_part hxo)
        · intro c hc
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc.1
          have hm := (liftBlock_mem n b d x).mp hc.2
          rcases hm with hm | ⟨_, he⟩ | ⟨_, he⟩
          · rw [P.part_eq_of_mem hd hm]
          · exact (hp he).elim
          · exact (hn he).elim
  · intro he
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp he
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hc
    have : x ∈ liftBlock n b c := (liftBlock_mem n b c x).mpr (Or.inl hx)
    simp [hce] at this
private theorem liftBlock_neg (n : ℕ) (b c : Finset ℤ) :
    (liftBlock n b c).image (fun x => -x) =
      liftBlock n b (c.image (fun x => -x)) := by
  classical
  have invol (d : Finset ℤ) :
      (d.image (fun x => -x)).image (fun x => -x) = d := by
    simp [Finset.image_image]
  have eq1 : c.image (fun x => -x) = b ↔ c = b.image (fun x => -x) := by
    constructor
    · intro h
      rw [← h, invol]
    · intro h
      rw [h, invol]
  have eq2 : c.image (fun x => -x) = b.image (fun x => -x) ↔ c = b :=
    (Finset.image_injective (fun x y h => neg_injective h)).eq_iff
  simp only [liftBlock, Finset.image_union, apply_ite, Finset.image_singleton,
    Finset.image_empty, neg_neg]
  simp only [eq1, eq2]
  split_ifs <;> ac_rfl
private theorem joinPair_parts (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (hP : IsTypeBSetPartition P) (b : Finset ℤ) (hb : b ∈ P.parts) :
    (joinPair n P hP b hb).parts = P.parts.image (liftBlock n b) := rfl
private theorem joinPair_typeB (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (hP : IsTypeBSetPartition P) (b : Finset ℤ) (hb : b ∈ P.parts) :
    IsTypeBSetPartition (joinPair n P hP b hb) := by
  classical
  apply isTypeBSetPartition_iff_neg_closed_and_zero_mem.mpr
  constructor
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [liftBlock_neg]
    exact Finset.mem_image_of_mem _ (hP.1 d hd)
  · intro c hc hf
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    have he : d.image (fun x => -x) = d := by
      have ht := congrArg (fun c => c ∩ Finset.Icc (-(n : ℤ)) n) hf
      rw [liftBlock_neg, liftBlock_inter n b _ (P.subset (hP.1 d hd)),
        liftBlock_inter n b d (P.subset hd)] at ht
      exact ht
    exact (liftBlock_mem n b d 0).mpr (Or.inl
      ((isTypeBSetPartition_iff_neg_closed_and_zero_mem.mp hP).2 d hd he))
private theorem joinPair_restrict (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (hP : IsTypeBSetPartition P) (b : Finset ℤ) (hb : b ∈ P.parts) :
    (joinPair n P hP b hb).restrict (b := Finset.Icc (-(n : ℤ)) n)
      (by intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega) = P := by
  classical
  apply Finpartition.ext
  rw [Finpartition.parts_restrict, joinPair_parts, Finset.image_image]
  have he : P.parts.image (fun c => liftBlock n b c ∩ Finset.Icc (-(n : ℤ)) n) = P.parts := by
    rw [Finset.image_congr (fun c hc => liftBlock_inter n b c (P.subset hc))]
    exact Finset.image_id
  change (P.parts.image (fun c => liftBlock n b c ∩ Finset.Icc (-(n : ℤ)) n)).erase ∅ = P.parts
  rw [he]
  simpa only [Finset.bot_eq_empty] using Finset.erase_eq_of_notMem P.bot_notMem
private theorem joinPair_card (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n))
    (hP : IsTypeBSetPartition P) (b : Finset ℤ) (hb : b ∈ P.parts) :
    (joinPair n P hP b hb).parts.card = P.parts.card := by
  classical
  rw [joinPair_parts]
  apply Finset.card_image_of_injOn
  intro c hc d hd he
  have ht := congrArg (fun c => c ∩ Finset.Icc (-(n : ℤ)) n) he
  simpa only [liftBlock_inter n b c (P.subset hc),
    liftBlock_inter n b d (P.subset hd)] using ht
private def freshPair (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)) := by
  classical
  let a : ℤ := n + 1
  have ha : a ∉ Finset.Icc (-(n : ℤ)) n := by
    simp only [a, Finset.mem_Icc]
    omega
  let Q := P.extend (b := {a}) (by simp) (by simpa using ha)
    (c := insert a (Finset.Icc (-(n : ℤ)) n)) (by simp)
  refine Q.extend (b := {-a}) (by simp) ?_
    (c := Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)) ?_
  · simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_Icc, not_or]
    dsimp [a]
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    dsimp [a]
    omega
private theorem freshPair_parts (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    (freshPair n P).parts =
      insert {-((n + 1 : ℕ) : ℤ)} (insert {((n + 1 : ℕ) : ℤ)} P.parts) := rfl
private theorem freshPair_typeB (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) (hP : IsTypeBSetPartition P) :
    IsTypeBSetPartition (freshPair n P) := by
  classical
  apply isTypeBSetPartition_iff_neg_closed_and_zero_mem.mpr
  constructor
  · intro c hc
    rw [freshPair_parts] at hc ⊢
    rcases Finset.mem_insert.mp hc with rfl | hc
    · simp
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP.1 c hc))
  · intro c hc hf
    rw [freshPair_parts] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · have ht : ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := by simpa using hf
      omega
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · have ht : -((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by simpa using hf
        omega
      · exact (isTypeBSetPartition_iff_neg_closed_and_zero_mem.mp hP).2 c hc hf
private theorem freshPair_card (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    (freshPair n P).parts.card = P.parts.card + 2 := by
  classical
  have hp : {((n + 1 : ℕ) : ℤ)} ∉ P.parts := by
    intro h
    have := Finset.mem_Icc.mp (P.subset h (Finset.mem_singleton_self _))
    omega
  have hn : {-((n + 1 : ℕ) : ℤ)} ∉ P.parts := by
    intro h
    have := Finset.mem_Icc.mp (P.subset h (Finset.mem_singleton_self _))
    omega
  have hne : {-((n + 1 : ℕ) : ℤ)} ∉ insert {((n + 1 : ℕ) : ℤ)} P.parts := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, hn⟩
    intro h
    have : -((n + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by simpa using h
    omega
  rw [freshPair_parts, Finset.card_insert_of_notMem hne, Finset.card_insert_of_notMem hp]
private theorem freshPair_restrict (n : ℕ)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) :
    (freshPair n P).restrict (b := Finset.Icc (-(n : ℤ)) n)
      (by intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega) = P := by
  classical
  have hi : P.parts.image (fun c => c ∩ Finset.Icc (-(n : ℤ)) n) = P.parts := by
    rw [Finset.image_congr (fun c hc => Finset.inter_eq_left.mpr (P.subset hc))]
    exact Finset.image_id
  have hp : {((n + 1 : ℕ) : ℤ)} ∩ Finset.Icc (-(n : ℤ)) n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc] at hx
    omega
  have hn : {-((n + 1 : ℕ) : ℤ)} ∩ Finset.Icc (-(n : ℤ)) n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc] at hx
    omega
  apply Finpartition.ext
  rw [Finpartition.parts_restrict, freshPair_parts]
  change (Finset.image (fun c => c ∩ Finset.Icc (-(n : ℤ)) n)
    (insert {-((n + 1 : ℕ) : ℤ)} (insert {((n + 1 : ℕ) : ℤ)} P.parts))).erase ∅ = P.parts
  rw [Finset.image_insert, Finset.image_insert, hp, hn, hi, Finset.insert_idem,
    Finset.erase_insert_eq_erase]
  simpa only [Finset.bot_eq_empty] using Finset.erase_eq_of_notMem P.bot_notMem
private theorem restrict_typeB (n m : ℕ) (h : m ≤ n)
    (P : Finpartition (Finset.Icc (-(n : ℤ)) n)) (hP : IsTypeBSetPartition P) :
    IsTypeBSetPartition (P.restrict (b := Finset.Icc (-(m : ℤ)) m)
      (by intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega)) := by
  classical
  let s := Finset.Icc (-(m : ℤ)) m
  have closed : ∀ b ∈ P.parts, b.image (fun x => -x) ∈ P.parts := hP.1
  have hi (b : Finset ℤ) :
      (b ∩ s).image (fun x => -x) = b.image (fun x => -x) ∩ s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_inter, s, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy, hyl, hyu⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by omega, by omega⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyl, hyu⟩
      exact ⟨y, ⟨hy, by omega, by omega⟩, rfl⟩
  apply isTypeBSetPartition_iff_neg_closed_and_zero_mem.mpr
  constructor
  · intro b hb
    obtain ⟨hne, a, ha, rfl⟩ := by
      simpa only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
        Finset.bot_eq_empty] using hb
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    refine ⟨?_, a.image (fun x => -x), closed a ha, (hi a).symm⟩
    intro he
    apply hne
    simpa using he
  · intro b hb hf
    obtain ⟨hne, a, ha, rfl⟩ := by
      simpa only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
        Finset.bot_eq_empty] using hb
    have hself : a.image (fun x => -x) = a := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx' : x ∈ a.image (fun x => -x) := by
        have : x ∈ (a ∩ s).image (fun x => -x) := hf.symm ▸ hx
        rw [hi] at this
        exact (Finset.mem_inter.mp this).1
      exact (P.part_eq_of_mem (closed a ha) hx').symm.trans
        (P.part_eq_of_mem ha (Finset.mem_inter.mp hx).1)
    exact Finset.mem_inter.mpr
      ⟨(isTypeBSetPartition_iff_neg_closed_and_zero_mem.mp hP).2 a ha hself, by simp⟩
private theorem neg_inter (n : ℕ) (c : Finset ℤ) :
    (c ∩ Finset.Icc (-(n : ℤ)) n).image (fun x => -x) =
      c.image (fun x => -x) ∩ Finset.Icc (-(n : ℤ)) n := by
  ext x
  simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy, hyl, hyu⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyl, hyu⟩
    exact ⟨y, ⟨hy, by omega, by omega⟩, rfl⟩
private theorem outerPart_lift (n : ℕ)
    (Q : Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)))
    (hQ : IsTypeBSetPartition Q)
    (hb : (Q.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n).Nonempty)
    (c : Finset ℤ) (hc : c ∈ Q.parts) :
    liftBlock n (Q.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n)
      (c ∩ Finset.Icc (-(n : ℤ)) n) = c := by
  classical
  let s := Finset.Icc (-(n : ℤ)) n
  let a : ℤ := n + 1
  have ha : a ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) := by
    simp only [a, Finset.mem_Icc]
    omega
  have hna : -a ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) := by
    simp only [a, Finset.mem_Icc]
    omega
  have hn : (Q.part (-a) ∩ s).Nonempty := by
    obtain ⟨y, hy⟩ := hb
    obtain ⟨hy, hi⟩ := Finset.mem_inter.mp hy
    refine ⟨-y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [IsTypeBSetPartition.part_neg (n := n + 1) hQ ha]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · have := Finset.mem_Icc.mp hi
      simp only [s, Finset.mem_Icc]
      omega
  have every (d : Finset ℤ) (hd : d ∈ Q.parts) : (d ∩ s).Nonempty := by
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hd
    by_cases hi : x ∈ s
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hi⟩⟩
    · have bound := Finset.mem_Icc.mp (Q.subset hd hx)
      have hout : x = a ∨ x = -a := by
        simp only [s, Finset.mem_Icc] at hi
        dsimp [a]
        omega
      rcases hout with rfl | rfl
      · rwa [← Q.part_eq_of_mem hd hx]
      · rwa [← Q.part_eq_of_mem hd hx]
  have inj (d : Finset ℤ) (hd : d ∈ Q.parts) (e : Finset ℤ) (he : e ∈ Q.parts)
      (hde : d ∩ s = e ∩ s) : d = e := by
    obtain ⟨x, hx⟩ := every d hd
    have hx' : x ∈ e ∩ s := hde ▸ hx
    exact (Q.part_eq_of_mem hd (Finset.mem_inter.mp hx).1).symm.trans
      (Q.part_eq_of_mem he (Finset.mem_inter.mp hx').1)
  have e1 : c ∩ s = Q.part a ∩ s ↔ a ∈ c := by
    constructor
    · intro h
      rw [inj c hc _ (Q.part_mem.mpr ha) h]
      exact Q.mem_part ha
    · intro h
      rw [Q.part_eq_of_mem hc h]
  have e2 : c ∩ s = (Q.part a ∩ s).image (fun x => -x) ↔ -a ∈ c := by
    rw [neg_inter, ← IsTypeBSetPartition.part_neg (n := n + 1) hQ ha]
    constructor
    · intro h
      rw [inj c hc _ (Q.part_mem.mpr hna) h]
      exact Q.mem_part hna
    · intro h
      rw [Q.part_eq_of_mem hc h]
  ext x
  rw [liftBlock_mem]
  change x ∈ c ∩ s ∨ (c ∩ s = Q.part a ∩ s ∧ x = a) ∨
    (c ∩ s = (Q.part a ∩ s).image (fun x => -x) ∧ x = -a) ↔ x ∈ c
  rw [e1, e2, Finset.mem_inter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> exact h
  · intro h
    by_cases hi : x ∈ s
    · exact Or.inl ⟨h, hi⟩
    · have bound := Finset.mem_Icc.mp (Q.subset hc h)
      have hout : x = a ∨ x = -a := by
        simp only [s, Finset.mem_Icc] at hi
        dsimp [a]
        omega
      rcases hout with rfl | rfl
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
private def restrictOuter (n : ℕ)
    (Q : Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ))) :
    Finpartition (Finset.Icc (-(n : ℤ)) n) :=
  Q.restrict (by intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega)
private theorem restrictOuter_typeB (n : ℕ)
    (Q : Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)))
    (hQ : IsTypeBSetPartition Q) : IsTypeBSetPartition (restrictOuter n Q) :=
  restrict_typeB (n + 1) n (by omega) Q hQ
private theorem recover_join (n : ℕ)
    (Q : Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)))
    (hQ : IsTypeBSetPartition Q)
    (hb : (Q.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n).Nonempty) :
    ∃ b : Finset ℤ, ∃ h : b ∈ (restrictOuter n Q).parts,
      joinPair n (restrictOuter n Q) (restrictOuter_typeB n Q hQ) b h = Q := by
  classical
  let b := Q.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n
  have ha : ((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) := by
    simp only [Finset.mem_Icc]
    omega
  have hbm : b ∈ (restrictOuter n Q).parts := by
    rw [restrictOuter, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    exact ⟨hb.ne_empty, _, Q.part_mem.mpr ha, rfl⟩
  refine ⟨b, hbm, Finpartition.ext ?_⟩
  rw [joinPair_parts, restrictOuter, Finpartition.parts_restrict]
  ext c
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨d, ⟨hne, e, he, rfl⟩, rfl⟩
    rw [outerPart_lift n Q hQ hb e he]
    exact he
  · intro hc
    have hl := outerPart_lift n Q hQ hb c hc
    have hne : c ∩ Finset.Icc (-(n : ℤ)) n ≠ ∅ := by
      intro h
      have hb0 : b ≠ ∅ := hb.ne_empty
      have hbn0 : b.image (fun x => -x) ≠ ∅ := by simpa using hb0
      change liftBlock n b (c ∩ Finset.Icc (-(n : ℤ)) n) = c at hl
      have hc0 : c = ∅ := by
        simpa only [h, liftBlock, ite_eq_right (Ne.symm hb0), ite_eq_right (Ne.symm hbn0),
          Finset.union_empty] using hl.symm
      exact Q.bot_notMem (by simpa only [hc0, Finset.bot_eq_empty] using hc)
    exact ⟨_, ⟨hne, c, hc, rfl⟩, hl⟩
private theorem recover_fresh (n : ℕ)
    (Q : Finpartition (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ)))
    (hQ : IsTypeBSetPartition Q)
    (hb : Q.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n = ∅) :
    freshPair n (restrictOuter n Q) = Q := by
  classical
  let s := Finset.Icc (-(n : ℤ)) n
  let a : ℤ := n + 1
  change Q.part a ∩ s = ∅ at hb
  have ha : a ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) := by
    simp only [a, Finset.mem_Icc]; omega
  have hna : -a ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) := by
    simp only [a, Finset.mem_Icc]; omega
  have hnot : -a ∉ Q.part a := by
    intro h
    have hf : (Q.part a).image (fun x => -x) = Q.part a := by
      rw [← hQ.part_neg ha]
      exact Q.part_eq_of_mem (Q.part_mem.mpr ha) h
    have h0 := (isTypeBSetPartition_iff_neg_closed_and_zero_mem.mp hQ).2
      _ (Q.part_mem.mpr ha) hf
    have : (0 : ℤ) ∈ Q.part a ∩ s := Finset.mem_inter.mpr ⟨h0, by simp [s]⟩
    exact Finset.notMem_empty _ (hb ▸ this)
  have hpos : Q.part a = {a} := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      have bound := Finset.mem_Icc.mp (Q.part_subset a hx)
      have hn : x ∉ s := by
        intro hi
        have : x ∈ Q.part a ∩ s := Finset.mem_inter.mpr ⟨hx, hi⟩
        exact Finset.notMem_empty _ (hb ▸ this)
      have hout : x = a ∨ x = -a := by
        simp only [s, Finset.mem_Icc] at hn
        dsimp [a]
        omega
      exact hout.resolve_right (fun he => hnot (he ▸ hx))
    · rintro rfl
      exact Q.mem_part ha
  have hneg : Q.part (-a) = {-a} := by rw [hQ.part_neg ha, hpos]; simp
  have old (c : Finset ℤ) (hc : c ∈ Q.parts) (hp : c ≠ {a}) (hn : c ≠ {-a}) :
      c ∩ s = c := by
    apply Finset.inter_eq_left.mpr
    intro x hx
    have bound := Finset.mem_Icc.mp (Q.subset hc hx)
    have hxa : x ≠ a := by
      rintro rfl
      exact hp ((Q.part_eq_of_mem hc hx).symm.trans hpos)
    have hxna : x ≠ -a := by
      rintro rfl
      exact hn ((Q.part_eq_of_mem hc hx).symm.trans hneg)
    simp only [s, Finset.mem_Icc]
    dsimp [a] at hxa hxna
    omega
  apply Finpartition.ext
  rw [freshPair_parts]
  ext c
  change c ∈ insert {-a} (insert {a} (restrictOuter n Q).parts) ↔ c ∈ Q.parts
  constructor
  · intro hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [← hneg]
      exact Q.part_mem.mpr hna
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · rw [← hpos]
        exact Q.part_mem.mpr ha
      · obtain ⟨hne, d, hd, rfl⟩ := by
          simpa only [restrictOuter, Finpartition.parts_restrict, Finset.mem_erase,
            Finset.mem_image, Finset.bot_eq_empty] using hc
        have hp : d ≠ {a} := by
          rintro rfl
          apply hne
          rw [← hpos]
          exact hb
        have hn : d ≠ {-a} := by
          rintro rfl
          apply hne
          rw [← hneg, hQ.part_neg ha, ← neg_inter]
          change (Q.part a ∩ s).image (fun x => -x) = ∅
          rw [hb]
          simp
        rw [old d hd hp hn]
        exact hd
  · intro hc
    by_cases hp : c = {a}
    · rw [hp]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · by_cases hn : c = {-a}
      · rw [hn]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        rw [restrictOuter, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
        exact ⟨Q.ne_bot hc, c, hc, old c hc hp hn⟩
private abbrev TypeB (n : ℕ) :=
  {P : Finpartition (Finset.Icc (-(n : ℤ)) n) // IsTypeBSetPartition P}
private abbrev Extensions (n : ℕ) :=
  (P : TypeB n) × Option {b : Finset ℤ // b ∈ P.val.parts}
private noncomputable def extendPartition (n : ℕ) : Extensions n → TypeB (n + 1)
  | ⟨P, none⟩ => ⟨freshPair n P.val, freshPair_typeB n P.val P.property⟩
  | ⟨P, some b⟩ => ⟨joinPair n P.val P.property b.val b.property,
      joinPair_typeB n P.val P.property b.val b.property⟩
private theorem restrict_extendPartition (n : ℕ) (x : Extensions n) :
    restrictOuter n (extendPartition n x).val = x.1.val := by
  rcases x with ⟨P, o⟩
  cases o with
  | none => exact freshPair_restrict n P.val
  | some b => exact joinPair_restrict n P.val P.property b.val b.property
private theorem trace_join (n : ℕ) (P : TypeB n)
    (b : {b : Finset ℤ // b ∈ P.val.parts}) :
    (joinPair n P.val P.property b.val b.property).part ((n + 1 : ℕ) : ℤ) ∩
      Finset.Icc (-(n : ℤ)) n = b.val := by
  have hp : (joinPair n P.val P.property b.val b.property).part ((n + 1 : ℕ) : ℤ) =
      liftBlock n b.val b.val := by
    apply Finpartition.part_eq_of_mem
    · exact Finset.mem_image_of_mem _ b.property
    · rw [liftBlock_mem]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rw [hp, liftBlock_inter n b.val b.val (P.val.subset b.property)]
private theorem trace_fresh (n : ℕ) (P : TypeB n) :
    (freshPair n P.val).part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n = ∅ := by
  have hp : (freshPair n P.val).part ((n + 1 : ℕ) : ℤ) = {((n + 1 : ℕ) : ℤ)} := by
    apply Finpartition.part_eq_of_mem
    · rw [freshPair_parts]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_singleton_self _
  rw [hp]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc] at hx
  omega
private theorem extendPartition_bijective (n : ℕ) : Function.Bijective (extendPartition n) := by
  classical
  constructor
  · rintro ⟨P, o⟩ ⟨R, p⟩ he
    have hp : P = R := Subtype.ext (by
      have ht := congrArg (fun x : TypeB (n + 1) => restrictOuter n x.val) he
      simpa only [restrict_extendPartition] using ht)
    subst R
    apply congrArg (fun o : Option {b : Finset ℤ // b ∈ P.val.parts} => (⟨P, o⟩ : Extensions n))
    have ht := congrArg (fun x : TypeB (n + 1) =>
      x.val.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n) he
    cases o with
    | none =>
      cases p with
      | none => rfl
      | some b =>
        have ht' : ∅ = b.val := by simpa only [extendPartition, trace_fresh, trace_join] using ht
        exact (P.val.nonempty_of_mem_parts b.property).ne_empty ht'.symm |>.elim
    | some b =>
      cases p with
      | none =>
        have ht' : b.val = ∅ := by simpa only [extendPartition, trace_fresh, trace_join] using ht
        exact (P.val.nonempty_of_mem_parts b.property).ne_empty ht' |>.elim
      | some c =>
        have ht' : b.val = c.val := by simpa only [extendPartition, trace_join] using ht
        exact congrArg some (Subtype.ext ht')
  · intro Q
    by_cases hb : (Q.val.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n).Nonempty
    · obtain ⟨b, h, he⟩ := recover_join n Q.val Q.property hb
      exact ⟨⟨⟨restrictOuter n Q.val, restrictOuter_typeB n Q.val Q.property⟩, some ⟨b, h⟩⟩,
        Subtype.ext he⟩
    · have hb' : Q.val.part ((n + 1 : ℕ) : ℤ) ∩ Finset.Icc (-(n : ℤ)) n = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hb
      exact ⟨⟨⟨restrictOuter n Q.val, restrictOuter_typeB n Q.val Q.property⟩, none⟩,
        Subtype.ext (recover_fresh n Q.val Q.property hb')⟩
private noncomputable def extensionEquiv (n : ℕ) : Extensions n ≃ TypeB (n + 1) :=
  Equiv.ofBijective (extendPartition n) (extendPartition_bijective n)
private theorem parts_card_zero (P : TypeB 0) : P.val.parts.card = 1 := by
  have hl : 1 ≤ P.val.parts.card := Finset.one_le_card.mpr
    ⟨P.val.part 0, P.val.part_mem.mpr (by simp)⟩
  have hu := P.val.card_parts_le_card
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.card_singleton] at hu
  omega
private theorem typeB_zero_unique (P R : TypeB 0) : P = R := by
  have hp : P.val.parts = {Finset.Icc (-(0 : ℤ)) 0} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (parts_card_zero P)
    have he : b = Finset.Icc (-(0 : ℤ)) 0 := by
      simpa only [hb, Finset.sup_singleton, id_eq, Nat.cast_zero] using P.val.sup_parts
    simpa only [he] using hb
  have hr : R.val.parts = {Finset.Icc (-(0 : ℤ)) 0} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (parts_card_zero R)
    have he : b = Finset.Icc (-(0 : ℤ)) 0 := by
      simpa only [hb, Finset.sup_singleton, id_eq, Nat.cast_zero] using R.val.sup_parts
    simpa only [he] using hb
  exact Subtype.ext (Finpartition.ext (hp.trans hr.symm))
private theorem parts_card_odd (n : ℕ) (P : TypeB n) :
    ∃ k ≤ n, P.val.parts.card = 2 * k + 1 := by
  induction n with
  | zero => exact ⟨0, le_rfl, parts_card_zero P⟩
  | succ n ih =>
    obtain ⟨⟨R, o⟩, rfl⟩ := (extendPartition_bijective n).surjective P
    obtain ⟨k, hk, he⟩ := ih R
    cases o with
    | none =>
      refine ⟨k + 1, by omega, ?_⟩
      change (freshPair n R.val).parts.card = _
      rw [freshPair_card, he]
      omega
    | some b =>
      refine ⟨k, by omega, ?_⟩
      change (joinPair n R.val R.property b.val b.property).parts.card = _
      rw [joinPair_card, he]
private def blockRank (n : ℕ) (P : TypeB n) : ℕ := (P.val.parts.card - 1) / 2
private theorem blockRank_spec (n : ℕ) (P : TypeB n) :
    P.val.parts.card = 2 * blockRank n P + 1 ∧ blockRank n P ≤ n := by
  obtain ⟨k, hk, he⟩ := parts_card_odd n P
  have hr : blockRank n P = k := by simp only [blockRank, he]; omega
  exact ⟨hr ▸ he, hr ▸ hk⟩
private theorem blockRank_extend (n : ℕ) (P : TypeB n)
    (o : Option {b : Finset ℤ // b ∈ P.val.parts}) :
    blockRank (n + 1) (extendPartition n ⟨P, o⟩) =
      blockRank n P + (if o.isNone then 1 else 0) := by
  cases o with
  | none =>
    simp only [blockRank, extendPartition, freshPair_card, Option.isNone_none, ite_true]
    have := (blockRank_spec n P).1
    omega
  | some b =>
    simp only [blockRank, extendPartition, joinPair_card, Option.isNone_some, Bool.false_eq_true,
      ite_false, Nat.add_zero]
private noncomputable def rankCount (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card {P : TypeB n // blockRank n P = k}
private noncomputable def splitRankEquiv (n k : ℕ) :
    {x : Extensions n // blockRank n x.1 + (if x.2.isNone then 1 else 0) = k} ≃
      ({P : TypeB n // blockRank n P + 1 = k} ⊕
        ((P : {P : TypeB n // blockRank n P = k}) ×
          {b : Finset ℤ // b ∈ P.val.val.parts})) := by
  classical
  exact {
    toFun := fun ⟨⟨P, o⟩, h⟩ => by
      cases o with
      | none => exact Sum.inl ⟨P, h⟩
      | some b => exact Sum.inr ⟨⟨P, by simpa only [Option.isNone_some,
          Bool.false_eq_true, ite_false, Nat.add_zero] using h⟩, b⟩
    invFun := fun x => by
      cases x with
      | inl P => exact ⟨⟨P.val, none⟩, P.property⟩
      | inr x => exact ⟨⟨x.1.val, some x.2⟩, by
          simpa only [Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero]
            using x.1.property⟩
    left_inv := by rintro ⟨⟨P, o⟩, h⟩; cases o <;> rfl
    right_inv := by rintro (P | ⟨P, b⟩) <;> rfl }
open scoped Classical in
private theorem rankCount_step (n k : ℕ) :
    rankCount (n + 1) k =
      Fintype.card {P : TypeB n // blockRank n P + 1 = k} +
        (2 * k + 1) * rankCount n k := by
  classical
  let e0 : {x : Extensions n // blockRank n x.1 + (if x.2.isNone then 1 else 0) = k} ≃
      {P : TypeB (n + 1) // blockRank (n + 1) P = k} :=
    Equiv.subtypeEquiv (extensionEquiv n) (fun ⟨P, o⟩ => by
      change (blockRank n P + (if o.isNone then 1 else 0) = k) ↔
        blockRank (n + 1) (extendPartition n ⟨P, o⟩) = k
      rw [blockRank_extend])
  let e := e0.symm.trans (splitRankEquiv n k)
  change Fintype.card {P : TypeB (n + 1) // blockRank (n + 1) P = k} = _
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma]
  apply congrArg (fun t : ℕ => Fintype.card {P : TypeB n // blockRank n P + 1 = k} + t)
  have he (P : {P : TypeB n // blockRank n P = k}) :
      Fintype.card {b : Finset ℤ // b ∈ P.val.val.parts} = 2 * k + 1 := by
    rw [Fintype.card_coe, (blockRank_spec n P.val).1, P.property]
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, rankCount]
  exact Nat.mul_comm _ _
private theorem rankCount_succ_succ (n k : ℕ) :
    rankCount (n + 1) (k + 1) = rankCount n k +
      (2 * (k + 1) + 1) * rankCount n (k + 1) := by
  classical
  rw [rankCount_step]
  apply congrArg (fun t : ℕ => t + (2 * (k + 1) + 1) * rankCount n (k + 1))
  exact Fintype.card_congr (Equiv.subtypeEquiv
    (p := fun P => blockRank n P + 1 = k + 1) (q := fun P => blockRank n P = k)
    (Equiv.refl (TypeB n)) (fun P => Nat.add_right_cancel_iff))
private theorem rankCount_succ_zero (n : ℕ) : rankCount (n + 1) 0 = rankCount n 0 := by
  classical
  have : IsEmpty {P : TypeB n // blockRank n P + 1 = 0} :=
    ⟨fun P => by have := P.property; omega⟩
  rw [rankCount_step, Fintype.card_of_isEmpty]
  simp
private theorem rankCount_zero_zero : rankCount 0 0 = 1 := by
  classical
  let P : TypeB 0 := ⟨Finpartition.indiscrete (by simp), isTypeBSetPartition_indiscrete 0⟩
  have hp : blockRank 0 P = 0 := Nat.eq_zero_of_le_zero (blockRank_spec 0 P).2
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨P, hp⟩, fun Q => Subtype.ext (typeB_zero_unique Q.val P)⟩
private theorem rankCount_zero_succ (k : ℕ) : rankCount 0 (k + 1) = 0 := by
  classical
  have : IsEmpty {P : TypeB 0 // blockRank 0 P = k + 1} := ⟨fun P => by
    have := (blockRank_spec 0 P.val).2
    have := P.property
    omega⟩
  exact Fintype.card_of_isEmpty
private theorem rankCount_whitney (n k : ℕ) :
    (rankCount n k : ℂ) = QRWhitney.whitneySecond 2 1 1 n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [rankCount_zero_zero, QRWhitney.whitneySecond_zero_zero, Nat.cast_one]
    | succ k => rw [rankCount_zero_succ, QRWhitney.whitneySecond_zero_succ, Nat.cast_zero]
  | succ n ih =>
    cases k with
    | zero => rw [rankCount_succ_zero, QRWhitney.whitneySecond_succ_zero, ih, one_mul]
    | succ k =>
      rw [rankCount_succ_succ, Nat.cast_add, Nat.cast_mul, ih, ih,
        QRWhitney.whitneySecond_succ_succ]
      simp [QRWhitney.qBrack]
open scoped Classical in
private theorem typeB_card_sum (n : ℕ) :
    Fintype.card (TypeB n) = ∑ k ∈ Finset.range (n + 1), rankCount n k := by
  classical
  have he (k : ℕ) : rankCount n k =
      (Finset.univ.filter (fun P : TypeB n => blockRank n P = k)).card :=
    Fintype.card_subtype _
  simp_rw [he]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hf : Finset.univ.filter (fun P : TypeB n => blockRank n P ∈ Finset.range (n + 1)) =
      Finset.univ := Finset.filter_eq_self.mpr (fun P _ =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (blockRank_spec n P).2))
  rw [hf, Finset.card_univ]
private theorem count_transfer (n : ℕ) (hn : 1 ≤ n) :
    flattenedStirlingCount (n + 1) =
      Set.ncard {P : Finpartition (Finset.Icc (-(n : ℤ)) n) | IsTypeBSetPartition P} := by
  obtain ⟨e⟩ := nonempty_flattenedStirling_equiv_typeBSetPartition n hn
  exact Set.ncard_congr' e

/-- **Flattened Stirling permutations are counted by Dowling numbers.** For every $n \ge 1$, the
number $|\mathrm{flat}(Q_{n+1})|$ of flattened Stirling permutations of order $n + 1$ equals the
Dowling number $D_n = \sum_{k=0}^{n} W_{2,1,1}(n, k)$, where $W_{2,1,1}(n, k)$ are the
$(q, r)$-Whitney numbers of the second kind with $m = 2$, $r = 1$ and $q = 1$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Corollary 1. -/
public theorem flattenedStirlingCount_succ_eq_dowling (n : ℕ) (hn : 1 ≤ n) :
    (flattenedStirlingCount (n + 1) : ℂ) = qrDowlingNumber (QRWhitney.whitneySecond 2 1 1) n := by
  classical
  have hc : Set.ncard {P : Finpartition (Finset.Icc (-(n : ℤ)) n) | IsTypeBSetPartition P} =
      Fintype.card (TypeB n) := Nat.card_eq_fintype_card
  rw [count_transfer n hn, hc, typeB_card_sum, Nat.cast_sum, qrDowlingNumber_eq_sum]
  exact Finset.sum_congr rfl (fun k _ => rankCount_whitney n k)

/-- **A binomial–Stirling formula for flattened Stirling permutations.** For every natural number
$n$, the number of flattened Stirling permutations of order $n + 1$ is
$$
|\mathrm{flat}(Q_{n+1})| = \sum_{i=0}^{n} \binom{n}{i} \sum_{k=0}^{n-i} 2^{n-i-k} S(n-i, k),
$$
where $S(a, k)$ are the Stirling numbers of the second kind, with $S(0, 0) = 1$.

Source: Buck, Elder, Figueroa, Harris, Harry, Simpson, *Flattened Stirling
Permutations*, INTEGERS 24 (2024), Article A104, Theorem 4. -/
public theorem flattenedStirlingCount_succ_eq_sum (n : ℕ) :
    flattenedStirlingCount (n + 1) =
      ∑ i ∈ Finset.range (n + 1), n.choose i *
        ∑ k ∈ Finset.range (n - i + 1), 2 ^ (n - i - k) * Nat.stirlingSecond (n - i) k := by
  by_cases hn : 1 ≤ n
  · exact Nat.cast_injective (R := ℂ) ((flattenedStirlingCount_succ_eq_dowling n hn).trans
      (dowling_eq_sum n hn))
  obtain rfl : n = 0 := by omega
  suffices flattenedStirlingCount 1 = 1 by simpa using this
  apply Set.ncard_eq_one.mpr
  refine ⟨fun _ => 1, ?_⟩
  ext w
  change (IsStirlingPermutation 1 w ∧ IsFlattenedWord w) ↔ w = fun _ => 1
  constructor
  · rintro ⟨hw, _⟩
    funext i
    simpa using hw.1 i
  · rintro rfl
    decide +kernel

end

end MetaMathlibExt
