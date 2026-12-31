/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import MathlibExt.Combinatorics.Enumerative.MotzkinHumpPeakHeight
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
public import MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams
public import MathlibExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.TrinomialCoefficient

/-!
# Enumeration of symmetric noncrossing arc diagrams

Proves `WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted.`
`symmetricArcDiagram_enumeration`, establishing the enumeration theorems of
Gil and Lopez (2023), Sections 2 and 4, for simple RNA secondary structures and
arc diagrams of Motzkin type.
-/

@[expose] public section

namespace Domains.Biology.Bioinformatics.SymmetricNoncrossingArcDiagrams

open NoncrossingPartition MetaMathlibExt Cslib.Bioinformatics.RNA.PartitionFunction

section Helpers

private lemma block_eq_iff_mem {n : ℕ} (P : NoncrossingPartition n) (i j : Fin n) :
    P.block i = P.block j ↔ j ∈ P.block i := by
  constructor
  · intro h
    rw [h]
    exact P.mem_block_self j
  · intro hj
    exact P.val.eq_of_mem_parts (P.block_mem_parts i) (P.block_mem_parts j)
      hj (P.mem_block_self j)

private lemma block_symm {n : ℕ} (P : NoncrossingPartition n) {i j : Fin n}
    (h : j ∈ P.block i) : i ∈ P.block j := by
  rw [← block_eq_iff_mem] at h ⊢
  exact h.symm

private lemma block_trans {n : ℕ} (P : NoncrossingPartition n) {i j k : Fin n}
    (hij : j ∈ P.block i) (hjk : k ∈ P.block j) : k ∈ P.block i := by
  rw [← block_eq_iff_mem] at hij hjk ⊢
  exact hij.trans hjk

private lemma noncrossing_mem {n : ℕ} (P : NoncrossingPartition n) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : c ∈ P.block a) (hbd : d ∈ P.block b) (hne : b ∉ P.block a) : False := by
  apply P.property
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_, ?_, ?_⟩
  · exact (block_eq_iff_mem P a c).mpr hac
  · exact (block_eq_iff_mem P b d).mpr hbd
  · intro heq
    apply hne
    rw [NoncrossingPartition.block, heq]
    exact mem_part_self P.val b

private def setoidPartition {n : ℕ} (eqv : Fin n → Fin n → Prop) [DecidableRel eqv]
    (heqv : Equivalence eqv) : NoncrossingPartition.SetPartition n where
  parts := Finset.univ.image fun i => Finset.univ.filter fun j => eqv i j
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨x, rfl⟩
    rcases hB with ⟨y, rfl⟩
    change Disjoint (Finset.univ.filter fun j => eqv x j) (Finset.univ.filter fun j => eqv y j)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [Finset.mem_filter] at hzx hzy
    apply hne
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => heqv.trans hzy.2 (heqv.trans (heqv.symm hzx.2) h),
      fun h => heqv.trans hzx.2 (heqv.trans (heqv.symm hzy.2) h)⟩
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨Finset.univ.filter fun j => eqv x j, ⟨x, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, heqv.refl x⟩⟩
  bot_notMem := by
    intro hbot
    rw [Finset.mem_image] at hbot
    rcases hbot with ⟨x, _, hx⟩
    have hxmem : x ∈ Finset.univ.filter fun j => eqv x j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, heqv.refl x⟩
    change Finset.univ.filter (fun j => eqv x j) = ∅ at hx
    rw [hx] at hxmem
    exact Finset.notMem_empty x hxmem

private lemma setoidPartition_mem_part {n : ℕ} (eqv : Fin n → Fin n → Prop) [DecidableRel eqv]
    (heqv : Equivalence eqv) (i j : Fin n) :
    j ∈ (setoidPartition eqv heqv).part i ↔ eqv i j := by
  have hmemParts : Finset.univ.filter (fun k => eqv i k) ∈ (setoidPartition eqv heqv).parts :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have himem : i ∈ Finset.univ.filter (fun k => eqv i k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, heqv.refl i⟩
  have hpart : (setoidPartition eqv heqv).part i = Finset.univ.filter (fun k => eqv i k) :=
    (setoidPartition eqv heqv).eq_of_mem_parts (part_mem_parts _ i) hmemParts
      ((Finpartition.mem_part_self _).mpr (Finset.mem_univ i)) himem
  rw [hpart, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

private def ncOfRel {n : ℕ} (eqv : Fin n → Fin n → Prop) [DecidableRel eqv]
    (heqv : Equivalence eqv)
    (hnc : ∀ a b c d : Fin n, a < b → b < c → c < d →
      eqv a c → eqv b d → ¬ eqv a b → False) : NoncrossingPartition n :=
  ⟨setoidPartition eqv heqv, by
    rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    have hc : c ∈ (setoidPartition eqv heqv).part a := by
      rw [hac]
      exact (Finpartition.mem_part_self _).mpr (Finset.mem_univ c)
    have hd : d ∈ (setoidPartition eqv heqv).part b := by
      rw [hbd]
      exact (Finpartition.mem_part_self _).mpr (Finset.mem_univ d)
    have habn : b ∉ (setoidPartition eqv heqv).part a := by
      intro hb
      apply hne
      exact (setoidPartition eqv heqv).eq_of_mem_parts (part_mem_parts _ a) (part_mem_parts _ b)
        hb ((Finpartition.mem_part_self _).mpr (Finset.mem_univ b))
    rw [setoidPartition_mem_part] at hc hd habn
    exact hnc a b c d hab hbc hcd hc hd habn⟩

@[simp]
private lemma ncOfRel_mem_block {n : ℕ} (eqv : Fin n → Fin n → Prop) [DecidableRel eqv]
    (heqv : Equivalence eqv)
    (hnc : ∀ a b c d : Fin n, a < b → b < c → c < d →
      eqv a c → eqv b d → ¬ eqv a b → False)
    (i j : Fin n) : j ∈ (ncOfRel eqv heqv hnc).block i ↔ eqv i j :=
  setoidPartition_mem_part eqv heqv i j

private lemma nc_ext_mem {n : ℕ} {P Q : NoncrossingPartition n}
    (h : ∀ i j, j ∈ P.block i ↔ j ∈ Q.block i) : P = Q := by
  apply NoncrossingPartition.ext
  apply Finpartition.ext
  ext B
  have hpart : ∀ i : Fin n, P.block i = Q.block i := fun i => by ext j; exact h i j
  constructor
  · intro hB
    have hne : B.Nonempty := P.val.nonempty_of_mem_parts hB
    rcases hne with ⟨i, hi⟩
    have heq : P.block i = B :=
      P.val.eq_of_mem_parts (P.block_mem_parts i) hB (P.mem_block_self i) hi
    rw [← heq, hpart i]
    exact Q.block_mem_parts i
  · intro hB
    have hne : B.Nonempty := Q.val.nonempty_of_mem_parts hB
    rcases hne with ⟨i, hi⟩
    have heq : Q.block i = B :=
      Q.val.eq_of_mem_parts (Q.block_mem_parts i) hB (Q.mem_block_self i) hi
    rw [← heq, ← hpart i]
    exact P.block_mem_parts i

private lemma card_filter_eq_fintype_card {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : (Finset.univ.filter p).card = Fintype.card {a : α // p a} :=
  (Fintype.card_subtype p).symm

private def discreteNC (n : ℕ) : NoncrossingPartition n :=
  ncOfRel (fun i j => i = j) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun _ _ _ _ hab hbc _ hac _ _ => absurd hac (ne_of_lt (lt_trans hab hbc)))

@[simp]
private lemma discreteNC_mem_block {n : ℕ} (i j : Fin n) :
    j ∈ (discreteNC n).block i ↔ i = j := by
  simp [discreteNC]

private lemma discreteNC_props (n : ℕ) :
    (discreteNC n).IsMatching ∧ (discreteNC n).SeparatesAdjacent ∧
      (discreteNC n).IsSymmetric := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hblk : (discreteNC n).block i = {i} := by
      ext j
      simp [eq_comm]
    rw [hblk]
    simp
  · intro i j hij hj
    rw [discreteNC_mem_block] at hj
    omega
  · intro i j
    simp [Fin.rev_inj]

private lemma block_eq_singleton_of_le_two {n : ℕ} {P : NoncrossingPartition n}
    (hsep : P.SeparatesAdjacent) (hn : n ≤ 2) (i j : Fin n) :
    j ∈ P.block i ↔ j = i := by
  constructor
  · intro hj
    by_contra hne
    have hlt : (i.val < j.val) ∨ (j.val < i.val) := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne).symm
    rcases hlt with hij | hji
    · exact hsep i j (by omega) hj
    · exact hsep j i (by omega) (block_symm P hj)
  · rintro rfl
    exact P.mem_block_self _

private lemma count_le_two {n : ℕ} (p : NoncrossingPartition n → Prop)
    [DecidablePred p]
    (huniq : ∀ Q : NoncrossingPartition n, p Q → Q = discreteNC n)
    (hdisc : p (discreteNC n)) : (Finset.univ.filter p).card = 1 := by
  have hsub : Finset.univ.filter p = {discreteNC n} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq Q, by rintro rfl; exact hdisc⟩
  rw [hsub, Finset.card_singleton]

private def restrictInterval {m : ℕ} (P : NoncrossingPartition m) (start r : ℕ)
    (hlen : start + r ≤ m) : NoncrossingPartition r :=
  ncOfRel (fun i j : Fin r =>
      (⟨start + j.val, by omega⟩ : Fin m) ∈ P.block ⟨start + i.val, by omega⟩)
    ⟨fun i => P.mem_block_self _,
      fun h => block_symm P h,
      fun h1 h2 => block_trans P h1 h2⟩
    (fun a b c d hab hbc hcd hac hbd hab_mem =>
      noncrossing_mem P (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) hac hbd hab_mem)

@[simp]
private lemma restrictInterval_mem_block {m : ℕ} (P : NoncrossingPartition m) (start r : ℕ)
    (hlen : start + r ≤ m) (i j : Fin r) :
    j ∈ (restrictInterval P start r hlen).block i ↔
      (⟨start + j.val, by omega⟩ : Fin m) ∈ P.block ⟨start + i.val, by omega⟩ := by
  simp [restrictInterval]

private lemma restrictInterval_isMatching {m : ℕ} {P : NoncrossingPartition m}
    (hm : P.IsMatching) (start r : ℕ) (hlen : start + r ≤ m) :
    (restrictInterval P start r hlen).IsMatching := by
  intro i
  let f : Fin r ↪ Fin m := ⟨fun j => ⟨start + j.val, by omega⟩, fun a b h => by
    ext; simpa using congrArg Fin.val h⟩
  calc ((restrictInterval P start r hlen).block i).card
      = (((restrictInterval P start r hlen).block i).map f).card := (Finset.card_map f).symm
    _ ≤ (P.block ⟨start + i.val, by omega⟩).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨j, hj, rfl⟩
        exact (restrictInterval_mem_block P start r hlen i j).mp hj
    _ ≤ 2 := hm _

private lemma restrictInterval_separatesAdjacent {m : ℕ} {P : NoncrossingPartition m}
    (hsep : P.SeparatesAdjacent) (start r : ℕ) (hlen : start + r ≤ m) :
    (restrictInterval P start r hlen).SeparatesAdjacent := by
  intro i j hij hj
  rw [restrictInterval_mem_block] at hj
  exact hsep ⟨start + i.val, by omega⟩ ⟨start + j.val, by omega⟩ (by simp; omega) hj

private lemma restrictInterval_isSymmetric {m : ℕ} {P : NoncrossingPartition m}
    (hsym : P.IsSymmetric) (start r : ℕ) (hlen : start + r ≤ m) (hbal : 2 * start + r = m) :
    (restrictInterval P start r hlen).IsSymmetric := by
  intro i j
  rw [restrictInterval_mem_block, restrictInterval_mem_block]
  have hi : (⟨start + i.val, by omega⟩ : Fin m).rev = ⟨start + i.rev.val, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hj : (⟨start + j.val, by omega⟩ : Fin m).rev = ⟨start + j.rev.val, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [← hi, ← hj]
  exact hsym _ _

private lemma fin_rev_lt_rev_iff {n : ℕ} {a b : Fin n} : a.rev < b.rev ↔ b < a := by
  simp only [Fin.lt_def, Fin.val_rev]
  omega

private def revNC {n : ℕ} (P : NoncrossingPartition n) : NoncrossingPartition n :=
  ncOfRel (fun i j => j.rev ∈ P.block i.rev)
    ⟨fun i => P.mem_block_self i.rev,
      fun h => block_symm P h,
      fun h1 h2 => block_trans P h1 h2⟩
    (fun _a _b _c _d _hab _hbc _hcd hac hbd hab_mem =>
      noncrossing_mem P (fin_rev_lt_rev_iff.mpr _hcd) (fin_rev_lt_rev_iff.mpr _hbc)
        (fin_rev_lt_rev_iff.mpr _hab) (block_symm P hbd) (block_symm P hac)
        (fun hcd' => hab_mem
          (block_trans P hac (block_trans P (block_symm P hcd') (block_symm P hbd)))))

@[simp]
private lemma revNC_mem_block {n : ℕ} (P : NoncrossingPartition n) (i j : Fin n) :
    j ∈ (revNC P).block i ↔ j.rev ∈ P.block i.rev := by
  simp [revNC]

private lemma revNC_isMatching {n : ℕ} {P : NoncrossingPartition n} (hm : P.IsMatching) :
    (revNC P).IsMatching := by
  intro i
  let f : Fin n ↪ Fin n := ⟨Fin.rev, Fin.rev_injective⟩
  calc ((revNC P).block i).card
      = (((revNC P).block i).map f).card := (Finset.card_map f).symm
    _ ≤ (P.block i.rev).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨j, hj, rfl⟩
        exact (revNC_mem_block P i j).mp hj
    _ ≤ 2 := hm i.rev

private lemma revNC_separatesAdjacent {n : ℕ} {P : NoncrossingPartition n}
    (hsep : P.SeparatesAdjacent) : (revNC P).SeparatesAdjacent := by
  intro i j hij hj
  rw [revNC_mem_block] at hj
  exact hsep j.rev i.rev (by simp [Fin.val_rev]; omega) (block_symm P hj)

private lemma revNC_revNC {n : ℕ} (P : NoncrossingPartition n) : revNC (revNC P) = P := by
  apply nc_ext_mem
  intro i j
  simp

private lemma isSymmetric_iff_revNC {n : ℕ} (P : NoncrossingPartition n) :
    P.IsSymmetric ↔ revNC P = P := by
  constructor
  · intro h
    apply nc_ext_mem
    intro i j
    rw [revNC_mem_block]
    exact (h i j).symm
  · intro h i j
    have := congrArg (fun Q => j ∈ Q.block i) h
    simpa [revNC_mem_block] using this.symm

private def blockRel {n : ℕ} (P : NoncrossingPartition n) (i j : Fin n) : Prop :=
  j ∈ P.block i

private instance {n : ℕ} (P : NoncrossingPartition n) : DecidableRel (blockRel P) :=
  fun i j => by unfold blockRel; infer_instance

private lemma blockRel_equivalence {n : ℕ} (P : NoncrossingPartition n) :
    Equivalence (blockRel P) :=
  ⟨fun i => P.mem_block_self i, fun h => block_symm P h, fun h1 h2 => block_trans P h1 h2⟩

private def sumRel {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | Sum.inl x, Sum.inl y => r x y
  | Sum.inr x, Sum.inr y => s x y
  | _, _ => False

private instance {α β : Type*} (r : α → α → Prop) (s : β → β → Prop)
    [DecidableRel r] [DecidableRel s] : DecidableRel (sumRel r s) := fun x y => by
  cases x <;> cases y <;> simp only [sumRel] <;> infer_instance

private lemma sumRel_equivalence {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hr : Equivalence r) (hs : Equivalence s) : Equivalence (sumRel r s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | x) <;> [exact hr.refl x; exact hs.refl x]
  · rintro (x | x) (y | y) h
    · exact hr.symm h
    · exact False.elim h
    · exact False.elim h
    · exact hs.symm h
  · rintro (x | x) (y | y) (z | z) h1 h2
    · exact hr.trans h1 h2
    · exact False.elim h2
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h1
    · exact False.elim h2
    · exact hs.trans h1 h2

private lemma comap_equivalence {α β : Type*} (f : α → β) {r : β → β → Prop}
    (hr : Equivalence r) : Equivalence (fun x y => r (f x) (f y)) :=
  ⟨fun x => hr.refl (f x), fun h => hr.symm h, fun h1 h2 => hr.trans h1 h2⟩

private lemma unit_equivalence : Equivalence (fun _ _ : Unit => True) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

end Helpers

section Clause1

private noncomputable def involutionOf {n : ℕ} (P : NoncrossingPartition n) (i : Fin n) : Fin n :=
  if h : ∃ j : Fin n, j ≠ i ∧ j ∈ P.block i then Classical.choose h else i

private lemma involutionOf_spec {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) (i : Fin n) :
    P.block i = {i, involutionOf P i} := by
  unfold involutionOf
  split_ifs with h
  · have hne := (Classical.choose_spec h).1
    have hmem := (Classical.choose_spec h).2
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact P.mem_block_self _
      · exact hmem
    · rw [Finset.card_pair hne.symm]
      exact hm i
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxi : x = i := by
        by_contra hne
        exact h ⟨x, hne, hx⟩
      rw [hxi]
      simp
    · have hsub : ({i, i} : Finset (Fin n)) = {i} := by ext x; simp
      rw [hsub, Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨i, P.mem_block_self i⟩

private lemma involutionOf_mem_block {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) (i : Fin n) : involutionOf P i ∈ P.block i := by
  rw [involutionOf_spec hm i]
  simp

private lemma involutionOf_involution {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) (i : Fin n) : involutionOf P (involutionOf P i) = i := by
  have hmem : i ∈ P.block (involutionOf P i) := block_symm P (involutionOf_mem_block hm i)
  rw [involutionOf_spec hm (involutionOf P i)] at hmem
  rw [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hi | heq
  · rw [← hi]; exact hi.symm
  · exact heq.symm

private lemma involutionOf_crossingDiagrams {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) (hsep : P.SeparatesAdjacent) :
    involutionOf P ∈ ArcDiagram.crossingDiagrams n := by
  rw [ArcDiagram.crossingDiagrams, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => involutionOf_involution hm i, fun i hbad => ?_⟩
  exact hsep i (involutionOf P i) hbad (involutionOf_mem_block hm i)

private lemma involutionOf_avoids_3412 {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) :
    ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      involutionOf P c < involutionOf P d ∧
      involutionOf P d < involutionOf P a ∧
      involutionOf P a < involutionOf P b := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hcd', hda', hab'⟩
  by_cases hdc : involutionOf P d < c
  · have hc_mem : c ∈ P.block (involutionOf P c) := block_symm P (involutionOf_mem_block hm c)
    have hd_mem : d ∈ P.block (involutionOf P d) := block_symm P (involutionOf_mem_block hm d)
    apply noncrossing_mem P hcd' hdc hcd hc_mem hd_mem
    rw [involutionOf_spec hm (involutionOf P c), involutionOf_involution hm c]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact ne_of_lt hcd' h.symm
    · exact ne_of_lt hdc h
  · have hca' : c < involutionOf P a := lt_of_le_of_lt (not_lt.mp hdc) hda'
    apply noncrossing_mem P hab (lt_trans hbc hca') hab'
      (involutionOf_mem_block hm a) (involutionOf_mem_block hm b)
    rw [involutionOf_spec hm a]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact ne_of_lt hab h.symm
    · exact ne_of_lt (lt_trans hbc hca') h

private lemma involutionOf_isSymmetric {n : ℕ} {P : NoncrossingPartition n}
    (hm : P.IsMatching) (hsep : P.SeparatesAdjacent) :
    P.IsSymmetric ↔ involutionOf P ∈ ArcDiagram.symmetricCrossingDiagrams n := by
  rw [ArcDiagram.symmetricCrossingDiagrams, Finset.mem_filter]
  refine ⟨fun hsym => ⟨involutionOf_crossingDiagrams hm hsep, fun i => ?_⟩,
    fun ⟨_, hrev⟩ i j => ?_⟩
  · have hmem : (involutionOf P i.rev).rev ∈ P.block i := by
      rw [hsym i (involutionOf P i.rev).rev, Fin.rev_rev]
      exact involutionOf_mem_block hm i.rev
    rw [involutionOf_spec hm i, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have hi : involutionOf P i.rev = i.rev := Fin.rev_injective (by simpa using h1)
      have hmem2 : (involutionOf P i).rev ∈ P.block i.rev :=
        (hsym i (involutionOf P i)).mp (involutionOf_mem_block hm i)
      rw [involutionOf_spec hm i.rev, hi, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h
      · have hsi : involutionOf P i = i := Fin.rev_injective h
        rw [h1, hsi]
      · have hsi : involutionOf P i = i := Fin.rev_injective h
        rw [h1, hsi]
    · exact h2
  · have hi : involutionOf P i.rev = (involutionOf P i).rev := by
      have := hrev i.rev
      simpa [Fin.rev_rev] using this.symm
    rw [involutionOf_spec hm i, involutionOf_spec hm i.rev, hi]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.rev_inj]

private def ncOfInvolution {n : ℕ} (σ : Fin n → Fin n)
    (hmem : σ ∈ ArcDiagram.crossingDiagrams n)
    (hav : ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      σ c < σ d ∧ σ d < σ a ∧ σ a < σ b) :
    {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent} := by
  have hcross := (Finset.mem_filter.mp hmem).2
  have hinv : ∀ i, σ (σ i) = i := hcross.1
  have hadj : ∀ i, (σ i : ℕ) ≠ i + 1 := hcross.2
  have heqv : Equivalence (fun i j => j = i ∨ j = σ i) := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro i j (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hinv i).symm
    · rintro i j k (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hinv i)
  let P : NoncrossingPartition n :=
    ncOfRel (fun i j => j = i ∨ j = σ i) heqv (fun a b c d hab hbc hcd hac hbd _ => by
      have hca : c = σ a := hac.resolve_left (ne_of_gt (lt_trans hab hbc))
      have hdb : d = σ b := hbd.resolve_left (ne_of_gt (lt_trans hbc hcd))
      apply hav
      refine ⟨a, b, c, d, hab, hbc, hcd, ?_, ?_, ?_⟩
      · rw [hca, hinv a, hdb, hinv b]; exact hab
      · rw [hdb, hinv b, ← hca]; exact hbc
      · rw [← hca, ← hdb]; exact hcd)
  refine ⟨P, ?_, ?_⟩
  · intro i
    have hblk : P.block i = {i, σ i} := by
      ext j
      simp [P]
    rw [hblk]
    exact Finset.card_le_two
  · intro i j hij hj
    simp only [P, ncOfRel_mem_block] at hj
    rcases hj with rfl | rfl
    · omega
    · exact hadj i hij

@[simp]
private lemma ncOfInvolution_mem_block {n : ℕ} (σ : Fin n → Fin n)
    (hmem : σ ∈ ArcDiagram.crossingDiagrams n)
    (hav : ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      σ c < σ d ∧ σ d < σ a ∧ σ a < σ b) (i j : Fin n) :
    j ∈ (ncOfInvolution σ hmem hav).1.block i ↔ j = i ∨ j = σ i := by
  simp [ncOfInvolution]

private noncomputable def clause1Equiv (n : ℕ) :
    {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent} ≃
      {σ : Fin n → Fin n // σ ∈ ArcDiagram.crossingDiagrams n ∧
        ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
          σ c < σ d ∧ σ d < σ a ∧ σ a < σ b} where
  toFun P := ⟨involutionOf P.1, involutionOf_crossingDiagrams P.2.1 P.2.2,
    involutionOf_avoids_3412 P.2.1⟩
  invFun σ := ncOfInvolution σ.1 σ.2.1 σ.2.2
  left_inv P := by
    apply Subtype.ext
    apply nc_ext_mem
    intro i j
    dsimp
    rw [ncOfInvolution_mem_block, involutionOf_spec P.2.1 i, Finset.mem_insert,
      Finset.mem_singleton]
  right_inv σ := by
    apply Subtype.ext
    ext i
    dsimp
    set P := (ncOfInvolution σ.1 σ.2.1 σ.2.2).1
    have hspec := involutionOf_spec (ncOfInvolution σ.1 σ.2.1 σ.2.2).2.1 i
    have hblk : P.block i = {i, σ.1 i} := by
      ext j
      simp [P]
    have heq : ({i, involutionOf P i} : Finset (Fin n)) = {i, σ.1 i} := by
      rw [← hspec, hblk]
    by_cases hsi : σ.1 i = i
    · have hin : involutionOf P i ∈ ({i, σ.1 i} : Finset (Fin n)) := by
        rw [← heq]; simp
      simp only [hsi, Finset.mem_insert, Finset.mem_singleton, or_self] at hin
      change (involutionOf P i).val = (σ.1 i).val
      rw [hin, hsi]
    · have hne : involutionOf P i ≠ i := by
        intro h0
        have hin : σ.1 i ∈ ({i, involutionOf P i} : Finset (Fin n)) := by
          rw [heq]; simp
        simp only [h0, Finset.mem_insert, Finset.mem_singleton, or_self] at hin
        exact hsi hin
      have hin : involutionOf P i ∈ ({i, σ.1 i} : Finset (Fin n)) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      change (involutionOf P i).val = (σ.1 i).val
      rw [hin.resolve_left hne]

end Clause1

section Clause2

private abbrev SS (n : ℕ) := {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent}

private lemma secondaryStructureCount_eq_card (n : ℕ) :
    secondaryStructureCount n = Fintype.card (SS n) :=
  card_filter_eq_fintype_card _

private def ssZeroRel {n : ℕ} (Q : SS n) (i j : Fin (n + 1)) : Prop :=
  (i.val = 0 ∧ j.val = 0) ∨ ∃ hi : 0 < i.val, ∃ hj : 0 < j.val,
    (⟨j.val - 1, by omega⟩ : Fin n) ∈ Q.1.block ⟨i.val - 1, by omega⟩

private instance {n : ℕ} (Q : SS n) : DecidableRel (ssZeroRel Q) :=
  fun i j => by unfold ssZeroRel; infer_instance

private def ssZeroNC {n : ℕ} (Q : SS n) : NoncrossingPartition (n + 1) :=
  ncOfRel (ssZeroRel Q) (by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · by_cases hi : i.val = 0
      · exact Or.inl ⟨hi, hi⟩
      · exact Or.inr ⟨Nat.pos_of_ne_zero hi, Nat.pos_of_ne_zero hi, Q.1.mem_block_self _⟩
    · rintro i j (⟨hi, hj⟩ | ⟨hi, hj, hmem⟩)
      · exact Or.inl ⟨hj, hi⟩
      · exact Or.inr ⟨hj, hi, block_symm Q.1 hmem⟩
    · rintro i j k (⟨hi, hj⟩ | ⟨hi, hj, hij⟩) (⟨hj', hk'⟩ | ⟨hj', hk', hjk⟩)
      · exact Or.inl ⟨hi, hk'⟩
      · omega
      · omega
      · exact Or.inr ⟨hi, hk', block_trans Q.1 hij hjk⟩)
    (fun a b c d hab hbc hcd hac hbd hab_mem => by
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have hcd' : c.val < d.val := hcd
      rcases hac with ⟨_, hc0⟩ | ⟨ha, hc, hac'⟩
      · omega
      · have hb : 0 < b.val := by omega
        have hd : 0 < d.val := by omega
        rcases hbd with ⟨hb0, _⟩ | ⟨_, _, hbd'⟩
        · omega
        · exact noncrossing_mem Q.1 (Fin.mk_lt_mk.mpr (by omega))
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
            (fun hbad => hab_mem (Or.inr ⟨ha, hb, hbad⟩)))

private def ssZeroSingleton {n : ℕ} (Q : SS n) : SS (n + 1) := by
  refine ⟨ssZeroNC Q, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0
    · have hblk : (ssZeroNC Q).block i = {i} := by
        ext j
        simp only [ssZeroNC, ncOfRel_mem_block, ssZeroRel, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hj0⟩ | ⟨h0, _⟩)
          · ext; omega
          · omega
        · rintro rfl
          exact Or.inl ⟨hi, hi⟩
      rw [hblk]; simp
    · let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      calc ((ssZeroNC Q).block i).card
          ≤ ((Q.1.block ⟨i.val - 1, by omega⟩).map emb).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [ssZeroNC, ncOfRel_mem_block, ssZeroRel] at hj
            rcases hj with ⟨hi0, _⟩ | ⟨_, hj0, hmem⟩
            · exact absurd hi0 hi
            · rw [Finset.mem_map]
              refine ⟨⟨j.val - 1, by omega⟩, hmem, Fin.ext ?_⟩
              change (j.val - 1) + 1 = j.val
              omega
        _ = (Q.1.block ⟨i.val - 1, by omega⟩).card := Finset.card_map _
        _ ≤ 2 := Q.2.1 _
  · intro i j hij hj
    simp only [ssZeroNC, ncOfRel_mem_block, ssZeroRel] at hj
    rcases hj with ⟨_, hj0⟩ | ⟨_, _, hmem⟩
    · omega
    · exact Q.2.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega) hmem

@[simp]
private lemma ssZeroSingleton_mem_block {n : ℕ} (Q : SS n) (i j : Fin (n + 1)) :
    j ∈ (ssZeroSingleton Q).1.block i ↔ ssZeroRel Q i j := by
  simp only [ssZeroSingleton, ssZeroNC, ncOfRel_mem_block]

private def ssPairRel {n : ℕ} (k : {k : Fin n // 1 ≤ k.val})
    (L : SS k.1.val) (R : SS (n - 1 - k.1.val)) (i j : Fin (n + 1)) : Prop :=
  ((i.val = 0 ∨ i.val = k.1.val + 1) ∧ (j.val = 0 ∨ j.val = k.1.val + 1)) ∨
  (∃ hi : 1 ≤ i.val ∧ i.val ≤ k.1.val, ∃ hj : 1 ≤ j.val ∧ j.val ≤ k.1.val,
    (⟨j.val - 1, by omega⟩ : Fin k.1.val) ∈ L.1.block ⟨i.val - 1, by omega⟩) ∨
  (∃ hi : k.1.val + 2 ≤ i.val, ∃ hj : k.1.val + 2 ≤ j.val,
    (⟨j.val - (k.1.val + 2), by omega⟩ : Fin (n - 1 - k.1.val)) ∈
      R.1.block ⟨i.val - (k.1.val + 2), by omega⟩)

private instance {n : ℕ} (k : {k : Fin n // 1 ≤ k.val})
    (L : SS k.1.val) (R : SS (n - 1 - k.1.val)) : DecidableRel (ssPairRel k L R) :=
  fun i j => by unfold ssPairRel; infer_instance

private def ssPairNC {n : ℕ} (k : {k : Fin n // 1 ≤ k.val})
    (L : SS k.1.val) (R : SS (n - 1 - k.1.val)) : NoncrossingPartition (n + 1) :=
  ncOfRel (ssPairRel k L R) (by
    have hk_lt : k.1.val < n := k.1.isLt
    have hk_ge : 1 ≤ k.1.val := k.2
    let pval : ℕ := k.1.val + 1
    refine ⟨fun i => ?_, ?_, ?_⟩
    · by_cases hi0 : i.val = 0 ∨ i.val = pval
      · exact Or.inl ⟨hi0, hi0⟩
      · by_cases hik : i.val ≤ k.1.val
        · exact Or.inr (Or.inl
            ⟨⟨by omega, hik⟩, ⟨by omega, hik⟩, L.1.mem_block_self _⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, R.1.mem_block_self _⟩)
    · rintro i j (⟨hi, hj⟩ | ⟨hi, hj, hmem⟩ | ⟨hi, hj, hmem⟩)
      · exact Or.inl ⟨hj, hi⟩
      · exact Or.inr (Or.inl ⟨hj, hi, block_symm L.1 hmem⟩)
      · exact Or.inr (Or.inr ⟨hj, hi, block_symm R.1 hmem⟩)
    · rintro i j m (⟨hi, hj⟩ | ⟨hi, hj, hij⟩ | ⟨hi, hj, hij⟩)
        (⟨hj', hm'⟩ | ⟨hj', hm', hjm⟩ | ⟨hj', hm', hjm⟩)
      · exact Or.inl ⟨hi, hm'⟩
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨hi, hm', block_trans L.1 hij hjm⟩)
      · omega
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨hi, hm', block_trans R.1 hij hjm⟩))
    (fun a b c d hab hbc hcd hac hbd hab_mem => by
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have hcd' : c.val < d.val := hcd
      rcases hac with ⟨ha0, hc0⟩ | ⟨ha, hc, hac'⟩ | ⟨ha, hc, hac'⟩
      · rcases hbd with ⟨hb0, hd0⟩ | ⟨hb, hd, _⟩ | ⟨hb, hd, _⟩ <;> omega
      · rcases hbd with ⟨hb0, _⟩ | ⟨hb, hd, hbd'⟩ | ⟨hb, _⟩
        · omega
        · exact noncrossing_mem L.1 (Fin.mk_lt_mk.mpr (by omega))
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
            (fun hbad => hab_mem (Or.inr (Or.inl ⟨ha, hb, hbad⟩)))
        · omega
      · rcases hbd with ⟨hb0, _⟩ | ⟨hb, _⟩ | ⟨hb, hd, hbd'⟩
        · omega
        · omega
        · exact noncrossing_mem R.1 (Fin.mk_lt_mk.mpr (by omega))
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
            (fun hbad => hab_mem (Or.inr (Or.inr ⟨ha, hb, hbad⟩))))

private def ssPair {n : ℕ} (k : {k : Fin n // 1 ≤ k.val})
    (L : SS k.1.val) (R : SS (n - 1 - k.1.val)) : SS (n + 1) := by
  have hk_lt : k.1.val < n := k.1.isLt
  have hk_ge : 1 ≤ k.1.val := k.2
  let pval : ℕ := k.1.val + 1
  refine ⟨ssPairNC k L R, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0 ∨ i.val = pval
    · calc ((ssPairNC k L R).block i).card
          ≤ ({⟨0, by omega⟩, ⟨pval, by omega⟩} : Finset (Fin (n + 1))).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [ssPairNC, ncOfRel_mem_block, ssPairRel] at hj
            rcases hj with ⟨_, hj0⟩ | ⟨hi', _⟩ | ⟨hi', _⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              rcases hj0 with h0 | hjp
              · left; exact h0
              · right; exact hjp
            · omega
            · omega
        _ ≤ 2 := Finset.card_le_two
    · by_cases hik : i.val ≤ k.1.val
      · let emb : Fin k.1.val ↪ Fin (n + 1) :=
          ⟨fun j => ⟨j.val + 1, by omega⟩,
            fun a b h => by ext; simpa using congrArg Fin.val h⟩
        calc ((ssPairNC k L R).block i).card
            ≤ ((L.1.block ⟨i.val - 1, by omega⟩).map emb).card := by
              apply Finset.card_le_card
              intro j hj
              simp only [ssPairNC, ncOfRel_mem_block, ssPairRel] at hj
              rcases hj with ⟨hi0, _⟩ | ⟨_, hj', hmem⟩ | ⟨hi', _⟩
              · exact absurd hi0 hi
              · rw [Finset.mem_map]
                refine ⟨⟨j.val - 1, by omega⟩, hmem, Fin.ext ?_⟩
                change (j.val - 1) + 1 = j.val
                omega
              · omega
          _ = (L.1.block ⟨i.val - 1, by omega⟩).card := Finset.card_map _
          _ ≤ 2 := L.2.1 _
      · let emb : Fin (n - 1 - k.1.val) ↪ Fin (n + 1) :=
          ⟨fun j => ⟨j.val + (k.1.val + 2), by omega⟩,
            fun a b h => by ext; simpa using congrArg Fin.val h⟩
        calc ((ssPairNC k L R).block i).card
            ≤ ((R.1.block ⟨i.val - (k.1.val + 2), by omega⟩).map emb).card := by
              apply Finset.card_le_card
              intro j hj
              simp only [ssPairNC, ncOfRel_mem_block, ssPairRel] at hj
              rcases hj with ⟨hi0, _⟩ | ⟨hi', _⟩ | ⟨_, hj', hmem⟩
              · exact absurd hi0 hi
              · omega
              · rw [Finset.mem_map]
                refine ⟨⟨j.val - (k.1.val + 2), by omega⟩, hmem, Fin.ext ?_⟩
                change (j.val - (k.1.val + 2)) + (k.1.val + 2) = j.val
                omega
          _ = (R.1.block ⟨i.val - (k.1.val + 2), by omega⟩).card := Finset.card_map _
          _ ≤ 2 := R.2.1 _
  · intro i j hij hj
    simp only [ssPairNC, ncOfRel_mem_block, ssPairRel] at hj
    rcases hj with ⟨hi0, hj0⟩ | ⟨hi', hj', hmem⟩ | ⟨hi', hj', hmem⟩
    · omega
    · exact L.2.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega) hmem
    · exact R.2.2 ⟨i.val - (k.1.val + 2), by omega⟩ ⟨j.val - (k.1.val + 2), by omega⟩
        (by simp; omega) hmem

@[simp]
private lemma ssPair_mem_block {n : ℕ} (k : {k : Fin n // 1 ≤ k.val})
    (L : SS k.1.val) (R : SS (n - 1 - k.1.val)) (i j : Fin (n + 1)) :
    j ∈ (ssPair k L R).1.block i ↔ ssPairRel k L R i j := by
  simp only [ssPair, ssPairNC, ncOfRel_mem_block]

private lemma sigma_ss_ext {n : ℕ} {k₁ k₂ : {k : Fin n // 1 ≤ k.val}}
    (hk : k₁ = k₂) {L₁ : SS k₁.1.val} {R₁ : SS (n - 1 - k₁.1.val)}
    {L₂ : SS k₂.1.val} {R₂ : SS (n - 1 - k₂.1.val)}
    (hL : ∀ i j : Fin k₁.1.val,
      j ∈ L₁.1.block i ↔ ⟨j.val, by rw [← hk]; exact j.isLt⟩ ∈
        L₂.1.block ⟨i.val, by rw [← hk]; exact i.isLt⟩)
    (hR : ∀ i j : Fin (n - 1 - k₁.1.val),
      j ∈ R₁.1.block i ↔ ⟨j.val, by rw [← hk]; exact j.isLt⟩ ∈
        R₂.1.block ⟨i.val, by rw [← hk]; exact i.isLt⟩) :
    (⟨k₁, (L₁, R₁)⟩ : Σ k : {k : Fin n // 1 ≤ k.val},
        SS k.1.val × SS (n - 1 - k.1.val)) =
      ⟨k₂, (L₂, R₂)⟩ := by
  subst hk
  congr 1
  ext1 <;> apply Subtype.ext <;> apply nc_ext_mem <;> intro i j
  · exact hL i j
  · exact hR i j

private noncomputable def ssStepEquiv (n : ℕ) :
    SS (n + 1) ≃ SS n ⊕ Σ k : {k : Fin n // 1 ≤ k.val},
      SS k.1.val × SS (n - 1 - k.1.val) where
  toFun P :=
    let p := involutionOf P.1 0
    if hp0 : p = 0 then
      Sum.inl ⟨restrictInterval P.1 1 n (by omega),
        restrictInterval_isMatching P.2.1 1 n (by omega),
        restrictInterval_separatesAdjacent P.2.2 1 n (by omega)⟩
    else
      have hp_ne1 : p.val ≠ 1 := fun h1 =>
        P.2.2 0 p (by simp [h1]) (involutionOf_mem_block P.2.1 0)
      have hplt : p.val < n + 1 := p.isLt
      have hp_ge2 : 2 ≤ p.val := by
        have := Fin.val_ne_of_ne hp0
        simp only [Fin.val_zero] at this
        omega
      let k : {k : Fin n // 1 ≤ k.val} := ⟨⟨p.val - 1, by omega⟩, by dsimp; omega⟩
      Sum.inr ⟨k,
        (⟨restrictInterval P.1 1 k.1.val (by omega),
            restrictInterval_isMatching P.2.1 1 k.1.val (by omega),
            restrictInterval_separatesAdjacent P.2.2 1 k.1.val (by omega)⟩,
         ⟨restrictInterval P.1 (k.1.val + 2) (n - 1 - k.1.val) (by omega),
            restrictInterval_isMatching P.2.1 (k.1.val + 2) (n - 1 - k.1.val) (by omega),
            restrictInterval_separatesAdjacent P.2.2 (k.1.val + 2)
              (n - 1 - k.1.val) (by omega)⟩)⟩
  invFun
    | Sum.inl Q => ssZeroSingleton Q
    | Sum.inr ⟨k, L, R⟩ => ssPair k L R
  left_inv P := by
    dsimp only
    split_ifs with hp0
    · apply Subtype.ext
      apply nc_ext_mem
      intro i j
      rw [ssZeroSingleton_mem_block]
      simp only [ssZeroRel, restrictInterval_mem_block]
      have h0blk : P.1.block 0 = {0} := by
        rw [involutionOf_spec P.2.1 0, hp0]
        ext; simp
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · have hi : i = 0 := Fin.ext (by simp [hi0])
        have hj : j = 0 := Fin.ext (by simp [hj0])
        subst hi; subst hj
        simp [P.1.mem_block_self]
      · have hi : i = 0 := Fin.ext (by simp [hi0])
        subst hi
        constructor
        · rintro (⟨_, _⟩ | ⟨h0, _⟩)
          · contradiction
          · exact absurd h0 (by simp)
        · intro hj
          rw [h0blk, Finset.mem_singleton] at hj
          exact absurd hj (Fin.ne_of_val_ne (by simp [hj0]))
      · have hj : j = 0 := Fin.ext (by simp [hj0])
        subst hj
        constructor
        · rintro (⟨_, _⟩ | ⟨_, h0⟩)
          · contradiction
          · exact absurd h0 (by simp)
        · intro hj
          have h0i := block_symm P.1 hj
          rw [h0blk, Finset.mem_singleton] at h0i
          exact absurd h0i (Fin.ne_of_val_ne (by simp [hi0]))
      · have hi_eq : (⟨1 + (i.val - 1), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp; omega)
        have hj_eq : (⟨1 + (j.val - 1), by omega⟩ : Fin (n + 1)) = j :=
              Fin.ext (by simp; omega)
        constructor
        · rintro (⟨_, _⟩ | ⟨_, _, h⟩)
          · omega
          · rwa [hi_eq, hj_eq] at h
        · intro hj
          right
          refine ⟨by omega, by omega, ?_⟩
          rwa [hi_eq, hj_eq]
    · set p := involutionOf P.1 0
      have hp_ne1 : p.val ≠ 1 := fun h1 =>
        P.2.2 0 p (by simp [h1]) (involutionOf_mem_block P.2.1 0)
      have hplt : p.val < n + 1 := p.isLt
      have hp_ge2 : 2 ≤ p.val := by
        have := Fin.val_ne_of_ne hp0
        simp only [Fin.val_zero] at this
        omega
      have hp_mem : p ∈ P.1.block 0 := involutionOf_mem_block P.2.1 0
      have h0blk : P.1.block 0 = {0, p} := involutionOf_spec P.2.1 0
      have hpblk : P.1.block p = {0, p} := by
        rw [(block_eq_iff_mem P.1 0 p).mpr hp_mem] at h0blk
        exact h0blk
      apply Subtype.ext
      apply nc_ext_mem
      intro i j
      rw [ssPair_mem_block]
      simp only [ssPairRel, restrictInterval_mem_block]
      have hk_val : p.val - 1 + 1 = p.val := by omega
      have hcross_sep : ∀ u v : Fin (n + 1),
          1 ≤ u.val → u.val < p.val → p.val < v.val → v ∈ P.1.block u → False := by
        intro u v hu1 hup hpv huv
        have hu0_lt : (0 : Fin (n + 1)) < u := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
        apply noncrossing_mem P.1 hu0_lt (Fin.mk_lt_mk.mpr hup) (Fin.mk_lt_mk.mpr hpv) hp_mem huv
        intro hu0
        rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hu0
        rcases hu0 with hu | hu
        · exact absurd (congrArg Fin.val hu)
            (by change u.val ≠ (0 : Fin (n + 1)).val; simp; omega)
        · exact absurd (congrArg Fin.val hu) (by change u.val ≠ p.val; omega)
      constructor
      · rintro (⟨hi0, hj0⟩ | ⟨hi, hj, hmem⟩ | ⟨hi, hj, hmem⟩)
        · have hi' : i = 0 ∨ i = p := by
            rcases hi0 with h | h
            · left; exact Fin.ext (by simp [h])
            · right; exact Fin.ext (by rw [h]; exact hk_val)
          have hj' : j = 0 ∨ j = p := by
            rcases hj0 with h | h
            · left; exact Fin.ext (by simp [h])
            · right; exact Fin.ext (by rw [h]; exact hk_val)
          rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
          · exact P.1.mem_block_self 0
          · exact hp_mem
          · exact block_symm P.1 hp_mem
          · exact P.1.mem_block_self p
        · have hi_eq : (⟨1 + (i.val - 1), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp; omega)
          have hj_eq : (⟨1 + (j.val - 1), by omega⟩ : Fin (n + 1)) = j :=
              Fin.ext (by simp; omega)
          rwa [hi_eq, hj_eq] at hmem
        · have hi_eq :
            (⟨p.val - 1 + 2 + (i.val - (p.val - 1 + 2)), by omega⟩ : Fin (n + 1)) = i :=
            Fin.ext (by simp; omega)
          have hj_eq :
            (⟨p.val - 1 + 2 + (j.val - (p.val - 1 + 2)), by omega⟩ : Fin (n + 1)) = j :=
            Fin.ext (by simp; omega)
          rwa [hi_eq, hj_eq] at hmem
      · intro hj
        by_cases hi0 : i.val = 0 ∨ i.val = p.val
        · have him : i ∈ P.1.block 0 := by
            rcases hi0 with h | h
            · have hi_eq : i = 0 := Fin.ext (by simpa [Fin.val_zero] using h)
              rw [hi_eq]; exact P.1.mem_block_self 0
            · have hi_eq : i = p := Fin.ext h
              rw [hi_eq]; exact hp_mem
          have hj0 : j ∈ P.1.block 0 := block_trans P.1 him hj
          rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hj0
          left
          refine ⟨by rcases hi0 with h | h <;> [left; right] <;> omega, ?_⟩
          rcases hj0 with rfl | rfl
          · left; exact Fin.val_zero _
          · right; exact hk_val.symm
        · have hj0_not : ¬ (j.val = 0 ∨ j.val = p.val) := by
            rintro (hj0 | hjp)
            · have hij : i ∈ P.1.block 0 := by
                have hj_eq : j = 0 := Fin.ext (by simpa [Fin.val_zero] using hj0)
                subst hj_eq; exact block_symm P.1 hj
              rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hij
              rcases hij with rfl | rfl <;> simp at hi0
            · have hij : i ∈ P.1.block p := by
                have hj_eq : j = p := Fin.ext hjp
                subst hj_eq; exact block_symm P.1 hj
              rw [hpblk, Finset.mem_insert, Finset.mem_singleton] at hij
              rcases hij with rfl | rfl <;> simp at hi0
          by_cases hip : i.val < p.val
          · have hjp : j.val < p.val := by
              by_contra hge
              exact hcross_sep i j (by omega) hip (by omega) hj
            right; left
            refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
            have hi_eq : (⟨1 + (i.val - 1), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp; omega)
            have hj_eq : (⟨1 + (j.val - 1), by omega⟩ : Fin (n + 1)) = j :=
              Fin.ext (by simp; omega)
            rwa [hi_eq, hj_eq]
          · have hjp : p.val < j.val := by
              by_contra hle
              exact hcross_sep j i (by omega) (by omega) (by omega) (block_symm P.1 hj)
            right; right
            refine ⟨by omega, by omega, ?_⟩
            have hi_eq :
                (⟨p.val - 1 + 2 + (i.val - (p.val - 1 + 2)), by omega⟩ : Fin (n + 1)) = i :=
              Fin.ext (by simp; omega)
            have hj_eq :
                (⟨p.val - 1 + 2 + (j.val - (p.val - 1 + 2)), by omega⟩ : Fin (n + 1)) = j :=
              Fin.ext (by simp; omega)
            rwa [hi_eq, hj_eq]
  right_inv
    | Sum.inl Q => by
      dsimp only
      have h0 : involutionOf (ssZeroSingleton Q).1 0 = 0 := by
        have hmem := involutionOf_mem_block (ssZeroSingleton Q).2.1 0
        rw [ssZeroSingleton_mem_block, ssZeroRel] at hmem
        rcases hmem with ⟨_, hj0⟩ | ⟨h0, _⟩
        · exact Fin.ext (by simpa [Fin.val_zero] using hj0)
        · simp at h0
      simp only [h0, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      apply nc_ext_mem
      intro i j
      rw [restrictInterval_mem_block, ssZeroSingleton_mem_block, ssZeroRel]
      have hi := i.isLt
      have hj := j.isLt
      have hi_eq : (⟨(⟨1 + i.val, by omega⟩ : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
          i :=
        Fin.ext (by simp)
      have hj_eq : (⟨(⟨1 + j.val, by omega⟩ : Fin (n + 1)).val - 1, by omega⟩ : Fin n) =
          j :=
        Fin.ext (by simp)
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, _, h⟩)
        · simp at h1
        · rwa [hi_eq, hj_eq] at h
      · intro h
        right
        refine ⟨by simp, by simp, ?_⟩
        rwa [hi_eq, hj_eq]
    | Sum.inr ⟨k, L, R⟩ => by
      dsimp only
      have hk_lt := k.1.isLt
      have hk_ge := k.2
      let p : Fin (n + 1) := ⟨k.1.val + 1, by omega⟩
      have hp_mem : p ∈ (ssPair k L R).1.block 0 := by
        rw [ssPair_mem_block, ssPairRel]
        left
        exact ⟨Or.inl (Fin.val_zero _), Or.inr (by simp [p])⟩
      have h0blk : (ssPair k L R).1.block 0 = {0, p} := by
        ext j
        rw [ssPair_mem_block, ssPairRel, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨_, hj⟩ | ⟨⟨hi, _⟩, _⟩ | ⟨hi, _⟩)
          · rcases hj with hj0 | hjp
            · left; exact Fin.ext (by simpa [Fin.val_zero] using hj0)
            · right; exact Fin.ext (by simpa [p] using hjp)
          · simp at hi
          · simp at hi
        · rintro (rfl | rfl) <;> left
          · exact ⟨Or.inl (Fin.val_zero _), Or.inl (Fin.val_zero _)⟩
          · exact ⟨Or.inl (Fin.val_zero _), Or.inr (by simp [p])⟩
      have hinv0 : involutionOf (ssPair k L R).1 0 = p := by
        have hspec := involutionOf_spec (ssPair k L R).2.1 0
        rw [h0blk] at hspec
        by_contra hne
        have hp_in : p ∈ ({0, involutionOf (ssPair k L R).1 0} : Finset (Fin (n + 1))) := by
          rw [← hspec]; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with hp0' | hpeq
        · exact absurd (congrArg Fin.val hp0') (by simp [p])
        · exact hne hpeq.symm
      have hp_ne0 : involutionOf (ssPair k L R).1 0 ≠ 0 := by
        rw [hinv0]; exact Fin.ne_of_val_ne (by simp [p])
      simp only [hp_ne0, ↓reduceDIte]
      congr 1
      have hval_inv : (involutionOf (ssPair k L R).1 0).val = k.1.val + 1 := by
        rw [hinv0]
      have hk_eq : (⟨⟨(involutionOf (ssPair k L R).1 0).val - 1, by omega⟩,
          by dsimp; omega⟩ : {k : Fin n // 1 ≤ k.val}) = k := by
        apply Subtype.ext
        ext
        simp [hval_inv]
      refine sigma_ss_ext hk_eq ?_ ?_ <;> intro i j <;>
        rw [restrictInterval_mem_block, ssPair_mem_block, ssPairRel]
      · have hk'_val : (⟨⟨(involutionOf (ssPair k L R).1 0).val - 1, by omega⟩,
            by dsimp; omega⟩ : {k : Fin n // 1 ≤ k.val}).1.val = k.1.val := by
          simp [hval_inv]
        have hi_lt : i.val < k.1.val := by rw [← hk'_val]; exact i.isLt
        have hj_lt : j.val < k.1.val := by rw [← hk'_val]; exact j.isLt
        have hi1 : (⟨1 + i.val - 1, by omega⟩ : Fin k.1.val) = ⟨i.val, by omega⟩ :=
          Fin.ext (by simp)
        have hj1 : (⟨1 + j.val - 1, by omega⟩ : Fin k.1.val) = ⟨j.val, by omega⟩ :=
          Fin.ext (by simp)
        constructor
        · rintro (⟨hi, _⟩ | ⟨_, _, h⟩ | ⟨hi, _⟩)
          · exfalso; simp only [Fin.val_mk] at hi; omega
          · simpa [hi1, hj1] using h
          · exfalso; simp only [Fin.val_mk] at hi; omega
        · intro h
          right; left
          refine ⟨⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩,
            ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩, ?_⟩
          simpa [hi1, hj1] using h
      · have hk'_val : (⟨⟨(involutionOf (ssPair k L R).1 0).val - 1, by omega⟩,
            by dsimp; omega⟩ : {k : Fin n // 1 ≤ k.val}).1.val = k.1.val := by
          simp [hval_inv]
        have hi_lt : i.val < n - 1 - k.1.val := by rw [← hk'_val]; exact i.isLt
        have hj_lt : j.val < n - 1 - k.1.val := by rw [← hk'_val]; exact j.isLt
        have hi1 : (⟨(⟨⟨(involutionOf (ssPair k L R).1 0).val - 1, by omega⟩,
            by dsimp; omega⟩ : {k : Fin n // 1 ≤ k.val}).1.val + 2 + i.val - (k.1.val + 2),
            by omega⟩ : Fin (n - 1 - k.1.val)) = ⟨i.val, by omega⟩ :=
          Fin.ext (by simp [hval_inv])
        have hj1 : (⟨(⟨⟨(involutionOf (ssPair k L R).1 0).val - 1, by omega⟩,
            by dsimp; omega⟩ : {k : Fin n // 1 ≤ k.val}).1.val + 2 + j.val - (k.1.val + 2),
            by omega⟩ : Fin (n - 1 - k.1.val)) = ⟨j.val, by omega⟩ :=
          Fin.ext (by simp [hval_inv])
        constructor
        · rintro (⟨hi, _⟩ | ⟨⟨_, hi⟩, _⟩ | ⟨_, _, h⟩)
          · exfalso; simp only [Fin.val_mk] at hi; omega
          · exfalso; simp only [Fin.val_mk] at hi; omega
          · simpa [hi1, hj1] using h
        · intro h
          right; right
          refine ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega, ?_⟩
          simpa [hi1, hj1] using h

private lemma secondaryStructureCount_succ (n : ℕ) :
    secondaryStructureCount (n + 1) = secondaryStructureCount n +
      ∑ k : Fin n, if 1 ≤ k.val then
        secondaryStructureCount k.val * secondaryStructureCount (n - 1 - k.val) else 0 := by
  simp only [secondaryStructureCount_eq_card]
  rw [Fintype.card_congr (ssStepEquiv n), Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod]
  congr 1
  rw [← Finset.sum_filter (p := fun k : Fin n => 1 ≤ k.val)]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin n => 1 ≤ k.val)
    (fun k => by simp)
    (fun k => Fintype.card (SS k.val) * Fintype.card (SS (n - 1 - k.val)))).symm

private lemma secondaryStructureCount_eq_watermanNumber (n : ℕ) :
    secondaryStructureCount n = watermanNumber 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [secondaryStructureCount, watermanNumber]
      exact count_le_two _ (fun Q _ => nc_ext_mem fun i _ => absurd i.isLt (Nat.not_lt_zero _))
        ⟨(discreteNC_props 0).1, (discreteNC_props 0).2.1⟩
    | succ n =>
      rw [secondaryStructureCount_succ, watermanNumber, ih n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rw [ih k.val (by omega), ih (n - 1 - k.val) (by omega)]
      · rfl

private lemma secondaryStructureCount_rec_icc {n : ℕ} (hn : 3 ≤ n) :
    secondaryStructureCount n = secondaryStructureCount (n - 1) +
      ∑ j ∈ Finset.Icc 3 n,
        secondaryStructureCount (j - 2) * secondaryStructureCount (n - j) := by
  have hsucc := secondaryStructureCount_succ (n - 1)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hsucc
  rw [hsucc]
  congr 1
  rw [← Finset.sum_filter (p := fun k : Fin (n - 1) => 1 ≤ k.val)]
  refine Finset.sum_bij (fun k _ => k.val + 2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Icc]
    have := k.isLt
    omega
  · intro a _ b _ h
    ext; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨j - 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    simp; omega
  · intro k _
    have hk := k.isLt
    rw [show (k.val + 2) - 2 = k.val by omega,
      show n - (k.val + 2) = n - 1 - 1 - k.val by omega]

end Clause2

section Clause345

private abbrev SymSS (n : ℕ) :=
  {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent ∧ P.IsSymmetric}

private lemma symmetricSecondaryStructureCount_eq_card (n : ℕ) :
    symmetricSecondaryStructureCount n = Fintype.card (SymSS n) :=
  card_filter_eq_fintype_card _

private lemma symmetricSecondaryStructureCount_le_two {n : ℕ} (hn : n ≤ 2) :
    symmetricSecondaryStructureCount n = 1 := by
  rw [symmetricSecondaryStructureCount]
  exact count_le_two _ (fun Q hQ => nc_ext_mem fun i j => by
    rw [block_eq_singleton_of_le_two hQ.2.1 hn i j, discreteNC_mem_block, eq_comm])
    (discreteNC_props n)

private def symEndsRel (n : ℕ) (linked : Bool) (Q : SymSS (n - 2)) (i j : Fin n) : Prop :=
  if linked then
    ((i.val = 0 ∨ i.val = n - 1) ∧ (j.val = 0 ∨ j.val = n - 1)) ∨
    (∃ hi : 1 ≤ i.val ∧ i.val ≤ n - 2, ∃ hj : 1 ≤ j.val ∧ j.val ≤ n - 2,
      (⟨j.val - 1, by omega⟩ : Fin (n - 2)) ∈ Q.1.block ⟨i.val - 1, by omega⟩)
  else
    (i.val = 0 ∧ j.val = 0) ∨ (i.val = n - 1 ∧ j.val = n - 1) ∨
    (∃ hi : 1 ≤ i.val ∧ i.val ≤ n - 2, ∃ hj : 1 ≤ j.val ∧ j.val ≤ n - 2,
      (⟨j.val - 1, by omega⟩ : Fin (n - 2)) ∈ Q.1.block ⟨i.val - 1, by omega⟩)

private instance (n : ℕ) (linked : Bool) (Q : SymSS (n - 2)) :
    DecidableRel (symEndsRel n linked Q) := fun i j => by
  unfold symEndsRel
  split_ifs <;> infer_instance

private def symEndsNC {n : ℕ} (hn : 3 ≤ n) (linked : Bool) (Q : SymSS (n - 2)) :
    NoncrossingPartition n :=
  ncOfRel (symEndsRel n linked Q) (by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · by_cases h0 : i.val = 0
      · cases linked <;> simp [symEndsRel, h0]
      · by_cases hlast : i.val = n - 1
        · cases linked <;> simp [symEndsRel, hlast]
        · have hi := i.isLt
          cases linked <;> simp only [symEndsRel, ↓reduceIte, Bool.false_eq_true]
          · right; right
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Q.1.mem_block_self _⟩
          · right
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Q.1.mem_block_self _⟩
    · intro i j hij
      cases linked <;> simp only [symEndsRel, ↓reduceIte, Bool.false_eq_true] at hij ⊢
      · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hmem⟩
        · exact Or.inl ⟨hj, hi⟩
        · exact Or.inr (Or.inl ⟨hj, hi⟩)
        · exact Or.inr (Or.inr ⟨hj, hi, block_symm Q.1 hmem⟩)
      · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj, hmem⟩
        · exact Or.inl ⟨hj, hi⟩
        · exact Or.inr ⟨hj, hi, block_symm Q.1 hmem⟩
    · intro i j k hij hjk
      cases linked <;> simp only [symEndsRel, ↓reduceIte, Bool.false_eq_true] at hij hjk ⊢
      · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hij'⟩ <;>
          rcases hjk with ⟨hj', hk⟩ | ⟨hj', hk⟩ | ⟨hj', hk, hjk'⟩ <;>
          try omega
        exact Or.inr (Or.inr ⟨hi, hk, block_trans Q.1 hij' hjk'⟩)
      · rcases hij with ⟨hi, hj⟩ | ⟨hi, hj, hij'⟩ <;>
          rcases hjk with ⟨hj', hk⟩ | ⟨hj', hk, hjk'⟩
        · exact Or.inl ⟨hi, hk⟩
        · omega
        · omega
        · exact Or.inr ⟨hi, hk, block_trans Q.1 hij' hjk'⟩)
    (fun a b c d hab hbc hcd hac hbd hab_mem => by
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have hcd' : c.val < d.val := hcd
      have hd_lt := d.isLt
      cases linked <;>
        simp only [symEndsRel, ↓reduceIte, Bool.false_eq_true] at hac hbd hab_mem
      · rcases hac with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc, hac'⟩ <;>
          rcases hbd with ⟨hb, hd⟩ | ⟨hb, hd⟩ | ⟨hb, hd, hbd'⟩ <;>
          try omega
        exact noncrossing_mem Q.1 (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
          (fun hbad => hab_mem (Or.inr (Or.inr ⟨ha, hb, hbad⟩)))
      · rcases hac with ⟨ha, hc⟩ | ⟨ha, hc, hac'⟩
        · rcases hbd with ⟨hb, hd⟩ | ⟨hb, hd, _⟩ <;> omega
        · rcases hbd with ⟨hb, hd⟩ | ⟨hb, hd, hbd'⟩
          · omega
          · exact noncrossing_mem Q.1 (Fin.mk_lt_mk.mpr (by omega))
              (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
              (fun hbad => hab_mem (Or.inr ⟨ha, hb, hbad⟩)))

private def symEnds {n : ℕ} (hn : 3 ≤ n) (linked : Bool) (Q : SymSS (n - 2)) : SymSS n := by
  refine ⟨symEndsNC hn linked Q, ?_, ?_, ?_⟩
  · intro i
    by_cases hi0 : i.val = 0 ∨ i.val = n - 1
    · calc ((symEndsNC hn linked Q).block i).card
          ≤ ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [symEndsNC, ncOfRel_mem_block, symEndsRel] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            cases linked <;> simp only [↓reduceIte, Bool.false_eq_true] at hj
            · rcases hj with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨hi', _⟩
              · left; exact hj
              · right; exact hj
              · omega
            · rcases hj with ⟨_, hj⟩ | ⟨hi', _⟩
              · exact hj
              · omega
        _ ≤ 2 := Finset.card_le_two
    · have hi_lt := i.isLt
      let emb : Fin (n - 2) ↪ Fin n :=
        ⟨fun j => ⟨j.val + 1, by omega⟩,
            fun a b h => by ext; simpa using congrArg Fin.val h⟩
      calc ((symEndsNC hn linked Q).block i).card
          ≤ ((Q.1.block ⟨i.val - 1, by omega⟩).map emb).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [symEndsNC, ncOfRel_mem_block, symEndsRel] at hj
            cases linked <;> simp only [↓reduceIte, Bool.false_eq_true] at hj
            · rcases hj with ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨_, _, hmem⟩
              · omega
              · omega
              · rw [Finset.mem_map]
                refine ⟨⟨j.val - 1, by omega⟩, hmem, Fin.ext ?_⟩
                change (j.val - 1) + 1 = j.val
                omega
            · rcases hj with ⟨hi', _⟩ | ⟨_, _, hmem⟩
              · exact absurd hi' hi0
              · rw [Finset.mem_map]
                refine ⟨⟨j.val - 1, by omega⟩, hmem, Fin.ext ?_⟩
                change (j.val - 1) + 1 = j.val
                omega
        _ = (Q.1.block ⟨i.val - 1, by omega⟩).card := Finset.card_map _
        _ ≤ 2 := Q.2.1 _
  · intro i j hij hj
    simp only [symEndsNC, ncOfRel_mem_block, symEndsRel] at hj
    cases linked <;> simp only [↓reduceIte, Bool.false_eq_true] at hj
    · rcases hj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨_, _, hmem⟩
      · omega
      · omega
      · exact Q.2.2.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega) hmem
    · rcases hj with ⟨hi, hj⟩ | ⟨_, _, hmem⟩
      · omega
      · exact Q.2.2.1 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by simp; omega) hmem
  · intro i j
    simp only [symEndsNC, ncOfRel_mem_block, symEndsRel, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    cases linked <;> simp only [↓reduceIte, Bool.false_eq_true]
    · constructor
      · rintro (⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj', h⟩)
        · right; left; omega
        · left; omega
        · right; right
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          have hieq : (⟨n - (i.val + 1) - 1, by omega⟩ : Fin (n - 2)) =
              (⟨i.val - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hjeq : (⟨n - (j.val + 1) - 1, by omega⟩ : Fin (n - 2)) =
              (⟨j.val - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hieq, hjeq]
          exact (Q.2.2.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).mp h
      · rintro (⟨hi', hj'⟩ | ⟨hi', hj'⟩ | ⟨hi', hj', h⟩)
        · right; left; omega
        · left; omega
        · right; right
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          have hieq : (⟨i.val - 1, by omega⟩ : Fin (n - 2)) =
              (⟨n - (i.val + 1) - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hjeq : (⟨j.val - 1, by omega⟩ : Fin (n - 2)) =
              (⟨n - (j.val + 1) - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hieq, hjeq]
          exact (Q.2.2.2 ⟨n - (i.val + 1) - 1, by omega⟩
            ⟨n - (j.val + 1) - 1, by omega⟩).mp h
    · constructor
      · rintro (⟨hi', hj'⟩ | ⟨hi', hj', h⟩)
        · left; omega
        · right
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          have hieq : (⟨n - (i.val + 1) - 1, by omega⟩ : Fin (n - 2)) =
              (⟨i.val - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hjeq : (⟨n - (j.val + 1) - 1, by omega⟩ : Fin (n - 2)) =
              (⟨j.val - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hieq, hjeq]
          exact (Q.2.2.2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).mp h
      · rintro (⟨hi', hj'⟩ | ⟨hi', hj', h⟩)
        · left; omega
        · right
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          have hieq : (⟨i.val - 1, by omega⟩ : Fin (n - 2)) =
              (⟨n - (i.val + 1) - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hjeq : (⟨j.val - 1, by omega⟩ : Fin (n - 2)) =
              (⟨n - (j.val + 1) - 1, by omega⟩ : Fin (n - 2)).rev :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          rw [hieq, hjeq]
          exact (Q.2.2.2 ⟨n - (i.val + 1) - 1, by omega⟩
            ⟨n - (j.val + 1) - 1, by omega⟩).mp h

@[simp]
private lemma symEnds_mem_block {n : ℕ} (hn : 3 ≤ n) (linked : Bool) (Q : SymSS (n - 2))
    (i j : Fin n) :
    j ∈ (symEnds hn linked Q).1.block i ↔ symEndsRel n linked Q i j := by
  simp only [symEnds, symEndsNC, ncOfRel_mem_block]

private def symInnerRel (n : ℕ) (j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)})
    (L : SS (j.1 - 2)) (M : SymSS (n - 2 * j.1)) (u v : Fin n) : Prop :=
  let p := j.1 - 1
  let q := n - 1 - p
  ((u.val = 0 ∨ u.val = p) ∧ (v.val = 0 ∨ v.val = p)) ∨
  ((u.val = q ∨ u.val = n - 1) ∧ (v.val = q ∨ v.val = n - 1)) ∨
  (∃ hu : 1 ≤ u.val ∧ u.val < p, ∃ hv : 1 ≤ v.val ∧ v.val < p,
    (⟨v.val - 1, by omega⟩ : Fin (j.1 - 2)) ∈ L.1.block ⟨u.val - 1, by omega⟩) ∨
  (∃ hu : p < u.val ∧ u.val < q, ∃ hv : p < v.val ∧ v.val < q,
    (⟨v.val - (p + 1), by
        have hmem := Finset.mem_Icc.mp j.2
        omega⟩ : Fin (n - 2 * j.1)) ∈
      M.1.block ⟨u.val - (p + 1), by
        have hmem := Finset.mem_Icc.mp j.2
        omega⟩) ∨
  (∃ hu : q < u.val ∧ u.val < n - 1, ∃ hv : q < v.val ∧ v.val < n - 1,
    (⟨n - 2 - v.val, by
        have hmem := Finset.mem_Icc.mp j.2
        omega⟩ : Fin (j.1 - 2)) ∈
      L.1.block ⟨n - 2 - u.val, by
        have hmem := Finset.mem_Icc.mp j.2
        omega⟩)

private instance (n : ℕ) (j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)})
    (L : SS (j.1 - 2)) (M : SymSS (n - 2 * j.1)) :
    DecidableRel (symInnerRel n j L M) := fun u v => by
  unfold symInnerRel
  infer_instance

private def symInnerNC {n : ℕ} (j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)})
    (L : SS (j.1 - 2)) (M : SymSS (n - 2 * j.1)) : NoncrossingPartition n := by
  have hj := Finset.mem_Icc.mp j.2
  have hp2 : 2 ≤ j.1 - 1 := by omega
  have hpq : j.1 - 1 < n - 1 - (j.1 - 1) := by omega
  have hqn : n - 1 - (j.1 - 1) < n - 1 := by omega
  refine ncOfRel (symInnerRel n j L M) ?_ ?_
  · refine ⟨fun u => ?_, ?_, ?_⟩
    · have hu := u.isLt
      by_cases h0 : u.val = 0 ∨ u.val = j.1 - 1
      · exact Or.inl ⟨h0, h0⟩
      · by_cases hq : u.val = n - 1 - (j.1 - 1) ∨ u.val = n - 1
        · exact Or.inr (Or.inl ⟨hq, hq⟩)
        · by_cases h1 : u.val < j.1 - 1
          · exact Or.inr (Or.inr (Or.inl
              ⟨⟨by omega, h1⟩, ⟨by omega, h1⟩, L.1.mem_block_self _⟩))
          · by_cases h2 : u.val < n - 1 - (j.1 - 1)
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ⟨⟨by omega, h2⟩, ⟨by omega, h2⟩, M.1.mem_block_self _⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr
                ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, L.1.mem_block_self _⟩)))
    · rintro u v (⟨hu, hv⟩ | ⟨hu, hv⟩ |
        ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
      · exact Or.inl ⟨hv, hu⟩
      · exact Or.inr (Or.inl ⟨hv, hu⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, block_symm L.1 h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu, block_symm M.1 h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, hu, block_symm L.1 h⟩)))
    · rintro u v w (⟨hu, hv⟩ | ⟨hu, hv⟩ |
        ⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩)
        (⟨hv', hw⟩ | ⟨hv', hw⟩ |
          ⟨hv', hw, hvw⟩ | ⟨hv', hw, hvw⟩ | ⟨hv', hw, hvw⟩) <;>
        try omega
      · exact Or.inl ⟨hu, hw⟩
      · exact Or.inr (Or.inl ⟨hu, hw⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hu, hw, block_trans L.1 huv hvw⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hw, block_trans M.1 huv hvw⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hw, block_trans L.1 huv hvw⟩)))
  · intro a b c d hab hbc hcd hac hbd hab_mem
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hcd' : c.val < d.val := hcd
    rcases hac with ⟨ha, hc⟩ | ⟨ha, hc⟩ |
        ⟨ha, hc, hac'⟩ | ⟨ha, hc, hac'⟩ | ⟨ha, hc, hac'⟩ <;>
      rcases hbd with ⟨hb, hd⟩ | ⟨hb, hd⟩ |
          ⟨hb, hd, hbd'⟩ | ⟨hb, hd, hbd'⟩ | ⟨hb, hd, hbd'⟩ <;>
      try omega
    · exact noncrossing_mem L.1 (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
        (fun hbad => hab_mem (Or.inr (Or.inr (Or.inl ⟨ha, hb, hbad⟩))))
    · exact noncrossing_mem M.1 (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hac' hbd'
        (fun hbad => hab_mem (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hbad⟩)))))
    · exact noncrossing_mem L.1 (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        (block_symm L.1 hbd') (block_symm L.1 hac')
        (fun hbad => hab_mem (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb,
          block_trans L.1 hac' (block_trans L.1 (block_symm L.1 hbad) (block_symm L.1 hbd'))⟩)))))

private def symInnerPair {n : ℕ} (j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)})
    (L : SS (j.1 - 2)) (M : SymSS (n - 2 * j.1)) : SymSS n := by
  have hj := Finset.mem_Icc.mp j.2
  have hp2 : 2 ≤ j.1 - 1 := by omega
  have hpq : j.1 - 1 < n - 1 - (j.1 - 1) := by omega
  have hqn : n - 1 - (j.1 - 1) < n - 1 := by omega
  refine ⟨symInnerNC j L M, ?_, ?_, ?_⟩
  · intro i
    have hi_lt := i.isLt
    by_cases hi0 : i.val = 0 ∨ i.val = j.1 - 1
    · calc ((symInnerNC j L M).block i).card
          ≤ ({⟨0, by omega⟩, ⟨j.1 - 1, by omega⟩} : Finset (Fin n)).card := by
            apply Finset.card_le_card
            intro v hv
            simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
            rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
            rcases hv with ⟨_, hv⟩ | ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨hi', _⟩
            · exact hv
            · omega
            · omega
            · omega
            · omega
        _ ≤ 2 := Finset.card_le_two
    · by_cases hiq : i.val = n - 1 - (j.1 - 1) ∨ i.val = n - 1
      · calc ((symInnerNC j L M).block i).card
            ≤ ({⟨n - 1 - (j.1 - 1), by omega⟩, ⟨n - 1, by omega⟩} :
              Finset (Fin n)).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
              rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
              rcases hv with ⟨hi', _⟩ | ⟨_, hv⟩ | ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨hi', _⟩
              · omega
              · exact hv
              · omega
              · omega
              · omega
          _ ≤ 2 := Finset.card_le_two
      · by_cases h1 : i.val < j.1 - 1
        · let emb : Fin (j.1 - 2) ↪ Fin n :=
            ⟨fun v => ⟨v.val + 1, by omega⟩,
              fun a b h => by ext; simpa using congrArg Fin.val h⟩
          calc ((symInnerNC j L M).block i).card
              ≤ ((L.1.block ⟨i.val - 1, by omega⟩).map emb).card := by
                apply Finset.card_le_card
                intro v hv
                simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
                rcases hv with ⟨hi', _⟩ | ⟨hi', _⟩ |
                    ⟨_, hv', hmem⟩ | ⟨hi', _⟩ | ⟨hi', _⟩ <;>
                  try omega
                rw [Finset.mem_map]
                refine ⟨⟨v.val - 1, by omega⟩, hmem, Fin.ext ?_⟩
                change (v.val - 1) + 1 = v.val
                omega
            _ = (L.1.block ⟨i.val - 1, by omega⟩).card := Finset.card_map _
            _ ≤ 2 := L.2.1 _
        · by_cases h2 : i.val < n - 1 - (j.1 - 1)
          · let emb : Fin (n - 2 * j.1) ↪ Fin n :=
              ⟨fun v => ⟨v.val + j.1, by omega⟩,
                fun a b h => by ext; simpa using congrArg Fin.val h⟩
            calc ((symInnerNC j L M).block i).card
                ≤ ((M.1.block ⟨i.val - j.1, by omega⟩).map emb).card := by
                  apply Finset.card_le_card
                  intro v hv
                  simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
                  rcases hv with ⟨hi', _⟩ | ⟨hi', _⟩ |
                      ⟨hi', _⟩ | ⟨_, hv', hmem⟩ | ⟨hi', _⟩ <;>
                    try omega
                  rw [Finset.mem_map]
                  have hi_eq : (⟨i.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
                      ⟨i.val - j.1, by omega⟩ := Fin.ext (by simp; omega)
                  have hv_eq : (⟨v.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
                      ⟨v.val - j.1, by omega⟩ := Fin.ext (by simp; omega)
                  rw [hi_eq, hv_eq] at hmem
                  refine ⟨⟨v.val - j.1, by omega⟩, hmem, Fin.ext ?_⟩
                  change (v.val - j.1) + j.1 = v.val
                  omega
              _ = (M.1.block ⟨i.val - j.1, by omega⟩).card := Finset.card_map _
              _ ≤ 2 := M.2.1 _
          · let emb : Fin (j.1 - 2) ↪ Fin n :=
              ⟨fun v => ⟨n - 2 - v.val, by omega⟩,
                fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
            calc ((symInnerNC j L M).block i).card
                ≤ ((L.1.block ⟨n - 2 - i.val, by omega⟩).map emb).card := by
                  apply Finset.card_le_card
                  intro v hv
                  simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
                  rcases hv with ⟨hi', _⟩ | ⟨hi', _⟩ |
                      ⟨hi', _⟩ | ⟨hi', _⟩ | ⟨_, hv', hmem⟩ <;>
                    try omega
                  rw [Finset.mem_map]
                  refine ⟨⟨n - 2 - v.val, by omega⟩, hmem, Fin.ext ?_⟩
                  change n - 2 - (n - 2 - v.val) = v.val
                  omega
              _ = (L.1.block ⟨n - 2 - i.val, by omega⟩).card := Finset.card_map _
              _ ≤ 2 := L.2.1 _
  · intro u v huv hv
    simp only [symInnerNC, ncOfRel_mem_block, symInnerRel] at hv
    rcases hv with ⟨hu, hv'⟩ | ⟨hu, hv'⟩ |
      ⟨_, _, hmem⟩ | ⟨_, _, hmem⟩ | ⟨_, _, hmem⟩
    · omega
    · omega
    · exact L.2.2 ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ (by simp; omega) hmem
    · exact M.2.2.1 ⟨u.val - (j.1 - 1 + 1), by omega⟩ ⟨v.val - (j.1 - 1 + 1), by omega⟩
        (by simp; omega) hmem
    · exact L.2.2 ⟨n - 2 - v.val, by omega⟩ ⟨n - 2 - u.val, by omega⟩
        (by simp; omega) (block_symm L.1 hmem)
  · intro u v
    have hj := Finset.mem_Icc.mp j.2
    have hj_mul : 2 * j.1 ≤ n := by omega
    simp only [symInnerNC, ncOfRel_mem_block, symInnerRel, Fin.val_rev]
    have hu := u.isLt
    have hv := v.isLt
    constructor
    · rintro (⟨hu', hv'⟩ | ⟨hu', hv'⟩ |
        ⟨hu', hv', h⟩ | ⟨hu', hv', h⟩ | ⟨hu', hv', h⟩)
      · right; left; omega
      · left; omega
      · right; right; right; right
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨n - 2 - (n - (u.val + 1)), by omega⟩ : Fin (j.1 - 2)) =
            ⟨u.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨n - 2 - (n - (v.val + 1)), by omega⟩ : Fin (j.1 - 2)) =
            ⟨v.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rwa [hueq, hveq]
      · right; right; right; left
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨n - (u.val + 1) - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
            (⟨u.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)).rev :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        have hveq : (⟨n - (v.val + 1) - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
            (⟨v.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)).rev :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        rw [hueq, hveq]
        exact (M.2.2.2 ⟨u.val - (j.1 - 1 + 1), by omega⟩
          ⟨v.val - (j.1 - 1 + 1), by omega⟩).mp h
      · right; right; left
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨n - (u.val + 1) - 1, by omega⟩ : Fin (j.1 - 2)) =
            ⟨n - 2 - u.val, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨n - (v.val + 1) - 1, by omega⟩ : Fin (j.1 - 2)) =
            ⟨n - 2 - v.val, by omega⟩ := Fin.ext (by simp; omega)
        rwa [hueq, hveq]
    · rintro (⟨hu', hv'⟩ | ⟨hu', hv'⟩ |
        ⟨hu', hv', h⟩ | ⟨hu', hv', h⟩ | ⟨hu', hv', h⟩)
      · right; left; omega
      · left; omega
      · right; right; right; right
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨n - (u.val + 1) - 1, by omega⟩ : Fin (j.1 - 2)) =
            ⟨n - 2 - u.val, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨n - (v.val + 1) - 1, by omega⟩ : Fin (j.1 - 2)) =
            ⟨n - 2 - v.val, by omega⟩ := Fin.ext (by simp; omega)
        rwa [← hueq, ← hveq]
      · right; right; right; left
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨u.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
            (⟨n - (u.val + 1) - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)).rev :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        have hveq : (⟨v.val - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)) =
            (⟨n - (v.val + 1) - (j.1 - 1 + 1), by omega⟩ : Fin (n - 2 * j.1)).rev :=
          Fin.ext (by simp [Fin.val_rev]; omega)
        rw [hueq, hveq]
        exact (M.2.2.2 ⟨n - (u.val + 1) - (j.1 - 1 + 1), by omega⟩
          ⟨n - (v.val + 1) - (j.1 - 1 + 1), by omega⟩).mp h
      · right; right; left
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
        have hueq : (⟨n - 2 - (n - (u.val + 1)), by omega⟩ : Fin (j.1 - 2)) =
            ⟨u.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨n - 2 - (n - (v.val + 1)), by omega⟩ : Fin (j.1 - 2)) =
            ⟨v.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rwa [← hueq, ← hveq]

@[simp]
private lemma symInnerPair_mem_block {n : ℕ} (j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)})
    (L : SS (j.1 - 2)) (M : SymSS (n - 2 * j.1)) (u v : Fin n) :
    v ∈ (symInnerPair j L M).1.block u ↔ symInnerRel n j L M u v := by
  simp only [symInnerPair, symInnerNC, ncOfRel_mem_block]

private lemma sigma_sym_ext {n : ℕ}
    {j1 j2 : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)}}
    {L1 : SS (j1.1 - 2)} {M1 : SymSS (n - 2 * j1.1)}
    {L2 : SS (j2.1 - 2)} {M2 : SymSS (n - 2 * j2.1)}
    (hj : j1 = j2)
    (hL : ∀ u v : Fin (j2.1 - 2),
      (⟨v.val, by rw [hj]; exact v.isLt⟩ : Fin (j1.1 - 2)) ∈
        L1.1.block ⟨u.val, by rw [hj]; exact u.isLt⟩ ↔ v ∈ L2.1.block u)
    (hM : ∀ u v : Fin (n - 2 * j2.1),
      (⟨v.val, by rw [hj]; exact v.isLt⟩ : Fin (n - 2 * j1.1)) ∈
        M1.1.block ⟨u.val, by rw [hj]; exact u.isLt⟩ ↔ v ∈ M2.1.block u) :
    (⟨j1, L1, M1⟩ :
      Σ j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)},
        SS (j.1 - 2) × SymSS (n - 2 * j.1)) =
    ⟨j2, L2, M2⟩ := by
  subst hj
  congr 1
  ext1
  · exact Subtype.ext (nc_ext_mem fun u v => by simpa using hL u v)
  · exact Subtype.ext (nc_ext_mem fun u v => by simpa using hM u v)

private def restrictSymSS {n : ℕ} (P : SymSS n) (a m : ℕ)
    (ham : a + m ≤ n)
    (hsym_shift : ∀ i : Fin m, (⟨a + i.val, by omega⟩ : Fin n).rev.val =
      a + i.rev.val) : SymSS m := by
  refine ⟨restrictInterval P.1 a m ham,
    restrictInterval_isMatching P.2.1 a m ham,
    restrictInterval_separatesAdjacent P.2.2.1 a m ham, fun i j => ?_⟩
  simp only [restrictInterval_mem_block]
  have hi : (⟨a + i.rev.val, by omega⟩ : Fin n) = (⟨a + i.val, by omega⟩ : Fin n).rev :=
    Fin.ext (hsym_shift i).symm
  have hj : (⟨a + j.rev.val, by omega⟩ : Fin n) = (⟨a + j.val, by omega⟩ : Fin n).rev :=
    Fin.ext (hsym_shift j).symm
  rw [hi, hj]
  exact P.2.2.2 _ _

private noncomputable def symSSStepEquiv {n : ℕ} (hn : 3 ≤ n) :
    SymSS n ≃
      (Bool × SymSS (n - 2)) ⊕
      (Σ j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)},
        SS (j.1 - 2) × SymSS (n - 2 * j.1)) := by
  letI : NeZero n := ⟨by omega⟩
  refine
    { toFun := fun P =>
        let p := involutionOf P.1 0
        if hp0 : p = 0 then
          Sum.inl (false, restrictSymSS P 1 (n - 2) (by omega)
            (fun i => by simp [Fin.val_rev]; omega))
        else if hp_last : p.val = n - 1 then
          Sum.inl (true, restrictSymSS P 1 (n - 2) (by omega)
            (fun i => by simp [Fin.val_rev]; omega))
        else
          have hp_lt := p.isLt
          have hp_ge2 : 2 ≤ p.val := by
            have := Fin.val_ne_of_ne hp0
            simp only [Fin.val_zero] at this
            by_contra hlt
            exact P.2.2.1 0 p (by rw [Fin.val_zero]; omega)
              (involutionOf_mem_block P.2.1 0)
          have hp_mem : p ∈ P.1.block 0 := involutionOf_mem_block P.2.1 0
          have h0blk : P.1.block 0 = {0, p} := involutionOf_spec P.2.1 0
          have hprev_mem : (0 : Fin n).rev ∈ P.1.block p.rev :=
            block_symm P.1 ((P.2.2.2 0 p).mp hp_mem)
          have hn1_eq : (0 : Fin n).rev = ⟨n - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev])
          have hprev_n1 : ⟨n - 1, by omega⟩ ∈ P.1.block p.rev := hn1_eq ▸ hprev_mem
          have hp_ne_prev : p ≠ p.rev := by
            intro hEq
            have h3 : ({0, p, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)) ⊆
                P.1.block 0 := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact P.1.mem_block_self 0
              · exact hp_mem
              · exact block_trans P.1 hp_mem (hEq ▸ hprev_n1)
            have hcard :
                ({0, p, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
              · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
                omega
            have := (Finset.card_le_card h3).trans (P.2.1 0)
            omega
          have hp_lt_prev : p.val < n - 1 - p.val := by
            by_contra hge
            have hprev_lt_p : p.rev < p := by
              simp only [Fin.lt_def, Fin.val_rev]
              have := Fin.val_ne_of_ne hp_ne_prev
              simp only [Fin.val_rev] at this
              omega
            have hprev_not_mem_0 : p.rev ∉ P.1.block 0 := by
              intro hmem
              rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h
              · exact absurd (congrArg Fin.val h) (by simp [Fin.val_rev]; omega)
              · exact hp_ne_prev h.symm
            exact noncrossing_mem P.1
              (Fin.lt_def.mpr (by simp [Fin.val_rev]; omega))
              hprev_lt_p (Fin.lt_def.mpr (by simp; omega))
              hp_mem hprev_n1 hprev_not_mem_0
          let j : {j : ℕ // j ∈ Finset.Icc 3 (n / 2)} :=
            ⟨p.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          have hj_val : j.1 = p.val + 1 := rfl
          have hj_mul : 2 * j.1 ≤ n := by omega
          let L : SS (j.1 - 2) :=
            ⟨restrictInterval P.1 1 (j.1 - 2) (by omega),
              restrictInterval_isMatching P.2.1 1 (j.1 - 2) (by omega),
              restrictInterval_separatesAdjacent P.2.2.1 1 (j.1 - 2) (by omega)⟩
          let M : SymSS (n - 2 * j.1) :=
            restrictSymSS P j.1 (n - 2 * j.1) (by omega)
              (fun i => by simp [Fin.val_rev]; omega)
          Sum.inr ⟨j, L, M⟩
      invFun := fun
        | Sum.inl (linked, Q) => symEnds hn linked Q
        | Sum.inr ⟨j, L, M⟩ => symInnerPair j L M
      left_inv := fun P => by
        dsimp only
        let p := involutionOf P.1 0
        have hp_mem : p ∈ P.1.block 0 := involutionOf_mem_block P.2.1 0
        by_cases hp0 : p = 0
        · simp only [show involutionOf P.1 0 = 0 from hp0, ↓reduceDIte]
          have h0blk : P.1.block 0 = {0} := by
            rw [involutionOf_spec P.2.1 0, show involutionOf P.1 0 = 0 from hp0,
              Finset.pair_eq_singleton]
          have hnblk : P.1.block ⟨n - 1, by omega⟩ = {⟨n - 1, by omega⟩} := by
            ext x
            rw [Finset.mem_singleton]
            have h0eq : (⟨n - 1, by omega⟩ : Fin n) = (0 : Fin n).rev :=
              Fin.ext (by simp [Fin.val_rev])
            rw [h0eq]
            have hx := P.2.2.2 0 x.rev
            simp only [Fin.rev_rev] at hx
            rw [← hx, h0blk, Finset.mem_singleton]
            constructor
            · intro h; rw [← h, Fin.rev_rev]
            · intro h; rw [h, Fin.rev_rev]
          apply Subtype.ext
          apply nc_ext_mem
          intro i j
          rw [symEnds_mem_block]
          simp only [symEndsRel, Bool.false_eq_true, ↓reduceIte, restrictSymSS,
            restrictInterval_mem_block]
          have hi_lt := i.isLt
          have hj_lt := j.isLt
          constructor
          · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hmem⟩)
            · have hi0 : i = 0 := Fin.ext (by simpa using hi)
              have hj0 : j = 0 := Fin.ext (by simpa using hj)
              rw [hi0, hj0]; exact P.1.mem_block_self 0
            · have hin : i = ⟨n - 1, by omega⟩ := Fin.ext hi
              have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext hj
              rw [hin, hjn]; exact P.1.mem_block_self _
            · have hieq : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
              have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
              rwa [hieq, hjeq] at hmem
          · intro hij
            by_cases hi0 : i.val = 0
            · have him : i = 0 := Fin.ext (by simpa using hi0)
              subst him
              rw [h0blk, Finset.mem_singleton] at hij
              subst hij
              exact Or.inl ⟨Fin.val_zero _, Fin.val_zero _⟩
            · by_cases hin : i.val = n - 1
              · have him : i = ⟨n - 1, by omega⟩ := Fin.ext hin
                rw [him, hnblk, Finset.mem_singleton] at hij
                exact Or.inr (Or.inl ⟨hin, congrArg Fin.val hij⟩)
              · have hj0 : j.val ≠ 0 := by
                  intro h
                  have hj_eq : j = 0 := Fin.ext (by simpa using h)
                  have hi_in : i ∈ P.1.block 0 := by rw [← hj_eq]; exact block_symm P.1 hij
                  rw [h0blk, Finset.mem_singleton] at hi_in
                  exact hi0 (by simp [hi_in])
                have hjn : j.val ≠ n - 1 := by
                  intro h
                  have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext h
                  have hi_in : i ∈ P.1.block ⟨n - 1, by omega⟩ := by
                    rw [← hj_eq]; exact block_symm P.1 hij
                  rw [hnblk, Finset.mem_singleton] at hi_in
                  exact hin (by simp [hi_in])
                right; right
                refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                have hieq : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i :=
                  Fin.ext (by simp; omega)
                have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin n) = j :=
                  Fin.ext (by simp; omega)
                rwa [hieq, hjeq]
        · simp only [show involutionOf P.1 0 ≠ 0 from hp0, ↓reduceDIte]
          have h0blk : P.1.block 0 = {0, p} := involutionOf_spec P.2.1 0
          by_cases hp_last : p.val = n - 1
          · simp only [show (involutionOf P.1 0).val = n - 1 from hp_last, ↓reduceDIte]
            have hp_eq : p = ⟨n - 1, by omega⟩ := Fin.ext hp_last
            have h0blk' : P.1.block 0 = {0, ⟨n - 1, by omega⟩} := hp_eq ▸ h0blk
            apply Subtype.ext
            apply nc_ext_mem
            intro i j
            rw [symEnds_mem_block]
            simp only [symEndsRel, ↓reduceIte, restrictSymSS, restrictInterval_mem_block]
            have hi_lt := i.isLt
            have hj_lt := j.isLt
            constructor
            · rintro (⟨hi, hj⟩ | ⟨hi, hj, hmem⟩)
              · have him : i ∈ P.1.block 0 := by
                  rcases hi with h | h
                  · have hi_eq : i = 0 := Fin.ext (by simpa using h)
                    rw [hi_eq]; exact P.1.mem_block_self 0
                  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext h
                    rw [hi_eq]; exact hp_eq ▸ hp_mem
                have hjm : j ∈ P.1.block 0 := by
                  rcases hj with h | h
                  · have hj_eq : j = 0 := Fin.ext (by simpa using h)
                    rw [hj_eq]; exact P.1.mem_block_self 0
                  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext h
                    rw [hj_eq]; exact hp_eq ▸ hp_mem
                exact block_trans P.1 (block_symm P.1 him) hjm
              · have hieq : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i :=
                  Fin.ext (by simp; omega)
                have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin n) = j :=
                  Fin.ext (by simp; omega)
                rwa [hieq, hjeq] at hmem
            · intro hij
              by_cases hi0 : i.val = 0 ∨ i.val = n - 1
              · have him : i ∈ P.1.block 0 := by
                  rcases hi0 with h | h
                  · have hi_eq : i = 0 := Fin.ext (by simpa using h)
                    rw [hi_eq]; exact P.1.mem_block_self 0
                  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext h
                    rw [hi_eq]; exact hp_eq ▸ hp_mem
                have hj0 := block_trans P.1 him hij
                rw [h0blk', Finset.mem_insert, Finset.mem_singleton] at hj0
                refine Or.inl ⟨hi0, ?_⟩
                rcases hj0 with rfl | rfl
                · left; exact Fin.val_zero _
                · right; rfl
              · have hj0_not : ¬ (j.val = 0 ∨ j.val = n - 1) := by
                  rintro (h | h)
                  · have hj_eq : j = 0 := Fin.ext (by simpa using h)
                    have him : i ∈ P.1.block 0 := by rw [← hj_eq]; exact block_symm P.1 hij
                    rw [h0blk', Finset.mem_insert, Finset.mem_singleton] at him
                    rcases him with rfl | rfl <;> simp at hi0
                  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext h
                    have him : i ∈ P.1.block 0 := block_trans P.1 (hp_eq ▸ hp_mem)
                      (by rw [← hj_eq]; exact block_symm P.1 hij)
                    rw [h0blk', Finset.mem_insert, Finset.mem_singleton] at him
                    rcases him with rfl | rfl <;> simp at hi0
                right
                refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                have hieq : (⟨1 + (i.val - 1), by omega⟩ : Fin n) = i :=
                  Fin.ext (by simp; omega)
                have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin n) = j :=
                  Fin.ext (by simp; omega)
                rwa [hieq, hjeq]
          · simp only [show (involutionOf P.1 0).val ≠ n - 1 from hp_last, ↓reduceDIte]
            have hp_lt := p.isLt
            have hp_ge2 : 2 ≤ p.val := by
              have := Fin.val_ne_of_ne hp0
              simp only [Fin.val_zero] at this
              by_contra hlt
              exact P.2.2.1 0 p (by rw [Fin.val_zero]; omega) hp_mem
            have hprev_mem : ⟨n - 1, by omega⟩ ∈ P.1.block p.rev := by
              have h0eq : (⟨n - 1, by omega⟩ : Fin n) = (0 : Fin n).rev :=
                Fin.ext (by simp [Fin.val_rev])
              exact h0eq ▸ block_symm P.1 ((P.2.2.2 0 p).mp hp_mem)
            have hprev_blk : P.1.block p.rev = {p.rev, ⟨n - 1, by omega⟩} := by
              ext x
              rw [Finset.mem_insert, Finset.mem_singleton]
              have hn1_eq : (0 : Fin n).rev = ⟨n - 1, by omega⟩ :=
                Fin.ext (by simp [Fin.val_rev])
              have hx := P.2.2.2 0 x.rev
              simp only [Fin.rev_rev] at hx
              rw [(block_eq_iff_mem P.1 p.rev (0 : Fin n).rev).mpr (hn1_eq ▸ hprev_mem)]
              rw [← hx, h0blk, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (h | h)
                · right; rw [← hn1_eq, ← h, Fin.rev_rev]
                · left; rw [← h, Fin.rev_rev]
              · rintro (rfl | rfl)
                · right; exact Fin.rev_rev p
                · left; exact Fin.ext (by simp [Fin.val_rev]; omega)
            have hp_ne_prev : p ≠ p.rev := by
              intro hEq
              have h3 : ({0, p, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)) ⊆
                  P.1.block 0 := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact P.1.mem_block_self 0
                · exact hp_mem
                · exact block_trans P.1 hp_mem (hEq ▸ hprev_mem)
              have hcard :
                  ({0, p, (⟨n - 1, by omega⟩ : Fin n)} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
                · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
                  omega
              have := (Finset.card_le_card h3).trans (P.2.1 0)
              omega
            have hp_lt_prev : p.val < n - 1 - p.val := by
              by_contra hge
              have hprev_lt_p : p.rev < p := by
                simp only [Fin.lt_def, Fin.val_rev]
                have := Fin.val_ne_of_ne hp_ne_prev
                simp only [Fin.val_rev] at this
                omega
              have hprev_not_mem_0 : p.rev ∉ P.1.block 0 := by
                intro hr
                rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with hr | hr
                · exact absurd (congrArg Fin.val hr) (by simp [Fin.val_rev]; omega)
                · exact hp_ne_prev hr.symm
              exact noncrossing_mem P.1
                (Fin.lt_def.mpr (by rw [Fin.val_zero]; simp [Fin.val_rev]; omega))
                hprev_lt_p (Fin.lt_def.mpr (by dsimp only; omega))
                hp_mem hprev_mem hprev_not_mem_0
            have hcross_left : ∀ u v : Fin n, 1 ≤ u.val → u.val < p.val → p.val < v.val →
                v ∈ P.1.block u → False := by
              intro u v hu1 hup hpv huv
              apply noncrossing_mem P.1 (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
                (Fin.lt_def.mpr hup) (Fin.lt_def.mpr hpv) hp_mem huv
              intro hu0
              rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hu0
              rcases hu0 with hu | hu <;>
                exact absurd (congrArg Fin.val hu) (by (try rw [Fin.val_zero]); omega)
            have hcross_right : ∀ u v : Fin n, u.val < n - 1 - p.val →
                n - 1 - p.val < v.val → v.val < n - 1 → v ∈ P.1.block u → False := by
              intro u v huq hqv hvn1 huv
              exact hcross_left v.rev u.rev (by simp [Fin.val_rev]; omega)
                (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
                ((P.2.2.2 v u).mp (block_symm P.1 huv))
            apply Subtype.ext
            apply nc_ext_mem
            intro u v
            rw [symInnerPair_mem_block]
            simp only [symInnerRel, restrictSymSS, restrictInterval_mem_block]
            have hu_lt := u.isLt
            have hv_lt := v.isLt
            constructor
            · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ |
                ⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩)
              · have hum : u ∈ P.1.block 0 := by
                  rcases hu with h | h
                  · have hu_eq : u = 0 := Fin.ext (by simpa using h)
                    rw [hu_eq]; exact P.1.mem_block_self 0
                  · have hu_eq : u = p := Fin.ext (by omega)
                    rw [hu_eq]; exact hp_mem
                have hvm : v ∈ P.1.block 0 := by
                  rcases hv with h | h
                  · have hv_eq : v = 0 := Fin.ext (by simpa using h)
                    rw [hv_eq]; exact P.1.mem_block_self 0
                  · have hv_eq : v = p := Fin.ext (by omega)
                    rw [hv_eq]; exact hp_mem
                exact block_trans P.1 (block_symm P.1 hum) hvm
              · have hum : u ∈ P.1.block p.rev := by
                  rcases hu with h | h
                  · have hu_eq : u = p.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                    rw [hu_eq]; exact P.1.mem_block_self _
                  · have hu_eq : u = ⟨n - 1, by omega⟩ := Fin.ext h
                    rw [hu_eq]; exact hprev_mem
                have hvm : v ∈ P.1.block p.rev := by
                  rcases hv with h | h
                  · have hv_eq : v = p.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                    rw [hv_eq]; exact P.1.mem_block_self _
                  · have hv_eq : v = ⟨n - 1, by omega⟩ := Fin.ext h
                    rw [hv_eq]; exact hprev_mem
                exact block_trans P.1 (block_symm P.1 hum) hvm
              · have hueq : (⟨1 + (u.val - 1), by omega⟩ : Fin n) = u :=
                  Fin.ext (by simp; omega)
                have hveq : (⟨1 + (v.val - 1), by omega⟩ : Fin n) = v :=
                  Fin.ext (by simp; omega)
                rwa [hueq, hveq] at huv
              · have hueq : (⟨p.val + 1 + (u.val - (p.val + 1 - 1 + 1)), by omega⟩ : Fin n) =
                    u := Fin.ext (by simp; omega)
                have hveq : (⟨p.val + 1 + (v.val - (p.val + 1 - 1 + 1)), by omega⟩ : Fin n) =
                    v := Fin.ext (by simp; omega)
                rwa [hueq, hveq] at huv
              · have hueq : (⟨1 + (n - 2 - u.val), by omega⟩ : Fin n) = u.rev :=
                  Fin.ext (by simp [Fin.val_rev]; omega)
                have hveq : (⟨1 + (n - 2 - v.val), by omega⟩ : Fin n) = v.rev :=
                  Fin.ext (by simp [Fin.val_rev]; omega)
                rw [hueq, hveq] at huv
                exact (P.2.2.2 u v).mpr huv
            · intro huv
              by_cases hu0 : u.val = 0 ∨ u.val = p.val
              · have hum : u ∈ P.1.block 0 := by
                  rcases hu0 with h | h
                  · have hu_eq : u = 0 := Fin.ext (by simpa using h)
                    rw [hu_eq]; exact P.1.mem_block_self 0
                  · have hu_eq : u = p := Fin.ext h
                    rw [hu_eq]; exact hp_mem
                have hvm := block_trans P.1 hum huv
                rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hvm
                left
                refine ⟨by rcases hu0 with h | h <;> [left; right] <;> omega, ?_⟩
                rcases hvm with rfl | rfl
                · left; simp
                · right; omega
              · by_cases huq : u.val = n - 1 - p.val ∨ u.val = n - 1
                · have hum : u ∈ P.1.block p.rev := by
                    rcases huq with h | h
                    · have hu_eq : u = p.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                      rw [hu_eq]; exact P.1.mem_block_self _
                    · have hu_eq : u = ⟨n - 1, by omega⟩ := Fin.ext h
                      rw [hu_eq]; exact hprev_mem
                  have hvm := block_trans P.1 hum huv
                  rw [hprev_blk, Finset.mem_insert, Finset.mem_singleton] at hvm
                  right; left
                  refine ⟨by rcases huq with h | h <;> [left; right] <;> omega, ?_⟩
                  rcases hvm with rfl | rfl
                  · left; simp [Fin.val_rev]; omega
                  · right; simp
                · have hv0 : ¬ (v.val = 0 ∨ v.val = p.val) := by
                    rintro (h | h)
                    · have hv_eq : v = 0 := Fin.ext (by simpa using h)
                      have hum : u ∈ P.1.block 0 := by rw [← hv_eq]; exact block_symm P.1 huv
                      rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hum
                      rcases hum with rfl | rfl <;> simp at hu0
                    · have hv_eq : v = p := Fin.ext h
                      have hum : u ∈ P.1.block 0 := block_trans P.1 hp_mem
                        (by rw [← hv_eq]; exact block_symm P.1 huv)
                      rw [h0blk, Finset.mem_insert, Finset.mem_singleton] at hum
                      rcases hum with rfl | rfl <;> simp at hu0
                  have hvq : ¬ (v.val = n - 1 - p.val ∨ v.val = n - 1) := by
                    rintro (h | h)
                    · have hv_eq : v = p.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                      have hum : u ∈ P.1.block p.rev := by
                        rw [← hv_eq]; exact block_symm P.1 huv
                      rw [hprev_blk, Finset.mem_insert, Finset.mem_singleton] at hum
                      rcases hum with rfl | rfl
                      · simp only [Fin.val_rev] at huq; omega
                      · exfalso; apply huq; right; rfl
                    · have hv_eq : v = ⟨n - 1, by omega⟩ := Fin.ext h
                      have hum : u ∈ P.1.block p.rev := block_trans P.1 hprev_mem
                        (by rw [← hv_eq]; exact block_symm P.1 huv)
                      rw [hprev_blk, Finset.mem_insert, Finset.mem_singleton] at hum
                      rcases hum with rfl | rfl
                      · simp only [Fin.val_rev] at huq; omega
                      · exfalso; apply huq; right; rfl
                  by_cases hup : u.val < p.val
                  · have hvp : v.val < p.val := by
                      by_contra hge
                      exact hcross_left u v (by omega) hup (by omega) huv
                    right; right; left
                    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                    have hueq : (⟨1 + (u.val - 1), by omega⟩ : Fin n) = u :=
                      Fin.ext (by simp; omega)
                    have hveq : (⟨1 + (v.val - 1), by omega⟩ : Fin n) = v :=
                      Fin.ext (by simp; omega)
                    rwa [hueq, hveq]
                  · by_cases hu_mid : u.val < n - 1 - p.val
                    · have hvp : p.val < v.val := by
                        by_contra hle
                        exact hcross_left v u (by omega) (by omega) (by omega)
                          (block_symm P.1 huv)
                      have hv_mid : v.val < n - 1 - p.val := by
                        by_contra hge
                        exact hcross_right u v hu_mid (by omega) (by omega) huv
                      right; right; right; left
                      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                      have hueq :
                          (⟨p.val + 1 + (u.val - (p.val + 1 - 1 + 1)), by omega⟩ : Fin n) = u :=
                        Fin.ext (by simp; omega)
                      have hveq :
                          (⟨p.val + 1 + (v.val - (p.val + 1 - 1 + 1)), by omega⟩ : Fin n) = v :=
                        Fin.ext (by simp; omega)
                      rwa [hueq, hveq]
                    · have hvn : n - 1 - p.val < v.val := by
                        by_contra hle
                        exact hcross_right v u (by omega) (by omega) (by omega)
                          (block_symm P.1 huv)
                      right; right; right; right
                      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                      have hueq : (⟨1 + (n - 2 - u.val), by omega⟩ : Fin n) = u.rev :=
                        Fin.ext (by simp [Fin.val_rev]; omega)
                      have hveq : (⟨1 + (n - 2 - v.val), by omega⟩ : Fin n) = v.rev :=
                        Fin.ext (by simp [Fin.val_rev]; omega)
                      rw [hueq, hveq]
                      exact (P.2.2.2 u v).mp huv
      right_inv := fun
        | Sum.inl (false, Q) => by
          dsimp only
          have h0 : involutionOf (symEnds hn false Q).1 0 = 0 := by
            apply Fin.ext
            by_contra hne
            have hmem := involutionOf_mem_block (symEnds hn false Q).2.1 0
            rw [symEnds_mem_block] at hmem
            simp only [symEndsRel, Bool.false_eq_true, ↓reduceIte] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hne (by simpa using h)
            · exfalso; simp only [Fin.val_zero] at h; omega
            · exfalso; simp only [Fin.val_zero] at h; omega
          simp only [h0, ↓reduceDIte]
          refine congrArg Sum.inl (Prod.ext rfl (Subtype.ext (nc_ext_mem fun i j => ?_)))
          simp only [restrictSymSS, restrictInterval_mem_block, symEnds_mem_block,
            symEndsRel, Bool.false_eq_true, ↓reduceIte]
          have hi := i.isLt
          have hj := j.isLt
          have hi_eq : (⟨(⟨1 + i.val, by omega⟩ : Fin n).val - 1,
              by dsimp only; omega⟩ : Fin (n - 2)) = i :=
            Fin.ext (by simp)
          have hj_eq : (⟨(⟨1 + j.val, by omega⟩ : Fin n).val - 1,
              by dsimp only; omega⟩ : Fin (n - 2)) = j :=
            Fin.ext (by simp)
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩)
            · exfalso; omega
            · exfalso; omega
            · rwa [hi_eq, hj_eq] at h
          · intro h
            right; right
            refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
            rwa [hi_eq, hj_eq]
        | Sum.inl (true, Q) => by
          dsimp only
          have h0blk : (symEnds hn true Q).1.block 0 = {0, ⟨n - 1, by omega⟩} := by
            ext x
            rw [symEnds_mem_block, Finset.mem_insert, Finset.mem_singleton]
            simp only [symEndsRel, ↓reduceIte]
            constructor
            · rintro (⟨_, hx⟩ | ⟨h, _⟩)
              · rcases hx with hx | hx
                · left; exact Fin.ext (by simpa using hx)
                · right; exact Fin.ext hx
              · exfalso; simp only [Fin.val_zero] at h; omega
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inl (Fin.val_zero _), Or.inl (Fin.val_zero _)⟩
              · exact Or.inl ⟨Or.inl (Fin.val_zero _), Or.inr rfl⟩
          have hinv : involutionOf (symEnds hn true Q).1 0 = ⟨n - 1, by omega⟩ := by
            have hspec := involutionOf_spec (symEnds hn true Q).2.1 0
            rw [h0blk] at hspec
            by_contra hne
            have hin : (⟨n - 1, by omega⟩ : Fin n) ∈
                ({0, involutionOf (symEnds hn true Q).1 0} : Finset (Fin n)) := by
              rw [← hspec]; simp
            rw [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with h | h
            · exact absurd (congrArg Fin.val h) (by simp; omega)
            · exact hne h.symm
          have hinv0 : involutionOf (symEnds hn true Q).1 0 ≠ 0 := by
            rw [hinv]; exact Fin.ne_of_val_ne (by simp; omega)
          have hinv_last : (involutionOf (symEnds hn true Q).1 0).val = n - 1 := by
            rw [hinv]
          simp only [hinv0, hinv_last, ↓reduceDIte]
          refine congrArg Sum.inl (Prod.ext rfl (Subtype.ext (nc_ext_mem fun i j => ?_)))
          simp only [restrictSymSS, restrictInterval_mem_block, symEnds_mem_block,
            symEndsRel, ↓reduceIte]
          have hi := i.isLt
          have hj := j.isLt
          have hi_eq : (⟨(⟨1 + i.val, by omega⟩ : Fin n).val - 1,
              by dsimp only; omega⟩ : Fin (n - 2)) = i :=
            Fin.ext (by simp)
          have hj_eq : (⟨(⟨1 + j.val, by omega⟩ : Fin n).val - 1,
              by dsimp only; omega⟩ : Fin (n - 2)) = j :=
            Fin.ext (by simp)
          constructor
          · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
            · exfalso; omega
            · rwa [hi_eq, hj_eq] at h
          · intro h
            right
            refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
            rwa [hi_eq, hj_eq]
        | Sum.inr ⟨j, L, M⟩ => by
          dsimp only
          have hj_mem := Finset.mem_Icc.mp j.2
          have hj_mul : 2 * j.1 ≤ n := by omega
          have hp_lt : j.1 - 1 < n := by omega
          let p : Fin n := ⟨j.1 - 1, hp_lt⟩
          have h0blk : (symInnerPair j L M).1.block 0 = {0, p} := by
            ext x
            rw [symInnerPair_mem_block, Finset.mem_insert, Finset.mem_singleton]
            simp only [symInnerRel]
            constructor
            · rintro (⟨_, hx⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
              · rcases hx with hx | hx
                · left; exact Fin.ext (by simpa using hx)
                · right; exact Fin.ext hx
              · exfalso; simp only [Fin.val_zero] at h; omega
              · exfalso; simp only [Fin.val_zero] at h; omega
              · exfalso; simp only [Fin.val_zero] at h; omega
              · exfalso; simp only [Fin.val_zero] at h; omega
            · rintro (rfl | rfl)
              · exact Or.inl ⟨Or.inl (Fin.val_zero _), Or.inl (Fin.val_zero _)⟩
              · exact Or.inl ⟨Or.inl (Fin.val_zero _), Or.inr rfl⟩
          have hinv : involutionOf (symInnerPair j L M).1 0 = p := by
            have hspec := involutionOf_spec (symInnerPair j L M).2.1 0
            rw [h0blk] at hspec
            by_contra hne
            have hin : p ∈ ({0, involutionOf (symInnerPair j L M).1 0} : Finset (Fin n)) := by
              rw [← hspec]; simp
            rw [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with h | h
            · exact absurd (congrArg Fin.val h) (by simp [p]; omega)
            · exact hne h.symm
          have hinv0 : involutionOf (symInnerPair j L M).1 0 ≠ 0 := by
            rw [hinv]; exact Fin.ne_of_val_ne (by simp [p]; omega)
          have hinv_last : (involutionOf (symInnerPair j L M).1 0).val ≠ n - 1 := by
            rw [hinv]; dsimp [p]; omega
          simp only [hinv0, hinv_last, ↓reduceDIte]
          congr 1
          have hval_inv : (involutionOf (symInnerPair j L M).1 0).val = j.1 - 1 := by
            rw [hinv]
          have hj_eq : (⟨(involutionOf (symInnerPair j L M).1 0).val + 1,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :
              {j : ℕ // j ∈ Finset.Icc 3 (n / 2)}) = j := by
            apply Subtype.ext; dsimp; omega
          refine sigma_sym_ext hj_eq ?_ ?_ <;> intro u v
          · simp only [restrictInterval_mem_block, symInnerPair_mem_block, symInnerRel]
            have hu_lt := u.isLt
            have hv_lt := v.isLt
            have hu1 : (⟨1 + u.val - 1, by omega⟩ : Fin (j.1 - 2)) = ⟨u.val, by omega⟩ :=
              Fin.ext (by simp)
            have hv1 : (⟨1 + v.val - 1, by omega⟩ : Fin (j.1 - 2)) = ⟨v.val, by omega⟩ :=
              Fin.ext (by simp)
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
              · exfalso; omega
              · exfalso; omega
              · simpa [hu1, hv1] using h
              · exfalso; omega
              · exfalso; omega
            · intro h
              right; right; left
              refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
              simpa [hu1, hv1] using h
          · simp only [restrictSymSS, restrictInterval_mem_block,
              symInnerPair_mem_block, symInnerRel]
            have hu_lt := u.isLt
            have hv_lt := v.isLt
            have hu1 : (⟨(⟨(involutionOf (symInnerPair j L M).1 0).val + 1,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :
                {j : ℕ // j ∈ Finset.Icc 3 (n / 2)}).1 + u.val - (j.1 - 1 + 1),
                by dsimp only; rw [hval_inv]; omega⟩ :
                Fin (n - 2 * j.1)) = ⟨u.val, by omega⟩ :=
              Fin.ext (by dsimp only; rw [hval_inv]; omega)
            have hv1 : (⟨(⟨(involutionOf (symInnerPair j L M).1 0).val + 1,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ :
                {j : ℕ // j ∈ Finset.Icc 3 (n / 2)}).1 + v.val - (j.1 - 1 + 1),
                by dsimp only; rw [hval_inv]; omega⟩ :
                Fin (n - 2 * j.1)) = ⟨v.val, by omega⟩ :=
              Fin.ext (by dsimp only; rw [hval_inv]; omega)
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩ |
                ⟨⟨_, h⟩, _⟩ | ⟨_, _, h⟩ | ⟨⟨h, _⟩, _⟩)
              · exfalso; omega
              · exfalso; omega
              · exfalso; omega
              · simpa [hu1, hv1] using h
              · exfalso; omega
            · intro h
              right; right; right; left
              refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
              simpa [hu1, hv1] using h }

private lemma symmetricSecondaryStructureCount_rec_icc {n : ℕ} (hn : 3 ≤ n) :
    symmetricSecondaryStructureCount n =
      2 * symmetricSecondaryStructureCount (n - 2) +
        ∑ j ∈ Finset.Icc 3 (n / 2),
          secondaryStructureCount (j - 2) *
            symmetricSecondaryStructureCount (n - 2 * j) := by
  have h := Fintype.card_congr (symSSStepEquiv hn)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma] at h
  simp only [Fintype.card_prod, ← symmetricSecondaryStructureCount_eq_card,
    ← secondaryStructureCount_eq_card] at h
  rw [h]
  congr 1
  exact Finset.sum_coe_sort (Finset.Icc 3 (n / 2)) fun j =>
    secondaryStructureCount (j - 2) * symmetricSecondaryStructureCount (n - 2 * j)

private lemma secondaryStructureCount_le_two {n : ℕ} (hn : n ≤ 2) :
    secondaryStructureCount n = 1 := by
  rw [secondaryStructureCount]
  exact count_le_two _ (fun Q hQ => nc_ext_mem fun i j => by
    rw [block_eq_singleton_of_le_two hQ.2 hn i j, discreteNC_mem_block, eq_comm])
    ⟨(discreteNC_props n).1, (discreteNC_props n).2.1⟩

private lemma ss_zero : secondaryStructureCount 0 = 1 := secondaryStructureCount_le_two (by omega)
private lemma ss_one : secondaryStructureCount 1 = 1 := secondaryStructureCount_le_two (by omega)
private lemma ss_two : secondaryStructureCount 2 = 1 := secondaryStructureCount_le_two (by omega)

private lemma ss_three : secondaryStructureCount 3 = 2 := by
  rw [secondaryStructureCount_rec_icc (by omega), ss_two]
  have hIcc : Finset.Icc 3 3 = {3} := by decide
  rw [hIcc, Finset.sum_singleton, ss_one, ss_zero]

private lemma r_zero : symmetricSecondaryStructureCount 0 = 1 :=
  symmetricSecondaryStructureCount_le_two (by omega)
private lemma r_one : symmetricSecondaryStructureCount 1 = 1 :=
  symmetricSecondaryStructureCount_le_two (by omega)
private lemma r_two : symmetricSecondaryStructureCount 2 = 1 :=
  symmetricSecondaryStructureCount_le_two (by omega)

private lemma r_three : symmetricSecondaryStructureCount 3 = 2 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega), r_one]
  norm_num

private lemma r_four : symmetricSecondaryStructureCount 4 = 2 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega), r_two]
  norm_num

private lemma r_five : symmetricSecondaryStructureCount 5 = 4 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega), r_three]
  norm_num

private lemma r_six : symmetricSecondaryStructureCount 6 = 5 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega)]
  have hIcc : Finset.Icc 3 (6 / 2) = {3} := by decide
  rw [hIcc, Finset.sum_singleton]
  norm_num [r_four, r_zero, ss_one]

private lemma r_seven : symmetricSecondaryStructureCount 7 = 9 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega)]
  have hIcc : Finset.Icc 3 (7 / 2) = {3} := by decide
  rw [hIcc, Finset.sum_singleton]
  norm_num [r_five, r_one, ss_one]

private lemma r_eight : symmetricSecondaryStructureCount 8 = 12 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega)]
  have hIcc : Finset.Icc 3 (8 / 2) = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num [r_six, r_two, r_zero, ss_one, ss_two]

private lemma r_nine : symmetricSecondaryStructureCount 9 = 21 := by
  rw [symmetricSecondaryStructureCount_rec_icc (by omega)]
  have hIcc : Finset.Icc 3 (9 / 2) = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num [r_seven, r_three, r_one, ss_one, ss_two]

private lemma sum_Icc_three_top (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 3 n, f j = (∑ j ∈ Finset.Icc 3 (n - 1), f j) + f n := by
  rw [show Finset.Icc 3 n = insert n (Finset.Icc 3 (n - 1)) by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma r_prop_2_4_odd_step (n : ℕ) (hn : 4 ≤ n)
    (ih_lead : symmetricSecondaryStructureCount (2 * n - 1) =
      symmetricSecondaryStructureCount (2 * n - 2) +
        symmetricSecondaryStructureCount (2 * n - 3))
    (ih_sum : ∀ j ∈ Finset.Icc 3 (n - 1),
      symmetricSecondaryStructureCount (2 * n + 1 - 2 * j) =
        symmetricSecondaryStructureCount (2 * n - 2 * j) +
          symmetricSecondaryStructureCount (2 * n - 1 - 2 * j)) :
    symmetricSecondaryStructureCount (2 * n + 1) =
      symmetricSecondaryStructureCount (2 * n) +
        symmetricSecondaryStructureCount (2 * n - 1) := by
  have hR_2n1 := symmetricSecondaryStructureCount_rec_icc (n := 2 * n + 1) (by omega)
  have hR_2n := symmetricSecondaryStructureCount_rec_icc (n := 2 * n) (by omega)
  have hR_2nm1 := symmetricSecondaryStructureCount_rec_icc (n := 2 * n - 1) (by omega)
  rw [show (2 * n + 1) / 2 = n by omega] at hR_2n1
  rw [show (2 * n) / 2 = n by omega] at hR_2n
  rw [show (2 * n - 1) / 2 = n - 1 by omega] at hR_2nm1
  have hsum_eq :
      ∑ j ∈ Finset.Icc 3 (n - 1),
        secondaryStructureCount (j - 2) *
          symmetricSecondaryStructureCount (2 * n + 1 - 2 * j) =
      ∑ j ∈ Finset.Icc 3 (n - 1),
        secondaryStructureCount (j - 2) *
          symmetricSecondaryStructureCount (2 * n - 2 * j) +
      ∑ j ∈ Finset.Icc 3 (n - 1),
        secondaryStructureCount (j - 2) *
          symmetricSecondaryStructureCount (2 * n - 1 - 2 * j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih_sum j hj, mul_add]
  have htop1 : symmetricSecondaryStructureCount (2 * n + 1 - 2 * n) =
      symmetricSecondaryStructureCount (2 * n - 2 * n) := by
    rw [show 2 * n + 1 - 2 * n = 1 by omega, show 2 * n - 2 * n = 0 by omega, r_one, r_zero]
  rw [hR_2n1, hR_2n, hR_2nm1, sum_Icc_three_top n (by omega),
    sum_Icc_three_top n (by omega), hsum_eq, htop1,
    show 2 * n + 1 - 2 = 2 * n - 1 by omega,
    show 2 * n - 1 - 2 = 2 * n - 3 by omega, ih_lead]
  ring

private lemma r_prop_2_4_even_step (n : ℕ) (hn : 4 ≤ n)
    (ih_lead : (symmetricSecondaryStructureCount (2 * n - 2) : ℤ) =
      symmetricSecondaryStructureCount (2 * n - 3) +
        symmetricSecondaryStructureCount (2 * n - 4) -
        secondaryStructureCount (n - 2))
    (ih_sum : ∀ j ∈ Finset.Icc 3 (n - 1),
      (symmetricSecondaryStructureCount (2 * n - 2 * j) : ℤ) =
        symmetricSecondaryStructureCount (2 * n - 1 - 2 * j) +
          symmetricSecondaryStructureCount (2 * n - 2 - 2 * j) -
          secondaryStructureCount (n - 1 - j)) :
    (symmetricSecondaryStructureCount (2 * n) : ℤ) =
      symmetricSecondaryStructureCount (2 * n - 1) +
        symmetricSecondaryStructureCount (2 * n - 2) -
        secondaryStructureCount (n - 1) := by
  have hR_2n := symmetricSecondaryStructureCount_rec_icc (n := 2 * n) (by omega)
  have hR_2nm1 := symmetricSecondaryStructureCount_rec_icc (n := 2 * n - 1) (by omega)
  have hR_2nm2 := symmetricSecondaryStructureCount_rec_icc (n := 2 * n - 2) (by omega)
  rw [show (2 * n) / 2 = n by omega] at hR_2n
  rw [show (2 * n - 1) / 2 = n - 1 by omega] at hR_2nm1
  rw [show (2 * n - 2) / 2 = n - 1 by omega] at hR_2nm2
  have hS := secondaryStructureCount_rec_icc (n := n - 1) (by omega)
  have hsum_int :
      (∑ j ∈ Finset.Icc 3 (n - 1),
        (secondaryStructureCount (j - 2) : ℤ) *
          symmetricSecondaryStructureCount (2 * n - 1 - 2 * j)) +
      (∑ j ∈ Finset.Icc 3 (n - 1),
        (secondaryStructureCount (j - 2) : ℤ) *
          symmetricSecondaryStructureCount (2 * n - 2 - 2 * j)) -
      (∑ j ∈ Finset.Icc 3 (n - 1),
        (secondaryStructureCount (j - 2) : ℤ) *
          symmetricSecondaryStructureCount (2 * n - 2 * j)) =
      ∑ j ∈ Finset.Icc 3 (n - 1),
        (secondaryStructureCount (j - 2) : ℤ) *
          secondaryStructureCount (n - 1 - j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih_sum j hj]
    ring
  have hz2n : (symmetricSecondaryStructureCount (2 * n) : ℤ) =
      2 * symmetricSecondaryStructureCount (2 * n - 2) +
        (∑ j ∈ Finset.Icc 3 (n - 1),
          (secondaryStructureCount (j - 2) : ℤ) *
            symmetricSecondaryStructureCount (2 * n - 2 * j)) +
        secondaryStructureCount (n - 2) := by
    have := congrArg (Nat.cast (R := ℤ)) hR_2n
    rw [sum_Icc_three_top n (by omega)] at this
    push_cast at this
    rw [show 2 * n - 2 * n = 0 by omega, r_zero, Nat.cast_one, mul_one] at this
    linarith
  have hz2nm1 : (symmetricSecondaryStructureCount (2 * n - 1) : ℤ) =
      2 * symmetricSecondaryStructureCount (2 * n - 3) +
        ∑ j ∈ Finset.Icc 3 (n - 1),
          (secondaryStructureCount (j - 2) : ℤ) *
            symmetricSecondaryStructureCount (2 * n - 1 - 2 * j) := by
    have := congrArg (Nat.cast (R := ℤ)) hR_2nm1
    push_cast at this
    rw [show 2 * n - 1 - 2 = 2 * n - 3 by omega] at this
    exact this
  have hz2nm2 : (symmetricSecondaryStructureCount (2 * n - 2) : ℤ) =
      2 * symmetricSecondaryStructureCount (2 * n - 4) +
        ∑ j ∈ Finset.Icc 3 (n - 1),
          (secondaryStructureCount (j - 2) : ℤ) *
            symmetricSecondaryStructureCount (2 * n - 2 - 2 * j) := by
    have := congrArg (Nat.cast (R := ℤ)) hR_2nm2
    push_cast at this
    rw [show 2 * n - 2 - 2 = 2 * n - 4 by omega] at this
    exact this
  have hzS : (secondaryStructureCount (n - 1) : ℤ) =
      secondaryStructureCount (n - 2) +
        ∑ j ∈ Finset.Icc 3 (n - 1),
          (secondaryStructureCount (j - 2) : ℤ) *
            secondaryStructureCount (n - 1 - j) := by
    have := congrArg (Nat.cast (R := ℤ)) hS
    push_cast at this
    rw [show (n - 1) - 1 = n - 2 by omega] at this
    exact this
  have hlead' : (symmetricSecondaryStructureCount (2 * n - 3) : ℤ) +
      symmetricSecondaryStructureCount (2 * n - 4) -
      symmetricSecondaryStructureCount (2 * n - 2) =
      secondaryStructureCount (n - 2) := by
    linarith [ih_lead]
  have hdiff : (symmetricSecondaryStructureCount (2 * n - 1) : ℤ) +
      symmetricSecondaryStructureCount (2 * n - 2) -
      symmetricSecondaryStructureCount (2 * n) =
      secondaryStructureCount (n - 1) := by
    rw [hz2nm1, hz2nm2, hz2n]
    calc (2 * ↑(symmetricSecondaryStructureCount (2 * n - 3)) +
            ∑ j ∈ Finset.Icc 3 (n - 1),
              (secondaryStructureCount (j - 2) : ℤ) *
                symmetricSecondaryStructureCount (2 * n - 1 - 2 * j)) +
          (2 * ↑(symmetricSecondaryStructureCount (2 * n - 4)) +
            ∑ j ∈ Finset.Icc 3 (n - 1),
              (secondaryStructureCount (j - 2) : ℤ) *
                symmetricSecondaryStructureCount (2 * n - 2 - 2 * j)) -
          (2 * ↑(symmetricSecondaryStructureCount (2 * n - 2)) +
            (∑ j ∈ Finset.Icc 3 (n - 1),
              (secondaryStructureCount (j - 2) : ℤ) *
                symmetricSecondaryStructureCount (2 * n - 2 * j)) +
            ↑(secondaryStructureCount (n - 2)))
        = 2 * (↑(symmetricSecondaryStructureCount (2 * n - 3)) +
                ↑(symmetricSecondaryStructureCount (2 * n - 4)) -
                ↑(symmetricSecondaryStructureCount (2 * n - 2))) +
            ((∑ j ∈ Finset.Icc 3 (n - 1),
                (secondaryStructureCount (j - 2) : ℤ) *
                  symmetricSecondaryStructureCount (2 * n - 1 - 2 * j)) +
              (∑ j ∈ Finset.Icc 3 (n - 1),
                (secondaryStructureCount (j - 2) : ℤ) *
                  symmetricSecondaryStructureCount (2 * n - 2 - 2 * j)) -
              ∑ j ∈ Finset.Icc 3 (n - 1),
                (secondaryStructureCount (j - 2) : ℤ) *
                  symmetricSecondaryStructureCount (2 * n - 2 * j)) -
            ↑(secondaryStructureCount (n - 2)) := by ring
      _ = 2 * ↑(secondaryStructureCount (n - 2)) +
            ∑ j ∈ Finset.Icc 3 (n - 1),
              (secondaryStructureCount (j - 2) : ℤ) *
                secondaryStructureCount (n - 1 - j) -
            ↑(secondaryStructureCount (n - 2)) := by
            rw [hlead', hsum_int]
      _ = ↑(secondaryStructureCount (n - 1)) := by
            rw [hzS]; ring
  linarith [hdiff]

private lemma r_prop_2_4 : ∀ n, 1 ≤ n →
    symmetricSecondaryStructureCount (2 * n + 1) =
        symmetricSecondaryStructureCount (2 * n) +
          symmetricSecondaryStructureCount (2 * n - 1) ∧
      (symmetricSecondaryStructureCount (2 * n) : ℤ) =
        symmetricSecondaryStructureCount (2 * n - 1) +
          symmetricSecondaryStructureCount (2 * n - 2) - secondaryStructureCount (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
    · rw [Nat.mul_one, Nat.sub_self,
        congrArg symmetricSecondaryStructureCount (by decide : (2 : ℕ) + 1 = 3),
        congrArg symmetricSecondaryStructureCount (by decide : (2 : ℕ) - 1 = 1),
        congrArg symmetricSecondaryStructureCount (by decide : (2 : ℕ) - 2 = 0)]
      constructor
      · rw [r_three, r_two, r_one]
      · rw [r_two, r_one, r_zero, ss_zero]; norm_num
    · rw [congrArg symmetricSecondaryStructureCount (by decide : 2 * 2 + 1 = 5),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 2 = 4),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 2 - 1 = 3),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 2 - 2 = 2),
        congrArg secondaryStructureCount (by decide : (2 : ℕ) - 1 = 1)]
      constructor
      · rw [r_five, r_four, r_three]
      · rw [r_four, r_three, r_two, ss_one]; norm_num
    · rw [congrArg symmetricSecondaryStructureCount (by decide : 2 * 3 + 1 = 7),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 3 = 6),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 3 - 1 = 5),
        congrArg symmetricSecondaryStructureCount (by decide : 2 * 3 - 2 = 4),
        congrArg secondaryStructureCount (by decide : (3 : ℕ) - 1 = 2)]
      constructor
      · rw [r_seven, r_six, r_five]
      · rw [r_six, r_five, r_four, ss_two]; norm_num
    · have ih_n1 := ih (n - 1) (by omega) (by omega)
      have hlead1 := ih_n1.1
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
        show 2 * (n - 1) - 1 = 2 * n - 3 by omega,
        show 2 * (n - 1) = 2 * n - 2 by omega] at hlead1
      have hlead2 := ih_n1.2
      rw [show 2 * (n - 1) - 1 = 2 * n - 3 by omega,
        show 2 * (n - 1) - 2 = 2 * n - 4 by omega,
        show 2 * (n - 1) = 2 * n - 2 by omega,
        show (n - 1) - 1 = n - 2 by omega] at hlead2
      have hsum1 : ∀ j ∈ Finset.Icc 3 (n - 1),
          symmetricSecondaryStructureCount (2 * n + 1 - 2 * j) =
            symmetricSecondaryStructureCount (2 * n - 2 * j) +
              symmetricSecondaryStructureCount (2 * n - 1 - 2 * j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have ihm := (ih (n - j) (by omega) (by omega)).1
        rwa [show 2 * (n - j) + 1 = 2 * n + 1 - 2 * j by omega,
          show 2 * (n - j) - 1 = 2 * n - 1 - 2 * j by omega,
          show 2 * (n - j) = 2 * n - 2 * j by omega] at ihm
      have hsum2 : ∀ j ∈ Finset.Icc 3 (n - 1),
          (symmetricSecondaryStructureCount (2 * n - 2 * j) : ℤ) =
            symmetricSecondaryStructureCount (2 * n - 1 - 2 * j) +
              symmetricSecondaryStructureCount (2 * n - 2 - 2 * j) -
              secondaryStructureCount (n - 1 - j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have ihm := (ih (n - j) (by omega) (by omega)).2
        rwa [show 2 * (n - j) - 1 = 2 * n - 1 - 2 * j by omega,
          show 2 * (n - j) - 2 = 2 * n - 2 - 2 * j by omega,
          show 2 * (n - j) = 2 * n - 2 * j by omega,
          show (n - j) - 1 = n - 1 - j by omega] at ihm
      exact ⟨r_prop_2_4_odd_step n hn4 hlead1 hsum1, r_prop_2_4_even_step n hn4 hlead2 hsum2⟩

private lemma ss_four : secondaryStructureCount 4 = 4 := by
  rw [secondaryStructureCount_rec_icc (n := 4) (by omega)]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  rw [congrArg secondaryStructureCount (by decide : (4 : ℕ) - 1 = 3),
    congrArg secondaryStructureCount (by decide : (3 : ℕ) - 2 = 1),
    congrArg secondaryStructureCount (by decide : (4 : ℕ) - 3 = 1),
    congrArg secondaryStructureCount (by decide : (4 : ℕ) - 2 = 2),
    congrArg secondaryStructureCount (by decide : (4 : ℕ) - 4 = 0),
    ss_three, ss_one, ss_two, ss_zero]
  decide

private lemma r_ten : symmetricSecondaryStructureCount 10 = 29 := by
  have h := (r_prop_2_4 5 (by omega)).2
  rw [congrArg symmetricSecondaryStructureCount (by decide : 2 * 5 = 10),
    congrArg symmetricSecondaryStructureCount (by decide : 2 * 5 - 1 = 9),
    congrArg symmetricSecondaryStructureCount (by decide : 2 * 5 - 2 = 8),
    congrArg secondaryStructureCount (by decide : (5 : ℕ) - 1 = 4),
    r_nine, r_eight, ss_four] at h
  omega

private lemma r_list_10 :
    (List.range 10).map (fun n => symmetricSecondaryStructureCount (n + 1)) =
      [1, 1, 2, 2, 4, 5, 9, 12, 21, 29] := by
  have hr : (List.range 10).map (fun n => n + 1) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
  have hm : (List.range 10).map (fun n => symmetricSecondaryStructureCount (n + 1)) =
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ).map symmetricSecondaryStructureCount := by
    rw [← hr, List.map_map]; rfl
  rw [hm]
  simp only [List.map_cons, List.map_nil, r_one, r_two, r_three, r_four, r_five,
    r_six, r_seven, r_eight, r_nine, r_ten]

end Clause345

section Clause6

private def vertDepth {n : ℕ} (P : NoncrossingPartition (n + 1)) (k : ℕ) : ℕ :=
  (P.val.parts.filter fun B =>
    (∃ a ∈ B, a.val < k) ∧ (∃ b ∈ B, k < b.val) ∧ ∀ x ∈ B, x.val ≠ k).card

private lemma vertDepth_zero {n : ℕ} (P : NoncrossingPartition (n + 1)) :
    vertDepth P 0 = 0 := by
  unfold vertDepth
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ ⟨⟨a, _, ha⟩, _⟩
  omega

private lemma vertDepth_top {n : ℕ} (P : NoncrossingPartition (n + 1)) :
    vertDepth P n = 0 := by
  unfold vertDepth
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro B _ ⟨_, ⟨b, _, hb⟩, _⟩
  omega

private noncomputable def motzkinStepAt {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) (i : Fin n) : Fin 3 :=
  open Classical in
  if ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val then 2
  else if ∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val then 0
  else 1

private lemma nc_block_ne_of_adj {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) (i : Fin n) :
    P.1.block ⟨i.val, by omega⟩ ≠ P.1.block ⟨i.val + 1, by omega⟩ := by
  intro h
  have hv : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ∈ P.1.block ⟨i.val, by omega⟩ := by
    rw [h]
    exact P.1.mem_block_self _
  exact P.2 ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ rfl hv

private lemma nc_not_inc_and_dec {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) (i : Fin n)
    (hinc : ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val)
    (hdec : ∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val) : False := by
  rcases hinc with ⟨b, hb, hbi⟩
  rcases hdec with ⟨a, ha, hai⟩
  let u : Fin (n + 1) := ⟨i.val, by omega⟩
  let v : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have hne := nc_block_ne_of_adj P i
  refine P.1.2 ⟨a, u, v, b, Fin.lt_def.mpr hai, Fin.lt_def.mpr (by dsimp [u, v]; omega),
    Fin.lt_def.mpr hbi, ?_, ?_, ?_⟩
  · exact ((block_eq_iff_mem P.1 v a).mpr ha).symm
  · exact (block_eq_iff_mem P.1 u b).mpr hb
  · intro heq
    apply hne
    exact (((block_eq_iff_mem P.1 v a).mpr ha).trans heq).symm

private lemma vertDepth_step {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) (i : Fin n) :
    (vertDepth P.1 (i.val + 1) : ℤ) - (vertDepth P.1 i.val : ℤ) =
      motzkinStep (motzkinStepAt P i) := by
  classical
  let u : Fin (n + 1) := ⟨i.val, by omega⟩
  let v : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let Bu := P.1.block u
  let Bv := P.1.block v
  have hne : Bu ≠ Bv := nc_block_ne_of_adj P i
  let pred0 : Finset (Fin (n + 1)) → Prop := fun B =>
    (∃ a ∈ B, a.val < i.val) ∧ (∃ b ∈ B, i.val < b.val) ∧ ∀ x ∈ B, x.val ≠ i.val
  let pred1 : Finset (Fin (n + 1)) → Prop := fun B =>
    (∃ a ∈ B, a.val < i.val + 1) ∧
      (∃ b ∈ B, i.val + 1 < b.val) ∧ ∀ x ∈ B, x.val ≠ i.val + 1
  let Smid := P.1.val.parts.filter fun B => pred0 B ∧ B ≠ Bu ∧ B ≠ Bv
  have hBu0 : ¬ pred0 Bu := by
    intro ⟨_, _, hx⟩
    exact hx u (P.1.mem_block_self u) rfl
  have hBv1 : ¬ pred1 Bv := by
    intro ⟨_, _, hx⟩
    exact hx v (P.1.mem_block_self v) rfl
  have hmid_iff : ∀ B ∈ P.1.val.parts, B ≠ Bu → B ≠ Bv → (pred0 B ↔ pred1 B) := by
    intro B hB hB1 hB2
    have huB : u ∉ B := fun hu => hB1 (P.1.val.eq_of_mem_parts hB
      (P.1.block_mem_parts u) hu (P.1.mem_block_self u))
    have hvB : v ∉ B := fun hv => hB2 (P.1.val.eq_of_mem_parts hB
      (P.1.block_mem_parts v) hv (P.1.mem_block_self v))
    constructor
    · rintro ⟨⟨a, ha, hai⟩, ⟨b, hb, hbi⟩, hx⟩
      have hbv : b ≠ v := fun heq => hvB (heq ▸ hb)
      have hbval : i.val + 1 < b.val := by
        have hne_val : b.val ≠ i.val + 1 := fun h => hbv (Fin.ext h)
        omega
      refine ⟨⟨a, ha, by omega⟩, ⟨b, hb, hbval⟩, fun x hxB heq => ?_⟩
      exact hvB ((Fin.ext heq : x = v) ▸ hxB)
    · rintro ⟨⟨a, ha, hai⟩, ⟨b, hb, hbi⟩, hx⟩
      have hau : a ≠ u := fun heq => huB (heq ▸ ha)
      have haval : a.val < i.val := by
        have hne_val : a.val ≠ i.val := fun h => hau (Fin.ext h)
        omega
      refine ⟨⟨a, ha, haval⟩, ⟨b, hb, by omega⟩, fun x hxB heq => ?_⟩
      exact huB ((Fin.ext heq : x = u) ▸ hxB)
  have hBv0_iff : pred0 Bv ↔ ∃ a ∈ Bv, a.val < i.val := by
    constructor
    · rintro ⟨h, _, _⟩; exact h
    · intro h
      refine ⟨h, ⟨v, P.1.mem_block_self v, by dsimp [v]; omega⟩, fun x hx heq => ?_⟩
      have hxu : x = u := Fin.ext heq
      rw [hxu] at hx
      exact hne ((block_eq_iff_mem P.1 v u).mpr hx).symm
  have hBu1_iff : pred1 Bu ↔ ∃ b ∈ Bu, i.val + 1 < b.val := by
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro h
      refine ⟨⟨u, P.1.mem_block_self u, by dsimp [u]; omega⟩, h, fun x hx heq => ?_⟩
      have hxv : x = v := Fin.ext heq
      rw [hxv] at hx
      exact hne ((block_eq_iff_mem P.1 u v).mpr hx)
  have hnot_mid_Bu : Bu ∉ Smid := by simp [Smid]
  have hnot_mid_Bv : Bv ∉ Smid := by simp [Smid]
  have hcard0 : vertDepth P.1 i.val =
      Smid.card + (if ∃ a ∈ Bv, a.val < i.val then 1 else 0) := by
    unfold vertDepth
    change (P.1.val.parts.filter pred0).card = _
    by_cases hdec : ∃ a ∈ Bv, a.val < i.val
    · have hset : P.1.val.parts.filter pred0 = insert Bv Smid := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert, Smid]
        constructor
        · rintro ⟨hB, hp⟩
          by_cases hBv : B = Bv
          · exact Or.inl hBv
          · refine Or.inr ⟨hB, hp, ?_, hBv⟩
            intro rfl
            exact hBu0 hp
        · rintro (rfl | ⟨hB, hp, _⟩)
          · exact ⟨P.1.block_mem_parts v, hBv0_iff.mpr hdec⟩
          · exact ⟨hB, hp⟩
      rw [hset, Finset.card_insert_of_notMem hnot_mid_Bv]
      simp only [hdec, ↓reduceIte]
    · have hset : P.1.val.parts.filter pred0 = Smid := by
        ext B
        simp only [Finset.mem_filter, Smid]
        constructor
        · rintro ⟨hB, hp⟩
          refine ⟨hB, hp, ?_, ?_⟩
          · rintro rfl; exact hBu0 hp
          · rintro rfl; exact hdec (hBv0_iff.mp hp)
        · rintro ⟨hB, hp, _⟩; exact ⟨hB, hp⟩
      rw [hset]
      simp only [hdec, ↓reduceIte, add_zero]
  have hcard1 : vertDepth P.1 (i.val + 1) =
      Smid.card + (if ∃ b ∈ Bu, i.val + 1 < b.val then 1 else 0) := by
    unfold vertDepth
    change (P.1.val.parts.filter pred1).card = _
    by_cases hinc : ∃ b ∈ Bu, i.val + 1 < b.val
    · have hset : P.1.val.parts.filter pred1 = insert Bu Smid := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_insert, Smid]
        constructor
        · rintro ⟨hB, hp⟩
          by_cases hBu : B = Bu
          · exact Or.inl hBu
          · have hBv : B ≠ Bv := by rintro rfl; exact hBv1 hp
            exact Or.inr ⟨hB, (hmid_iff B hB hBu hBv).mpr hp, hBu, hBv⟩
        · rintro (rfl | ⟨hB, hp, hBu, hBv⟩)
          · exact ⟨P.1.block_mem_parts u, hBu1_iff.mpr hinc⟩
          · exact ⟨hB, (hmid_iff B hB hBu hBv).mp hp⟩
      rw [hset, Finset.card_insert_of_notMem hnot_mid_Bu]
      simp only [hinc, ↓reduceIte]
    · have hset : P.1.val.parts.filter pred1 = Smid := by
        ext B
        simp only [Finset.mem_filter, Smid]
        constructor
        · rintro ⟨hB, hp⟩
          have hBu : B ≠ Bu := by rintro rfl; exact hinc (hBu1_iff.mp hp)
          have hBv : B ≠ Bv := by rintro rfl; exact hBv1 hp
          exact ⟨hB, (hmid_iff B hB hBu hBv).mpr hp, hBu, hBv⟩
        · rintro ⟨hB, hp, hBu, hBv⟩
          exact ⟨hB, (hmid_iff B hB hBu hBv).mp hp⟩
      rw [hset]
      simp only [hinc, ↓reduceIte, add_zero]
  rw [hcard1, hcard0]
  unfold motzkinStepAt motzkinStep
  dsimp [Bu, Bv, u, v]
  by_cases hinc : ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val
  · have hdec : ¬ ∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val :=
      fun hd => nc_not_inc_and_dec P i hinc hd
    simp only [hinc, hdec, ↓reduceIte]
    norm_num
  · by_cases hdec : ∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val
    · simp only [hinc, hdec, ↓reduceIte]
      norm_num
    · simp only [hinc, hdec, ↓reduceIte]
      norm_num

private noncomputable def pathHeight {n : ℕ} (p : Fin n → Fin 3) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then motzkinStep (p i) else 0

private lemma pathHeight_zero {n : ℕ} (p : Fin n → Fin 3) : pathHeight p 0 = 0 := by
  simp [pathHeight]

private lemma pathHeight_succ {n : ℕ} (p : Fin n → Fin 3) {k : ℕ} (hk : k < n) :
    pathHeight p (k + 1) = pathHeight p k + motzkinStep (p ⟨k, hk⟩) := by
  unfold pathHeight
  have hsplit : (∑ i : Fin n, if i.val < k + 1 then motzkinStep (p i) else 0) =
      ∑ i : Fin n, ((if i.val < k then motzkinStep (p i) else 0) +
        if i.val = k then motzkinStep (p i) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hi
    have hval : i.val ≠ k := fun h => hi (Fin.ext h)
    simp [hval]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) hmem

private lemma pathHeight_top {n : ℕ} (p : Fin n → Fin 3) :
    pathHeight p n = ∑ i : Fin n, motzkinStep (p i) := by
  unfold pathHeight
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma pathHeight_motzkinStepAt {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) (k : ℕ) (hk : k ≤ n) :
    pathHeight (motzkinStepAt P) k = (vertDepth P.1 k : ℤ) := by
  induction k with
  | zero =>
    rw [pathHeight_zero, vertDepth_zero]; rfl
  | succ k ih =>
    rw [pathHeight_succ (motzkinStepAt P) (by omega), ih (by omega)]
    have hv := vertDepth_step P ⟨k, by omega⟩
    change (vertDepth P.1 (k + 1) : ℤ) - (vertDepth P.1 k : ℤ) =
      motzkinStep (motzkinStepAt P ⟨k, by omega⟩) at hv
    linarith

private lemma motzkinStepAt_isMotzkinPrefix {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) :
    IsMotzkinPrefix n 0 (motzkinStepAt P) := by
  constructor
  · intro m hm
    change 0 ≤ pathHeight (motzkinStepAt P) m
    rw [pathHeight_motzkinStepAt P m hm]
    exact Int.natCast_nonneg _
  · rw [← pathHeight_top, pathHeight_motzkinStepAt P n le_rfl, vertDepth_top]
    rfl

private def motzkinRel {n : ℕ} (p : Fin n → Fin 3) (x y : Fin (n + 1)) : Prop :=
  pathHeight p (min x y).val = pathHeight p (max x y).val ∧
  (∀ k : Fin (n + 1), min x y ≤ k → k ≤ max x y →
    pathHeight p (min x y).val ≤ pathHeight p k.val) ∧
  (∀ i : Fin n, (min x y).val ≤ i.val → i.val < (max x y).val →
    pathHeight p (min x y).val < pathHeight p i.val ∨ p i = 2)

private lemma motzkinRel_refl {n : ℕ} (p : Fin n → Fin 3) (x : Fin (n + 1)) :
    motzkinRel p x x := by
  simp only [motzkinRel, min_self, max_self]
  refine ⟨trivial, fun k h1 h2 => ?_, fun i h1 h2 => by omega⟩
  have hkx : k = x := le_antisymm h2 h1
  subst hkx
  exact le_rfl

private lemma motzkinRel_symm {n : ℕ} (p : Fin n → Fin 3) {x y : Fin (n + 1)}
    (h : motzkinRel p x y) : motzkinRel p y x := by
  simpa [motzkinRel, min_comm, max_comm] using h

private lemma motzkinRel_of_le {n : ℕ} (p : Fin n → Fin 3) {x y : Fin (n + 1)} (hxy : x ≤ y) :
    motzkinRel p x y ↔
      pathHeight p x.val = pathHeight p y.val ∧
      (∀ k : Fin (n + 1), x ≤ k → k ≤ y → pathHeight p x.val ≤ pathHeight p k.val) ∧
      (∀ i : Fin n, x.val ≤ i.val → i.val < y.val →
        pathHeight p x.val < pathHeight p i.val ∨ p i = 2) := by
  simp [motzkinRel, min_eq_left hxy, max_eq_right hxy]

private lemma motzkinRel_sub {n : ℕ} (p : Fin n → Fin 3) {a b c d : Fin (n + 1)}
    (hab : a ≤ b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hrel : motzkinRel p a b) (hc : pathHeight p c.val = pathHeight p a.val)
    (hd : pathHeight p d.val = pathHeight p a.val) :
    motzkinRel p c d := by
  rw [motzkinRel_of_le p hab] at hrel
  rw [motzkinRel_of_le p hcd]
  refine ⟨hc.trans hd.symm, fun k hck hkd => ?_, fun i hci hid => ?_⟩
  · rw [hc]; exact hrel.2.1 k (hac.trans hck) (hkd.trans hdb)
  · rw [hc]; exact hrel.2.2 i (le_trans hac hci) (lt_of_lt_of_le hid hdb)

private lemma motzkinRel_join {n : ℕ} (p : Fin n → Fin 3) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : motzkinRel p a b) (h2 : motzkinRel p b c) :
    motzkinRel p a c := by
  rw [motzkinRel_of_le p hab] at h1
  rw [motzkinRel_of_le p hbc] at h2
  rw [motzkinRel_of_le p (hab.trans hbc)]
  refine ⟨h1.1.trans h2.1, fun k hak hkc => ?_, fun i hai hic => ?_⟩
  · rcases le_total k b with hkb | hbk
    · exact h1.2.1 k hak hkb
    · rw [h1.1]; exact h2.2.1 k hbk hkc
  · rcases lt_or_ge i.val b.val with hib | hbi
    · exact h1.2.2 i hai hib
    · rw [h1.1]; exact h2.2.2 i hbi hic

private lemma motzkinRel_trans {n : ℕ} (p : Fin n → Fin 3) {x y z : Fin (n + 1)}
    (hxy : motzkinRel p x y) (hyz : motzkinRel p y z) : motzkinRel p x z := by
  suffices h : ∀ a b c : Fin (n + 1), a ≤ c →
      motzkinRel p a b → motzkinRel p b c → motzkinRel p a c by
    rcases le_total x z with hxz | hzx
    · exact h x y z hxz hxy hyz
    · exact motzkinRel_symm p (h z y x hzx (motzkinRel_symm p hyz) (motzkinRel_symm p hxy))
  intro a b c hac h1 h2
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact motzkinRel_join p hab hbc h1 h2
    · have h2' := motzkinRel_symm p h2
      rw [motzkinRel_of_le p hab] at h1
      rw [motzkinRel_of_le p hcb] at h2'
      have hca : pathHeight p c.val = pathHeight p a.val := h2'.1.trans h1.1.symm
      exact motzkinRel_sub p hab le_rfl hac hcb ((motzkinRel_of_le p hab).mpr h1) rfl hca
  · have hbc : b ≤ c := hba.trans hac
    have h1' := motzkinRel_symm p h1
    rw [motzkinRel_of_le p hba] at h1'
    rw [motzkinRel_of_le p hbc] at h2
    have hab_eq : pathHeight p a.val = pathHeight p b.val := h1'.1.symm
    have hcb_eq : pathHeight p c.val = pathHeight p b.val := h2.1.symm
    exact motzkinRel_sub p hbc hba hac le_rfl ((motzkinRel_of_le p hbc).mpr h2) hab_eq hcb_eq

private lemma motzkinRel_equivalence {n : ℕ} (p : Fin n → Fin 3) :
    Equivalence (motzkinRel p) :=
  ⟨motzkinRel_refl p, motzkinRel_symm p, motzkinRel_trans p⟩

private lemma motzkinRel_noncrossing {n : ℕ} (p : Fin n → Fin 3) (a b c d : Fin (n + 1))
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : motzkinRel p a c) (hbd : motzkinRel p b d) (hne : ¬ motzkinRel p a b) : False := by
  rw [motzkinRel_of_le p (hab.trans hbc).le] at hac
  rw [motzkinRel_of_le p (hbc.trans hcd).le] at hbd
  have h1 : pathHeight p a.val ≤ pathHeight p b.val := hac.2.1 b hab.le hbc.le
  have h2 : pathHeight p b.val ≤ pathHeight p c.val := hbd.2.1 c hbc.le hcd.le
  have hba : pathHeight p b.val = pathHeight p a.val := by omega
  apply hne
  exact motzkinRel_sub p (hab.trans hbc).le le_rfl hab.le hbc.le
    ((motzkinRel_of_le p (hab.trans hbc).le).mpr hac) rfl hba

private noncomputable def motzkinPathToNC {n : ℕ} (p : Fin n → Fin 3) :
    NoncrossingPartition (n + 1) :=
  open Classical in
  ncOfRel (motzkinRel p) (motzkinRel_equivalence p) (motzkinRel_noncrossing p)

private lemma motzkinPathToNC_sep {n : ℕ} (p : Fin n → Fin 3) :
    (motzkinPathToNC p).SeparatesAdjacent := by
  classical
  intro a b hba hb
  rw [motzkinPathToNC, ncOfRel_mem_block] at hb
  have hab : a ≤ b := Fin.le_def.mpr (by omega)
  rw [motzkinRel_of_le p hab] at hb
  have ha_lt : a.val < n := by omega
  rcases hb.2.2 ⟨a.val, ha_lt⟩ (by simp) (by dsimp; omega) with hlt | hp
  · exact absurd hlt (lt_irrefl _)
  · have hsucc := pathHeight_succ p ha_lt
    have hbval : b.val = a.val + 1 := hba
    rw [hbval, hsucc, hp] at hb
    unfold motzkinStep at hb
    omega

private lemma motzkinStep_le_one (s : Fin 3) : motzkinStep s ≤ 1 := by
  fin_cases s <;> simp [motzkinStep]

private lemma motzkinStep_ge_neg_one (s : Fin 3) : -1 ≤ motzkinStep s := by
  fin_cases s <;> simp [motzkinStep]

private lemma pathHeight_eq_of_unit_step_next {n : ℕ} (p : Fin n → Fin 3)
    {u v : ℕ} (huv : u < v) (hvn : v ≤ n)
    (htarget : ℤ) (hu : htarget < pathHeight p u) (hv : pathHeight p v ≤ htarget) :
    ∃ b : Fin (n + 1), u < b.val ∧ b.val ≤ v ∧ pathHeight p b.val = htarget ∧
      (∀ k : Fin (n + 1), u ≤ k.val → k.val < b.val → htarget < pathHeight p k.val) := by
  classical
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun b => u < b.val ∧ pathHeight p b.val ≤ htarget
  have hv_mem : (⟨v, by omega⟩ : Fin (n + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hv⟩
  let b := S.min' ⟨⟨v, by omega⟩, hv_mem⟩
  have hb_mem := Finset.mem_filter.mp (S.min'_mem ⟨⟨v, by omega⟩, hv_mem⟩)
  have hb_le : b ≤ ⟨v, by omega⟩ := Finset.min'_le S _ hv_mem
  have hmin : ∀ k : Fin (n + 1), u < k.val → k < b → htarget < pathHeight p k.val := by
    intro k hk hkb
    by_contra hle
    push Not at hle
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hle⟩
    exact absurd (Finset.min'_le S k hk_mem) (not_le_of_gt hkb)
  have hb_pos : 0 < b.val := by omega
  let bprev : Fin (n + 1) := ⟨b.val - 1, by omega⟩
  have hbprev_ge : u ≤ bprev.val := by dsimp [bprev]; omega
  have hbprev_gt : htarget < pathHeight p bprev.val := by
    rcases eq_or_lt_of_le hbprev_ge with heq | hlt
    · rw [← heq]; exact hu
    · exact hmin bprev hlt (Fin.lt_def.mpr (by dsimp [bprev]; omega))
  have hstep := pathHeight_succ p (k := bprev.val) (by
    have := Fin.le_def.mp hb_le
    dsimp at this
    dsimp [bprev]
    omega)
  have hb_val_eq : bprev.val + 1 = b.val := by dsimp [bprev]; omega
  rw [hb_val_eq] at hstep
  have hge := motzkinStep_ge_neg_one (p ⟨bprev.val, by
    have := Fin.le_def.mp hb_le; dsimp at this; dsimp [bprev]; omega⟩)
  have hbeq : pathHeight p b.val = htarget := by linarith [hb_mem.2.2]
  refine ⟨b, hb_mem.2.1, hb_le, hbeq, fun k huk hkb => ?_⟩
  rcases eq_or_lt_of_le huk with heq | hlt
  · rw [← heq]; exact hu
  · exact hmin k hlt (Fin.lt_def.mpr hkb)

private lemma pathHeight_eq_of_unit_step_prev {n : ℕ} (p : Fin n → Fin 3)
    {u v : ℕ} (huv : u < v) (hvn : v ≤ n)
    (htarget : ℤ) (hu : pathHeight p u ≤ htarget) (hv : htarget < pathHeight p v) :
    ∃ a : Fin (n + 1), u ≤ a.val ∧ a.val < v ∧ pathHeight p a.val = htarget ∧
      (∀ k : Fin (n + 1), a.val < k.val → k.val ≤ v → htarget < pathHeight p k.val) := by
  classical
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun a => a.val < v ∧ pathHeight p a.val ≤ htarget
  have hu_mem : (⟨u, by omega⟩ : Fin (n + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hu⟩
  let a := S.max' ⟨⟨u, by omega⟩, hu_mem⟩
  have ha_mem := Finset.mem_filter.mp (S.max'_mem ⟨⟨u, by omega⟩, hu_mem⟩)
  have ha_ge : ⟨u, by omega⟩ ≤ a := Finset.le_max' S _ hu_mem
  have hmax : ∀ k : Fin (n + 1), a < k → k.val < v → htarget < pathHeight p k.val := by
    intro k hak hkv
    by_contra hle
    push Not at hle
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv, hle⟩
    exact absurd (Finset.le_max' S k hk_mem) (not_le_of_gt hak)
  let anext : Fin (n + 1) := ⟨a.val + 1, by have := ha_mem.2.1; omega⟩
  have hanext_le : anext.val ≤ v := by dsimp [anext]; exact ha_mem.2.1
  have hanext_gt : htarget < pathHeight p anext.val := by
    rcases eq_or_lt_of_le hanext_le with heq | hlt
    · rw [heq]; exact hv
    · exact hmax anext (Fin.lt_def.mpr (by dsimp [anext]; omega)) hlt
  have hstep := pathHeight_succ p (k := a.val) (by have := ha_mem.2.1; omega)
  have hle := motzkinStep_le_one (p ⟨a.val, by have := ha_mem.2.1; omega⟩)
  have haeq : pathHeight p a.val = htarget := by
    change pathHeight p (a.val + 1) = _ at hstep
    dsimp [anext] at hanext_gt
    linarith [ha_mem.2.2]
  refine ⟨a, ha_ge, ha_mem.2.1, haeq, fun k hak hkv => ?_⟩
  rcases eq_or_lt_of_le hkv with heq | hlt
  · rw [heq]; exact hv
  · exact hmax k (Fin.lt_def.mpr hak) hlt

private lemma motzkinStepAt_motzkinPathToNC {n : ℕ} (p : Fin n → Fin 3)
    (hp : IsMotzkinPrefix n 0 p) :
    motzkinStepAt ⟨motzkinPathToNC p, motzkinPathToNC_sep p⟩ = p := by
  classical
  funext i
  let u : Fin (n + 1) := ⟨i.val, by omega⟩
  let v : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have hu_val : u.val = i.val := rfl
  have hv_val : v.val = i.val + 1 := rfl
  have hstep := pathHeight_succ p i.isLt
  have hu0 : 0 ≤ pathHeight p u.val := hp.1 u.val (by omega)
  have htop : pathHeight p n = 0 := by rw [pathHeight_top]; exact hp.2
  have hcases : p i = 0 ∨ p i = 1 ∨ p i = 2 := by omega
  rcases hcases with hp0 | hp1 | hp2
  · have hv_lt : pathHeight p v.val < pathHeight p u.val := by
      rw [hv_val, hu_val, hstep, hp0]; simp [motzkinStep]
    have hnot_inc : ¬ ∃ b ∈ (motzkinPathToNC p).block u, i.val + 1 < b.val := by
      rintro ⟨b, hb, hbi⟩
      rw [motzkinPathToNC, ncOfRel_mem_block] at hb
      have hub : u ≤ b := Fin.le_def.mpr (by omega)
      rw [motzkinRel_of_le p hub] at hb
      have hvu := hb.2.1 v (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
      omega
    have h0_le : pathHeight p 0 ≤ pathHeight p v.val := by
      rw [pathHeight_zero]
      exact hp.1 v.val (by omega)
    have h0u : 0 < u.val := by
      by_contra h0
      have hu_zero : u.val = 0 := by omega
      rw [hu_zero, pathHeight_zero] at hv_lt
      have hv_ge : 0 ≤ pathHeight p v.val := hp.1 v.val (by omega)
      omega
    obtain ⟨a, _, hau, ha_eq, ha_gt⟩ := pathHeight_eq_of_unit_step_prev p h0u
      (by omega) (pathHeight p v.val) h0_le hv_lt
    have ha_rel : motzkinRel p a v := by
      have hav : a ≤ v := Fin.le_def.mpr (by omega)
      rw [motzkinRel_of_le p hav]
      refine ⟨ha_eq, fun k hak hkv => ?_, fun j haj hjv => ?_⟩
      · rcases eq_or_lt_of_le (Fin.le_def.mp hak) with heq | hlt
        · rw [← heq, ha_eq]
        · rcases eq_or_lt_of_le (Fin.le_def.mp hkv) with heq2 | hlt2
          · rw [heq2, ha_eq]
          · rw [ha_eq]; exact (ha_gt k hlt (by omega)).le
      · rcases eq_or_lt_of_le haj with heq | hlt
        · right
          have hanext := ha_gt ⟨a.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hj_eq : j = ⟨a.val, by omega⟩ := Fin.ext heq.symm
          rw [hj_eq]
          have hstep_a := pathHeight_succ p (k := a.val) (by omega)
          have hdiff : 0 < motzkinStep (p ⟨a.val, by omega⟩) := by linarith [ha_eq, hanext]
          by_contra hpj
          have : motzkinStep (p ⟨a.val, by omega⟩) ≤ 0 := by
            have := Fin.isLt (p ⟨a.val, by omega⟩)
            unfold motzkinStep
            omega
          omega
        · left
          rw [ha_eq]
          rcases eq_or_lt_of_le (by omega : j.val ≤ u.val) with heq_ju | hlt_ju
          · rw [heq_ju]; exact hv_lt
          · exact ha_gt ⟨j.val, by omega⟩ (by dsimp; exact hlt) (by dsimp; omega)
    have hdec : ∃ a ∈ (motzkinPathToNC p).block v, a.val < i.val := by
      refine ⟨a, ?_, by omega⟩
      rw [motzkinPathToNC, ncOfRel_mem_block]
      exact motzkinRel_symm p ha_rel
    unfold motzkinStepAt
    dsimp only [u, v] at hnot_inc hdec
    simp only [hnot_inc, hdec, ↓reduceIte, hp0]
  · have hveq : pathHeight p v.val = pathHeight p u.val := by
      rw [hv_val, hu_val, hstep, hp1]; simp [motzkinStep]
    have hnot_inc : ¬ ∃ b ∈ (motzkinPathToNC p).block u, i.val + 1 < b.val := by
      rintro ⟨b, hb, hbi⟩
      rw [motzkinPathToNC, ncOfRel_mem_block] at hb
      rw [motzkinRel_of_le p (Fin.le_def.mpr (by omega))] at hb
      rcases hb.2.2 i (by omega) (by omega) with hlt | hp2
      · exact absurd hlt (lt_irrefl _)
      · rw [hp1] at hp2; exact absurd hp2 (by decide)
    have hnot_dec : ¬ ∃ a ∈ (motzkinPathToNC p).block v, a.val < i.val := by
      rintro ⟨a, ha, hai⟩
      rw [motzkinPathToNC, ncOfRel_mem_block] at ha
      have hav : motzkinRel p a v := motzkinRel_symm p ha
      rw [motzkinRel_of_le p (Fin.le_def.mpr (by omega))] at hav
      rcases hav.2.2 i (by omega) (by omega) with hlt | hp2
      · have heqa : pathHeight p a.val = pathHeight p i.val := by
          rw [hav.1, hv_val, hveq, hu_val]
        omega
      · rw [hp1] at hp2; exact absurd hp2 (by decide)
    unfold motzkinStepAt
    dsimp only [u, v] at hnot_inc hnot_dec
    simp only [hnot_inc, hnot_dec, ↓reduceIte, hp1]
  · have hv_gt : pathHeight p u.val < pathHeight p v.val := by
      rw [hv_val, hu_val, hstep, hp2]; simp [motzkinStep]
    have hv_lt_n : v.val < n := by
      by_contra hge
      have hvn : v.val = n := by omega
      rw [hvn, htop] at hv_gt
      omega
    have hle_n : pathHeight p n ≤ pathHeight p u.val := by rw [htop]; exact hu0
    obtain ⟨b, hvb, hbn, hb_eq, hb_gt⟩ := pathHeight_eq_of_unit_step_next p hv_lt_n le_rfl
      (pathHeight p u.val) hv_gt hle_n
    have hub : motzkinRel p u b := by
      have hle_ub : u ≤ b := Fin.le_def.mpr (by omega)
      rw [motzkinRel_of_le p hle_ub]
      refine ⟨hb_eq.symm, fun k huk hkb => ?_, fun j huj hjb => ?_⟩
      · rcases eq_or_lt_of_le (Fin.le_def.mp huk) with heq | hlt
        · rw [heq]
        · rcases eq_or_lt_of_le (Fin.le_def.mp hkb) with heq2 | hlt2
          · rw [heq2, hb_eq]
          · exact (hb_gt k (by omega) hlt2).le
      · rcases eq_or_lt_of_le huj with heq | hlt
        · right
          have hj_eq : j = i := Fin.ext (by omega)
          rw [hj_eq, hp2]
        · left
          exact hb_gt ⟨j.val, by omega⟩ (by dsimp; omega) hjb
    have hinc : ∃ b ∈ (motzkinPathToNC p).block u, i.val + 1 < b.val := by
      refine ⟨b, ?_, by omega⟩
      rw [motzkinPathToNC, ncOfRel_mem_block]
      exact hub
    unfold motzkinStepAt
    dsimp only [u] at hinc
    simp only [hinc, ↓reduceIte, hp2]

private lemma mem_block_imp_motzkinRel {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent})
    {u v : Fin (n + 1)} (huv : u < v) (hmem : v ∈ P.1.block u) :
    motzkinRel (motzkinStepAt P) u v := by
  classical
  let B := P.1.block u
  let pred : ℕ → Finset (Fin (n + 1)) → Prop := fun m C =>
    (∃ a ∈ C, a.val < m) ∧ (∃ b ∈ C, m < b.val) ∧ ∀ x ∈ C, x.val ≠ m
  have hsub : ∀ k : Fin (n + 1), u ≤ k → k ≤ v →
      P.1.val.parts.filter (pred u.val) ⊆ P.1.val.parts.filter (pred k.val) := by
    intro k huk hkv C hC
    rw [Finset.mem_filter] at hC ⊢
    rcases hC with ⟨hCp, ⟨a, ha, hau⟩, ⟨b, hb, hub⟩, hx⟩
    have hCB : C ≠ B := by
      rintro rfl
      exact hx u (P.1.mem_block_self u) rfl
    have block_eq_of_mem : ∀ {x : Fin (n + 1)}, x ∈ C → P.1.block x = C := fun {x} hxC =>
      P.1.val.eq_of_mem_parts (P.1.block_mem_parts x) hCp (P.1.mem_block_self x) hxC
    have hbv : v < b := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hCB (P.1.val.eq_of_mem_parts hCp (P.1.block_mem_parts u) hb hmem)
      · have hbu : u < b := Fin.lt_def.mpr hub
        have hCa := block_eq_of_mem ha
        have hCb := block_eq_of_mem hb
        exact P.1.2 ⟨a, u, b, v, Fin.lt_def.mpr hau, hbu, hlt,
          hCa.trans hCb.symm, (block_eq_iff_mem P.1 u v).mpr hmem,
          fun heq => hCB ((heq.symm.trans hCa).symm)⟩
    have hkC : ∀ x ∈ C, x.val ≠ k.val := by
      intro x hxC hxk
      have hxk_eq : x = k := Fin.ext hxk
      subst hxk_eq
      rcases eq_or_lt_of_le huk with rfl | huk_lt
      · exact hx u hxC rfl
      · rcases eq_or_lt_of_le hkv with rfl | hkv_lt
        · exact hCB (P.1.val.eq_of_mem_parts hCp (P.1.block_mem_parts u) hxC hmem)
        · have hCa := block_eq_of_mem ha
          have hCx := block_eq_of_mem hxC
          exact P.1.2 ⟨a, u, x, v, Fin.lt_def.mpr hau, huk_lt, hkv_lt,
            hCa.trans hCx.symm, (block_eq_iff_mem P.1 u v).mpr hmem,
            fun heq => hCB ((heq.symm.trans hCa).symm)⟩
    exact ⟨hCp, ⟨a, ha, lt_of_lt_of_le hau huk⟩,
      ⟨b, hb, lt_of_le_of_lt hkv hbv⟩, hkC⟩
  have hv_sub : P.1.val.parts.filter (pred v.val) ⊆ P.1.val.parts.filter (pred u.val) := by
    intro C hC
    rw [Finset.mem_filter] at hC ⊢
    rcases hC with ⟨hCp, ⟨a, ha, hav⟩, ⟨b, hb, hvb⟩, hx⟩
    have hCB : C ≠ B := by
      rintro rfl
      exact hx v hmem rfl
    have block_eq_of_mem : ∀ {x : Fin (n + 1)}, x ∈ C → P.1.block x = C := fun {x} hxC =>
      P.1.val.eq_of_mem_parts (P.1.block_mem_parts x) hCp (P.1.mem_block_self x) hxC
    have hau : a < u := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hCB (block_eq_of_mem ha).symm
      · have hCa := block_eq_of_mem ha
        have hCb := block_eq_of_mem hb
        exact P.1.2 ⟨u, a, v, b, hlt, Fin.lt_def.mpr hav, Fin.lt_def.mpr hvb,
          (block_eq_iff_mem P.1 u v).mpr hmem, hCa.trans hCb.symm,
          fun heq => by
            change P.1.block u = P.1.block a at heq
            exact hCB (hCa.symm.trans heq.symm)⟩
    have hx_u : ∀ x ∈ C, x.val ≠ u.val := by
      intro x hxC hxu
      have hx_eq : x = u := Fin.ext hxu
      rw [hx_eq] at hxC
      exact hCB (block_eq_of_mem hxC).symm
    exact ⟨hCp, ⟨a, ha, hau⟩, ⟨b, hb, lt_trans huv hvb⟩, hx_u⟩
  have huv_eq_filter : P.1.val.parts.filter (pred u.val) = P.1.val.parts.filter (pred v.val) :=
    Finset.Subset.antisymm (hsub v huv.le le_rfl) hv_sub
  rw [motzkinRel_of_le _ huv.le]
  rw [pathHeight_motzkinStepAt P u.val (by omega), pathHeight_motzkinStepAt P v.val (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · unfold vertDepth; rw [huv_eq_filter]
  · intro k huk hkv
    rw [pathHeight_motzkinStepAt P k.val (by omega)]
    exact Int.ofNat_le.mpr (Finset.card_le_card (hsub k huk hkv))
  · intro i hui hiv
    let k : Fin (n + 1) := ⟨i.val, by omega⟩
    have hk_val : k.val = i.val := rfl
    by_cases hkB : k ∈ B
    · right
      have hkv_ne : v.val ≠ k.val + 1 := fun h =>
        P.2 k v h ((block_eq_iff_mem P.1 k v).mp
          ((block_eq_iff_mem P.1 u k).mpr hkB |> fun heq => heq.symm.trans
            ((block_eq_iff_mem P.1 u v).mpr hmem)))
      have hkv_lt : i.val + 1 < v.val := by omega
      unfold motzkinStepAt
      have hmem_k : v ∈ P.1.block ⟨i.val, by omega⟩ := by
        have hku : P.1.block k = P.1.block u := (block_eq_iff_mem P.1 u k).mpr hkB |>.symm
        change v ∈ P.1.block k
        rw [hku]
        exact hmem
      simp [show ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val from
        ⟨v, hmem_k, hkv_lt⟩]
    · left
      rw [pathHeight_motzkinStepAt P i.val (by omega)]
      apply Int.ofNat_lt.mpr
      have hss : P.1.val.parts.filter (pred u.val) ⊂ P.1.val.parts.filter (pred k.val) := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub k hui (by dsimp [k]; omega), fun heq => ?_⟩
        have hB_in : B ∈ P.1.val.parts.filter (pred k.val) := by
          rw [Finset.mem_filter]
          have huk_lt : u.val < k.val := by
            by_contra hle
            have : k = u := Fin.ext (by dsimp [k] at hle ⊢; omega)
            rw [this] at hkB
            exact hkB (P.1.mem_block_self u)
          refine ⟨P.1.block_mem_parts u, ⟨u, P.1.mem_block_self u, huk_lt⟩,
            ⟨v, hmem, hiv⟩, fun x hxB hxk => ?_⟩
          exact hkB ((Fin.ext hxk : x = k) ▸ hxB)
        rw [← heq, Finset.mem_filter] at hB_in
        exact hB_in.2.2.2 u (P.1.mem_block_self u) rfl
      exact Finset.card_lt_card hss

private lemma motzkinRel_imp_mem_block {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) :
    ∀ d : ℕ, ∀ u v : Fin (n + 1), v.val - u.val = d → u < v →
      motzkinRel (motzkinStepAt P) u v → v ∈ P.1.block u := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u v hd huv hrel
    rw [motzkinRel_of_le _ huv.le] at hrel
    have hstep0 : motzkinStepAt P ⟨u.val, by omega⟩ = 2 := by
      rcases hrel.2.2 ⟨u.val, by omega⟩ le_rfl huv with hlt | hp2
      · exact absurd hlt (lt_irrefl _)
      · exact hp2
    have hinc : ∃ b ∈ P.1.block u, u.val + 1 < b.val := by
      unfold motzkinStepAt at hstep0
      by_cases h : ∃ b ∈ P.1.block ⟨u.val, by omega⟩, u.val + 1 < b.val
      · exact h
      · simp [h] at hstep0
        split_ifs at hstep0 <;> simp_all
    let S : Finset (Fin (n + 1)) := (P.1.block u).filter fun b => u < b
    have hS_ne : S.Nonempty := by
      rcases hinc with ⟨b, hb, hbi⟩
      exact ⟨b, Finset.mem_filter.mpr ⟨hb, Fin.lt_def.mpr (by omega)⟩⟩
    let w := S.min' hS_ne
    have hw_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hw_le_v : w ≤ v := by
      by_contra hvw
      push Not at hvw
      have hvw_val : v < w := hvw
      let pred : ℕ → Finset (Fin (n + 1)) → Prop := fun m C =>
        (∃ a ∈ C, a.val < m) ∧ (∃ b ∈ C, m < b.val) ∧ ∀ x ∈ C, x.val ≠ m
      have hB_in : P.1.block u ∈ P.1.val.parts.filter (pred v.val) := by
        rw [Finset.mem_filter]
        refine ⟨P.1.block_mem_parts u, ⟨u, P.1.mem_block_self u, huv⟩,
          ⟨w, hw_mem.1, hvw_val⟩, fun x hxB hxv => ?_⟩
        have hx_eq : x = v := Fin.ext hxv
        rw [hx_eq] at hxB
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hxB, huv⟩
        exact absurd (Finset.min'_le S v hvS) (not_le_of_gt hvw_val)
      have hsub : P.1.val.parts.filter (pred u.val) ⊆ P.1.val.parts.filter (pred v.val) := by
        intro C hC
        rw [Finset.mem_filter] at hC ⊢
        rcases hC with ⟨hCp, ⟨a, ha, hau⟩, ⟨b, hb, hub⟩, hx⟩
        have hCB : C ≠ P.1.block u := by
          rintro rfl
          exact hx u (P.1.mem_block_self u) rfl
        have hbw : w < b := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hCB (P.1.val.eq_of_mem_parts hCp (P.1.block_mem_parts u) hb hw_mem.1)
          · have hCa : P.1.block a = C :=
              P.1.val.eq_of_mem_parts (P.1.block_mem_parts a) hCp (P.1.mem_block_self a) ha
            have hCb : P.1.block b = C :=
              P.1.val.eq_of_mem_parts (P.1.block_mem_parts b) hCp (P.1.mem_block_self b) hb
            exact P.1.2 ⟨a, u, b, w, Fin.lt_def.mpr hau, Fin.lt_def.mpr hub, hlt,
              hCa.trans hCb.symm, (block_eq_iff_mem P.1 u w).mpr hw_mem.1,
              fun heq => hCB ((heq.symm.trans hCa).symm)⟩
        have hvC : ∀ x ∈ C, x.val ≠ v.val := by
          intro x hxC hxv
          have hx_eq : x = v := Fin.ext hxv
          subst hx_eq
          have hCa : P.1.block a = C :=
            P.1.val.eq_of_mem_parts (P.1.block_mem_parts a) hCp (P.1.mem_block_self a) ha
          have hCx : P.1.block x = C :=
            P.1.val.eq_of_mem_parts (P.1.block_mem_parts x) hCp (P.1.mem_block_self x) hxC
          exact P.1.2 ⟨a, u, x, w, Fin.lt_def.mpr hau, huv, hvw_val,
            hCa.trans hCx.symm, (block_eq_iff_mem P.1 u w).mpr hw_mem.1,
            fun heq => hCB ((heq.symm.trans hCa).symm)⟩
        exact ⟨hCp, ⟨a, ha, lt_trans hau huv⟩, ⟨b, hb, lt_trans hvw_val hbw⟩, hvC⟩
      have hss : P.1.val.parts.filter (pred u.val) ⊂ P.1.val.parts.filter (pred v.val) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
        rw [← heq, Finset.mem_filter] at hB_in
        exact hB_in.2.2.2 u (P.1.mem_block_self u) rfl
      have hlt : vertDepth P.1 u.val < vertDepth P.1 v.val := Finset.card_lt_card hss
      have heq0 := hrel.1
      rw [pathHeight_motzkinStepAt P u.val (by omega),
        pathHeight_motzkinStepAt P v.val (by omega)] at heq0
      omega
    rcases eq_or_lt_of_le hw_le_v with rfl | hwv
    · exact hw_mem.1
    · have hrel_uw := mem_block_imp_motzkinRel P hw_mem.2 hw_mem.1
      rw [motzkinRel_of_le _ hw_mem.2.le] at hrel_uw
      have hrel_wv : motzkinRel (motzkinStepAt P) w v :=
        motzkinRel_sub (motzkinStepAt P) huv.le hw_mem.2.le hwv.le le_rfl
          ((motzkinRel_of_le _ huv.le).mpr hrel) hrel_uw.1.symm hrel.1.symm
      have hv_in_w := ih (v.val - w.val) (by omega) w v rfl hwv hrel_wv
      exact block_trans P.1 hw_mem.1 hv_in_w

private lemma motzkinPathToNC_motzkinStepAt {n : ℕ}
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) :
    motzkinPathToNC (motzkinStepAt P) = P.1 := by
  apply nc_ext_mem
  intro u v
  rw [motzkinPathToNC, ncOfRel_mem_block]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact ⟨fun h => motzkinRel_imp_mem_block P (v.val - u.val) u v rfl huv h,
      fun h => mem_block_imp_motzkinRel P huv h⟩
  · exact ⟨fun _ => P.1.mem_block_self u, fun _ => motzkinRel_refl _ u⟩
  · constructor
    · intro h
      exact block_symm P.1 (motzkinRel_imp_mem_block P (u.val - v.val) v u rfl hvu
        (motzkinRel_symm _ h))
    · intro h
      exact motzkinRel_symm _ (mem_block_imp_motzkinRel P hvu (block_symm P.1 h))

private noncomputable def motzkinPathEquiv (n : ℕ) :
    {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent} ≃
      {p : Fin n → Fin 3 // IsMotzkinPrefix n 0 p} where
  toFun P := ⟨motzkinStepAt P, motzkinStepAt_isMotzkinPrefix P⟩
  invFun p := ⟨motzkinPathToNC p.1, motzkinPathToNC_sep p.1⟩
  left_inv P := Subtype.ext (motzkinPathToNC_motzkinStepAt P)
  right_inv p := Subtype.ext (motzkinStepAt_motzkinPathToNC p.1 p.2)

private lemma motzkinStep_rev (s : Fin 3) : motzkinStep s.rev = - motzkinStep s := by
  fin_cases s <;> decide

private lemma pathHeight_rev {n : ℕ} (p : Fin n → Fin 3)
    (hp0 : ∑ i : Fin n, motzkinStep (p i) = 0)
    (hsym : ∀ i : Fin n, p i.rev = (p i).rev)
    (k : ℕ) (hk : k ≤ n) :
    pathHeight p (n - k) = pathHeight p k := by
  have h1 : pathHeight p (n - k) +
      ∑ i : Fin n, (if n - k ≤ i.val then motzkinStep (p i) else 0) =
      ∑ i : Fin n, motzkinStep (p i) := by
    unfold pathHeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have h2 : ∑ i : Fin n, (if n - k ≤ i.val then motzkinStep (p i) else 0) =
      - pathHeight p k := by
    unfold pathHeight
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, hsym i, motzkinStep_rev]
    split_ifs with hA hB hC
    · ring
    · exfalso; omega
    · exfalso; omega
    · ring
  rw [h2, hp0] at h1
  linarith

private lemma motzkinRel_rev {n : ℕ} (p : Fin n → Fin 3) (hp : IsMotzkinPrefix n 0 p)
    (hsym : ∀ i : Fin n, p i.rev = (p i).rev) (x y : Fin (n + 1)) :
    motzkinRel p x.rev y.rev ↔ motzkinRel p x y := by
  have hfwd : ∀ u v : Fin (n + 1), u ≤ v → motzkinRel p u v → motzkinRel p u.rev v.rev := by
    intro u v hle huv
    have hle_rev : v.rev ≤ u.rev := Fin.le_def.mpr (by simp [Fin.val_rev]; omega)
    rw [motzkinRel_of_le p hle] at huv
    apply motzkinRel_symm p
    rw [motzkinRel_of_le p hle_rev]
    have hhr : ∀ k : Fin (n + 1), pathHeight p k.rev.val = pathHeight p k.val := by
      intro k
      have hk : k.rev.val = n - k.val := by simp [Fin.val_rev]
      rw [hk]
      exact pathHeight_rev p hp.2 hsym k.val (by omega)
    have hvu_rev : pathHeight p v.rev.val = pathHeight p u.rev.val := by
      rw [hhr v, hhr u]; exact huv.1.symm
    refine ⟨hvu_rev, fun k hvk hku => ?_, fun j hvj hju => ?_⟩
    · rw [hhr v]
      have hvk_val : v.rev.val ≤ k.val := Fin.le_def.mp hvk
      have hku_val : k.val ≤ u.rev.val := Fin.le_def.mp hku
      rw [Fin.val_rev] at hvk_val hku_val
      have hk' : u ≤ k.rev ∧ k.rev ≤ v :=
        ⟨Fin.le_def.mpr (by rw [Fin.val_rev]; omega),
         Fin.le_def.mpr (by rw [Fin.val_rev]; omega)⟩
      rw [← hhr k, ← huv.1]
      exact huv.2.1 k.rev hk'.1 hk'.2
    · rw [hhr v, ← huv.1]
      have hjn : j.val < n := j.isLt
      let j' : Fin n := j.rev
      have hjv' : v.rev.val ≤ j.val := hvj
      have hju' : j.val < u.rev.val := hju
      rw [Fin.val_rev] at hjv' hju'
      have hj'_range : u.val ≤ j'.val ∧ j'.val < v.val := by
        dsimp [j']; omega
      by_cases hlt : pathHeight p u.val < pathHeight p j.val
      · exact Or.inl hlt
      · right
        have hj_le : pathHeight p j.val ≤ pathHeight p u.val := by omega
        have hj_ge : pathHeight p u.val ≤ pathHeight p j.val := by
          let kj : Fin (n + 1) := ⟨j.val, by omega⟩
          have := huv.2.1 kj.rev
            (Fin.le_def.mpr (by dsimp [kj]; omega))
            (Fin.le_def.mpr (by dsimp [kj]; omega))
          rw [hhr kj] at this
          exact this
        have hjeq : pathHeight p j.val = pathHeight p u.val := le_antisymm hj_le hj_ge
        have hj'_succ : pathHeight p (j'.val + 1) = pathHeight p j.val := by
          have : j'.val + 1 = n - j.val := by dsimp [j']; omega
          rw [this]
          exact pathHeight_rev p hp.2 hsym j.val (by omega)
        by_cases hgt : pathHeight p u.val < pathHeight p j'.val
        · have hstep_j' := pathHeight_succ p j'.isLt
          rw [hj'_succ, hjeq] at hstep_j'
          have hneg : motzkinStep (p j') < 0 := by linarith
          have hpj' : p j' = 0 := by
            have := Fin.isLt (p j')
            unfold motzkinStep at hneg
            omega
          have heqj : j = j'.rev := by dsimp [j']; simp
          rw [heqj, hsym j', hpj']
          decide
        · exfalso
          have hgt_j' : pathHeight p j'.val ≤ pathHeight p u.val := not_lt.mp hgt
          have hpj'_2 : p j' = 2 := by
            rcases huv.2.2 j' hj'_range.1 hj'_range.2 with hbad | hp2
            · exact absurd hbad (not_lt.mpr hgt_j')
            · exact hp2
          have hstep_j' := pathHeight_succ p j'.isLt
          rw [hj'_succ, hjeq, hpj'_2] at hstep_j'
          unfold motzkinStep at hstep_j'
          have h2 : ((2 : Fin 3) : ℤ) = 2 := rfl
          rw [h2] at hstep_j'
          have : pathHeight p j'.val = pathHeight p u.val - 1 := by linarith
          have hj'_ge : pathHeight p u.val ≤ pathHeight p j'.val := by
            let kj' : Fin (n + 1) := ⟨j'.val, by omega⟩
            exact huv.2.1 kj' (Fin.le_def.mpr hj'_range.1) (Fin.le_def.mpr hj'_range.2.le)
          omega
  have hsymm_dir : ∀ u v : Fin (n + 1), motzkinRel p u v → motzkinRel p u.rev v.rev := by
    intro u v huv
    rcases le_total u v with hle | hle
    · exact hfwd u v hle huv
    · exact motzkinRel_symm p (hfwd v u hle (motzkinRel_symm p huv))
  exact ⟨fun hrev => by simpa [Fin.rev_rev] using hsymm_dir x.rev y.rev hrev, hsymm_dir x y⟩

private lemma motzkinPathEquiv_symm (n : ℕ)
    (P : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent}) :
    P.1.IsSymmetric ↔
      ∀ i : Fin n, (motzkinPathEquiv n P).1 i.rev = ((motzkinPathEquiv n P).1 i).rev := by
  constructor
  · intro hsym i
    change motzkinStepAt P i.rev = (motzkinStepAt P i).rev
    unfold motzkinStepAt
    have hi_lt : i.val < n := i.isLt
    have hir_lt : i.rev.val < n := i.rev.isLt
    let u : Fin (n + 1) := ⟨i.val, by omega⟩
    let v : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hri : i.rev.val = n - (i.val + 1) := by rw [Fin.val_rev]
    have hu_rev : u.rev = ⟨i.rev.val + 1, by omega⟩ :=
      Fin.ext (by dsimp [u]; omega)
    have hv_rev : v.rev = ⟨i.rev.val, by omega⟩ :=
      Fin.ext (by dsimp [v]; omega)
    have hinc_iff :
        (∃ b ∈ P.1.block ⟨i.rev.val, by omega⟩, i.rev.val + 1 < b.val) ↔
        (∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val) := by
      constructor
      · rintro ⟨b, hb, hbi⟩
        rw [hri] at hbi
        refine ⟨b.rev, ?_, by rw [Fin.val_rev]; omega⟩
        rw [← hv_rev] at hb
        exact (hsym v b.rev).mpr (by simpa using hb)
      · rintro ⟨a, ha, hai⟩
        refine ⟨a.rev, ?_, by simp only [Fin.val_rev]; omega⟩
        rw [← hv_rev]
        exact (hsym v a).mp (by simpa using ha)
    have hdec_iff :
        (∃ a ∈ P.1.block ⟨i.rev.val + 1, by omega⟩, a.val < i.rev.val) ↔
        (∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val) := by
      constructor
      · rintro ⟨a, ha, hai⟩
        rw [hri] at hai
        refine ⟨a.rev, ?_, by rw [Fin.val_rev]; omega⟩
        rw [← hu_rev] at ha
        exact (hsym u a.rev).mpr (by simpa using ha)
      · rintro ⟨b, hb, hbi⟩
        refine ⟨b.rev, ?_, by simp only [Fin.val_rev]; omega⟩
        rw [← hu_rev]
        exact (hsym u b).mp (by simpa using hb)
    by_cases hincR : ∃ b ∈ P.1.block ⟨i.rev.val, by omega⟩, i.rev.val + 1 < b.val
    · have hdecL := hinc_iff.mp hincR
      have hnot_incL : ¬ ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val :=
        fun h => nc_not_inc_and_dec P i h hdecL
      simp only [hincR, hnot_incL, hdecL, ↓reduceIte]
      rfl
    · have hnot_decL : ¬ ∃ a ∈ P.1.block ⟨i.val + 1, by omega⟩, a.val < i.val :=
        fun h => hincR (hinc_iff.mpr h)
      by_cases hdecR : ∃ a ∈ P.1.block ⟨i.rev.val + 1, by omega⟩, a.val < i.rev.val
      · have hincL := hdec_iff.mp hdecR
        simp only [hincR, hdecR, hincL, ↓reduceIte]
        rfl
      · have hnot_incL : ¬ ∃ b ∈ P.1.block ⟨i.val, by omega⟩, i.val + 1 < b.val :=
          fun h => hdecR (hdec_iff.mpr h)
        simp only [hincR, hdecR, hnot_incL, hnot_decL, ↓reduceIte]
        rfl
  · intro hsym
    have heqP : P = (motzkinPathEquiv n).symm (motzkinPathEquiv n P) :=
      ((motzkinPathEquiv n).left_inv P).symm
    have h1 : P.1 = motzkinPathToNC (motzkinPathEquiv n P).1 := congrArg Subtype.val heqP
    rw [h1]
    intro i j
    rw [motzkinPathToNC, ncOfRel_mem_block, ncOfRel_mem_block]
    exact (motzkinRel_rev _ (motzkinStepAt_isMotzkinPrefix P) hsym i j).symm

private abbrev MotzkinPath (n : ℕ) : Type :=
  {p : Fin n → Fin 3 // IsMotzkinPrefix n 0 p}

private def combineMotzkin {n : ℕ} (k : Fin n)
    (L : Fin k.val → Fin 3) (R : Fin (n - 1 - k.val) → Fin 3) :
    Fin (n + 1) → Fin 3 := fun i =>
  if h0 : i.val = 0 then 2
  else if hL : i.val ≤ k.val then L ⟨i.val - 1, by have := k.isLt; omega⟩
  else if h1 : i.val = k.val + 1 then 0
  else R ⟨i.val - (k.val + 2), by have := i.isLt; have := k.isLt; omega⟩

private lemma combineMotzkin_zero {n : ℕ} (k : Fin n) (L : Fin k.val → Fin 3)
    (R : Fin (n - 1 - k.val) → Fin 3) :
    combineMotzkin k L R 0 = 2 := by
  unfold combineMotzkin
  simp only [Fin.val_zero, ↓reduceDIte]

private lemma combineMotzkin_left {n : ℕ} (k : Fin n) (L : Fin k.val → Fin 3)
    (R : Fin (n - 1 - k.val) → Fin 3) {i : Fin (n + 1)} (hi0 : i.val ≠ 0)
    (hiL : i.val ≤ k.val) :
    combineMotzkin k L R i = L ⟨i.val - 1, by omega⟩ := by
  unfold combineMotzkin
  simp only [hi0, hiL, ↓reduceDIte]

private lemma combineMotzkin_mid {n : ℕ} (k : Fin n) (L : Fin k.val → Fin 3)
    (R : Fin (n - 1 - k.val) → Fin 3) {i : Fin (n + 1)} (hi : i.val = k.val + 1) :
    combineMotzkin k L R i = 0 := by
  unfold combineMotzkin
  have h0 : i.val ≠ 0 := by omega
  have hL : ¬ (i.val ≤ k.val) := by omega
  simp only [h0, hL, ↓reduceDIte]
  simp only [hi, ↓reduceDIte]

private lemma combineMotzkin_right {n : ℕ} (k : Fin n) (L : Fin k.val → Fin 3)
    (R : Fin (n - 1 - k.val) → Fin 3) {i : Fin (n + 1)} (hi : k.val + 1 < i.val) :
    combineMotzkin k L R i = R ⟨i.val - (k.val + 2), by have := i.isLt; omega⟩ := by
  unfold combineMotzkin
  have h0 : i.val ≠ 0 := by omega
  have hL : ¬ (i.val ≤ k.val) := by omega
  have h1 : i.val ≠ k.val + 1 := by omega
  simp only [h0, hL, h1, ↓reduceDIte]

private lemma pathHeight_combine_le {n : ℕ} (k : Fin n)
    (L : Fin k.val → Fin 3) (R : Fin (n - 1 - k.val) → Fin 3)
    (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ k.val + 1) :
    pathHeight (combineMotzkin k L R) m = 1 + pathHeight L (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with rfl | hm_pos
    · rw [pathHeight_succ _ (by omega), pathHeight_zero, pathHeight_zero]
      simp [combineMotzkin, motzkinStep]
    · rw [pathHeight_succ _ (by omega), ih hm_pos (by omega),
        show m + 1 - 1 = (m - 1) + 1 by omega, pathHeight_succ L (by omega)]
      have hstep : combineMotzkin k L R ⟨m, by omega⟩ = L ⟨m - 1, by omega⟩ := by
        unfold combineMotzkin
        have h0 : m ≠ 0 := by omega
        have hL : m ≤ k.val := by omega
        simp only [h0, hL, ↓reduceDIte]
      rw [hstep]
      ring

private lemma pathHeight_combine_ge {n : ℕ} (k : Fin n)
    (L : Fin k.val → Fin 3) (R : Fin (n - 1 - k.val) → Fin 3)
    (hL0 : pathHeight L k.val = 0)
    (m : ℕ) (hm1 : k.val + 2 ≤ m) (hm2 : m ≤ n + 1) :
    pathHeight (combineMotzkin k L R) m = pathHeight R (m - (k.val + 2)) := by
  have hbase : pathHeight (combineMotzkin k L R) (k.val + 2) = 0 := by
    rw [pathHeight_succ _ (by omega),
      pathHeight_combine_le k L R (k.val + 1) (by omega) le_rfl]
    simp only [Nat.add_sub_cancel, hL0]
    have hstep : combineMotzkin k L R ⟨k.val + 1, by omega⟩ = 0 := by
      unfold combineMotzkin
      have h1 : k.val + 1 ≠ 0 := by omega
      have h2 : ¬ (k.val + 1 ≤ k.val) := by omega
      simp only [h1, h2, ↓reduceDIte]
    rw [hstep]
    decide
  have key : ∀ t : ℕ, k.val + 2 + t ≤ n + 1 →
      pathHeight (combineMotzkin k L R) (k.val + 2 + t) = pathHeight R t := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa [pathHeight_zero] using hbase
    | succ t ih =>
      intro ht
      rw [show k.val + 2 + (t + 1) = (k.val + 2 + t) + 1 by omega,
        pathHeight_succ _ (by omega), ih (by omega), pathHeight_succ R (by omega)]
      have hstep : combineMotzkin k L R ⟨k.val + 2 + t, by omega⟩ = R ⟨t, by omega⟩ := by
        unfold combineMotzkin
        have h1 : k.val + 2 + t ≠ 0 := by omega
        have h2 : ¬ (k.val + 2 + t ≤ k.val) := by omega
        have h3 : k.val + 2 + t ≠ k.val + 1 := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega
      rw [hstep]
  have h := key (m - (k.val + 2)) (by omega)
  rwa [show k.val + 2 + (m - (k.val + 2)) = m by omega] at h

private lemma isMotzkinPrefix_combine {n : ℕ} (k : Fin n)
    (L : MotzkinPath k.val) (R : MotzkinPath (n - 1 - k.val)) :
    IsMotzkinPrefix (n + 1) 0 (combineMotzkin k L.1 R.1) := by
  have hL0 : pathHeight L.1 k.val = 0 := by rw [pathHeight_top]; exact L.2.2
  have hR0 : pathHeight R.1 (n - 1 - k.val) = 0 := by rw [pathHeight_top]; exact R.2.2
  constructor
  · intro m hm
    change 0 ≤ pathHeight (combineMotzkin k L.1 R.1) m
    rcases (by omega : m = 0 ∨ (1 ≤ m ∧ m ≤ k.val + 1) ∨ k.val + 2 ≤ m) with
      rfl | ⟨hm1, hm2⟩ | hm1
    · rw [pathHeight_zero]
    · rw [pathHeight_combine_le k L.1 R.1 m hm1 hm2]
      have := L.2.1 (m - 1) (by omega)
      change 0 ≤ pathHeight L.1 (m - 1) at this
      omega
    · rw [pathHeight_combine_ge k L.1 R.1 hL0 m hm1 hm]
      have := R.2.1 (m - (k.val + 2)) (by omega)
      change 0 ≤ pathHeight R.1 (m - (k.val + 2)) at this
      exact this
  · rw [← pathHeight_top, pathHeight_combine_ge k L.1 R.1 hL0 (n + 1) (by omega) le_rfl]
    rw [show n + 1 - (k.val + 2) = n - 1 - k.val by omega]
    exact hR0

private lemma isMotzkinPrefix_tail_of_one {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 1) :
    IsMotzkinPrefix n 0 (fun i : Fin n => p.1 i.succ) := by
  have hph : ∀ m ≤ n, pathHeight (fun i : Fin n => p.1 i.succ) m = pathHeight p.1 (m + 1) := by
    intro m hm
    induction m with
    | zero =>
      rw [pathHeight_zero, pathHeight_succ p.1 (Nat.zero_lt_succ n), pathHeight_zero]
      change 0 = 0 + motzkinStep (p.1 0)
      rw [hp0]
      decide
    | succ m ih =>
      rw [pathHeight_succ _ (by omega), ih (by omega)]
      conv_rhs => rw [pathHeight_succ p.1 (by omega)]
      rfl
  constructor
  · intro m hm
    change 0 ≤ pathHeight (fun i : Fin n => p.1 i.succ) m
    rw [hph m hm]
    exact p.2.1 (m + 1) (by omega)
  · rw [← pathHeight_top, hph n le_rfl, pathHeight_top]
    exact p.2.2

private lemma isMotzkinPrefix_cons_one {n : ℕ} (q : MotzkinPath n) :
    IsMotzkinPrefix (n + 1) 0 (Fin.cons 1 q.1) := by
  have hph : ∀ m ≤ n, pathHeight (Fin.cons 1 q.1) (m + 1) = pathHeight q.1 m := by
    intro m hm
    induction m with
    | zero =>
      rw [pathHeight_succ _ (Nat.zero_lt_succ n), pathHeight_zero, pathHeight_zero]
      simp [Fin.cons, motzkinStep]
    | succ m ih =>
      rw [pathHeight_succ _ (by omega), ih (by omega), pathHeight_succ q.1 (by omega)]
      rfl
  constructor
  · intro m hm
    change 0 ≤ pathHeight (Fin.cons 1 q.1) m
    rcases m with _ | m
    · rw [pathHeight_zero]
    · rw [hph m (by omega)]
      exact q.2.1 m (by omega)
  · rw [← pathHeight_top, hph n le_rfl, pathHeight_top]
    exact q.2.2

private lemma motzkinSplitTwo_ex {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    ∃ b : Fin (n + 2), 1 < b.val ∧ b.val ≤ n + 1 ∧ pathHeight p.1 b.val = 0 ∧
      (∀ t : Fin (n + 2), 1 ≤ t.val → t.val < b.val → 0 < pathHeight p.1 t.val) := by
  have hph1 : pathHeight p.1 1 = 1 := by
    rw [pathHeight_succ p.1 (Nat.zero_lt_succ n), pathHeight_zero]
    change 0 + motzkinStep (p.1 0) = 1
    rw [hp0]
    decide
  have hn_pos : 1 < n + 1 := by
    by_contra hle
    have hn0 : n = 0 := by omega
    subst hn0
    have htop1 := p.2.2
    rw [← pathHeight_top, hph1] at htop1
    norm_num at htop1
  have htop : pathHeight p.1 (n + 1) ≤ 0 := by rw [pathHeight_top, p.2.2]
  exact pathHeight_eq_of_unit_step_next p.1 hn_pos le_rfl 0 (by omega) htop

private noncomputable def motzkinFirstZero {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    Fin (n + 2) :=
  Classical.choose (motzkinSplitTwo_ex p hp0)

private lemma motzkinFirstZero_gt_one {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    1 < (motzkinFirstZero p hp0).val :=
  (Classical.choose_spec (motzkinSplitTwo_ex p hp0)).1

private lemma motzkinFirstZero_le {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    (motzkinFirstZero p hp0).val ≤ n + 1 :=
  (Classical.choose_spec (motzkinSplitTwo_ex p hp0)).2.1

private lemma motzkinFirstZero_eq_zero {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    pathHeight p.1 (motzkinFirstZero p hp0).val = 0 :=
  (Classical.choose_spec (motzkinSplitTwo_ex p hp0)).2.2.1

private lemma motzkinFirstZero_pos_before {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    ∀ t : Fin (n + 2), 1 ≤ t.val → t.val < (motzkinFirstZero p hp0).val →
      0 < pathHeight p.1 t.val :=
  (Classical.choose_spec (motzkinSplitTwo_ex p hp0)).2.2.2

private noncomputable def motzkinSplitTwo {n : ℕ} (p : MotzkinPath (n + 1)) (hp0 : p.1 0 = 2) :
    Σ k : Fin n, MotzkinPath k.val × MotzkinPath (n - 1 - k.val) := by
  have hph1 : pathHeight p.1 1 = 1 := by
    rw [pathHeight_succ p.1 (Nat.zero_lt_succ n), pathHeight_zero]
    change 0 + motzkinStep (p.1 0) = 1
    rw [hp0]
    decide
  let b := motzkinFirstZero p hp0
  have hb1 : 1 < b.val := motzkinFirstZero_gt_one p hp0
  have hbn : b.val ≤ n + 1 := motzkinFirstZero_le p hp0
  have hb0 : pathHeight p.1 b.val = 0 := motzkinFirstZero_eq_zero p hp0
  have hbgt := motzkinFirstZero_pos_before p hp0
  let k : Fin n := ⟨b.val - 2, by omega⟩
  have hkval : k.val = b.val - 2 := rfl
  have hL_ph : ∀ m ≤ k.val, pathHeight (fun j : Fin k.val => p.1 ⟨j.val + 1, by omega⟩) m =
      pathHeight p.1 (m + 1) - 1 := by
    intro m hm
    induction m with
    | zero => rw [pathHeight_zero, hph1]; norm_num
    | succ m ih =>
      rw [pathHeight_succ _ (by omega), ih (by omega)]
      conv_rhs => rw [pathHeight_succ p.1 (by omega)]
      ring
  have hL : IsMotzkinPrefix k.val 0 (fun j : Fin k.val => p.1 ⟨j.val + 1, by omega⟩) := by
    constructor
    · intro m hm
      change 0 ≤ pathHeight _ m
      rw [hL_ph m hm]
      rcases m with _ | m
      · rw [hph1]; norm_num
      · rw [hkval] at hm
        have hlt_b : m + 2 < b.val := by omega
        have hpos := hbgt ⟨m + 2, by omega⟩ (by dsimp; omega) (by dsimp; exact hlt_b)
        dsimp at hpos
        rw [show m + 1 + 1 = m + 2 by omega]
        omega
    · rw [← pathHeight_top, hL_ph k.val le_rfl]
      have hsucc := pathHeight_succ p.1 (k := k.val + 1) (by rw [hkval]; omega)
      have hkv : k.val + 1 + 1 = b.val := by omega
      rw [hkv, hb0] at hsucc
      have hge := motzkinStep_ge_neg_one (p.1 ⟨k.val + 1, by rw [hkval]; omega⟩)
      have hgt1 := hbgt ⟨k.val + 1, by rw [hkval]; omega⟩ (by dsimp; omega)
        (by dsimp; rw [hkval]; omega)
      dsimp at hgt1
      omega
  have hR_ph : ∀ m ≤ n - 1 - k.val,
      pathHeight (fun j : Fin (n - 1 - k.val) => p.1 ⟨k.val + 2 + j.val, by omega⟩) m =
        pathHeight p.1 (k.val + 2 + m) := by
    intro m hm
    induction m with
    | zero =>
      rw [pathHeight_zero, show k.val + 2 + 0 = b.val by omega, hb0]
    | succ m ih =>
      rw [pathHeight_succ _ (by omega), ih (by omega),
        show k.val + 2 + (m + 1) = (k.val + 2 + m) + 1 by omega, pathHeight_succ p.1 (by omega)]
  have hR : IsMotzkinPrefix (n - 1 - k.val) 0
      (fun j : Fin (n - 1 - k.val) => p.1 ⟨k.val + 2 + j.val, by omega⟩) := by
    constructor
    · intro m hm
      change 0 ≤ pathHeight _ m
      rw [hR_ph m hm]
      exact p.2.1 (k.val + 2 + m) (by omega)
    · rw [← pathHeight_top, hR_ph (n - 1 - k.val) le_rfl,
        show k.val + 2 + (n - 1 - k.val) = n + 1 by omega, pathHeight_top]
      exact p.2.2
  exact ⟨k, ⟨fun j => p.1 ⟨j.val + 1, by omega⟩, hL⟩,
    ⟨fun j => p.1 ⟨k.val + 2 + j.val, by omega⟩, hR⟩⟩

private lemma motzkinPrefix_zero_ne {n : ℕ} (p : MotzkinPath (n + 1)) : p.1 0 ≠ 0 := by
  intro h0
  have h1 := p.2.1 1 (by omega)
  change 0 ≤ pathHeight p.1 1 at h1
  rw [pathHeight_succ p.1 (Nat.zero_lt_succ n), pathHeight_zero] at h1
  change 0 ≤ 0 + motzkinStep (p.1 0) at h1
  rw [h0] at h1
  unfold motzkinStep at h1
  omega

private lemma motzkinPair_heq {n : ℕ} {k₁ k₂ : Fin n} (hk : k₁ = k₂)
    (L₁ : MotzkinPath k₁.val) (R₁ : MotzkinPath (n - 1 - k₁.val))
    (L₂ : MotzkinPath k₂.val) (R₂ : MotzkinPath (n - 1 - k₂.val))
    (hL : ∀ j : Fin k₁.val, L₁.1 j = L₂.1 ⟨j.val, by rw [← hk]; exact j.isLt⟩)
    (hR : ∀ j : Fin (n - 1 - k₁.val),
      R₁.1 j = R₂.1 ⟨j.val, by rw [← hk]; exact j.isLt⟩) :
    HEq (L₁, R₁) (L₂, R₂) := by
  subst hk
  rw [heq_iff_eq]
  exact Prod.ext (Subtype.ext (funext hL)) (Subtype.ext (funext hR))

private noncomputable def motzkinPrefixStepEquiv (n : ℕ) :
    MotzkinPath (n + 1) ≃
      MotzkinPath n ⊕ Σ k : Fin n, MotzkinPath k.val × MotzkinPath (n - 1 - k.val) where
  toFun p :=
    open Classical in
    if h1 : p.1 0 = 1 then
      Sum.inl ⟨fun i => p.1 i.succ, isMotzkinPrefix_tail_of_one p h1⟩
    else
      Sum.inr (motzkinSplitTwo p (by
        have h0 := motzkinPrefix_zero_ne p
        have := Fin.isLt (p.1 0)
        omega))
  invFun
    | Sum.inl q => ⟨Fin.cons 1 q.1, isMotzkinPrefix_cons_one q⟩
    | Sum.inr ⟨k, L, R⟩ => ⟨combineMotzkin k L.1 R.1, isMotzkinPrefix_combine k L R⟩
  left_inv p := by
    classical
    dsimp only
    by_cases h1 : p.1 0 = 1
    · simp only [h1, ↓reduceDIte]
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [h1]
      · intro j; simp
    · simp only [h1, ↓reduceDIte]
      apply Subtype.ext
      have hp2 : p.1 0 = 2 := by
        have h0 := motzkinPrefix_zero_ne p
        have := Fin.isLt (p.1 0)
        omega
      dsimp only [motzkinSplitTwo]
      let b := motzkinFirstZero p hp2
      have hb1 : 1 < b.val := motzkinFirstZero_gt_one p hp2
      have hbn : b.val ≤ n + 1 := motzkinFirstZero_le p hp2
      have hb0 : pathHeight p.1 b.val = 0 := motzkinFirstZero_eq_zero p hp2
      have hbgt := motzkinFirstZero_pos_before p hp2
      funext i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, combineMotzkin_zero, hp2]
      · by_cases hik : i.val ≤ b.val - 2
        · rw [combineMotzkin_left _ _ _ hi0 (by dsimp; omega)]
          exact congrArg p.1 (Fin.ext (by dsimp; omega))
        · by_cases hib : i.val = b.val - 1
          · rw [combineMotzkin_mid _ _ _ (by dsimp; omega)]
            have hsucc := pathHeight_succ p.1 (k := i.val) i.isLt
            have hi_b : i.val + 1 = b.val := by omega
            rw [hi_b, hb0] at hsucc
            have hgt1 := hbgt ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            dsimp at hgt1
            have hge := motzkinStep_ge_neg_one (p.1 i)
            have hi_eq : (⟨i.val, i.isLt⟩ : Fin (n + 1)) = i := rfl
            have hm : motzkinStep (p.1 i) = -1 := by linarith
            have := Fin.isLt (p.1 i)
            unfold motzkinStep at hm
            ext; omega
          · rw [combineMotzkin_right _ _ _ (by dsimp; omega)]
            exact congrArg p.1 (Fin.ext (by dsimp [b]; omega))
  right_inv x := by
    classical
    dsimp only
    rcases x with q | ⟨k, L, R⟩
    · have h1 : (Fin.cons 1 q.1 : Fin (n + 1) → Fin 3) 0 = 1 := rfl
      simp only [h1, ↓reduceDIte]
      apply congrArg Sum.inl
      apply Subtype.ext
      funext i
      rfl
    · have hne1 : combineMotzkin k L.1 R.1 0 ≠ 1 := by
        rw [combineMotzkin_zero]; decide
      simp only [hne1, ↓reduceDIte]
      apply congrArg Sum.inr
      have hL0 : pathHeight L.1 k.val = 0 := by rw [pathHeight_top]; exact L.2.2
      dsimp only [motzkinSplitTwo]
      let p : MotzkinPath (n + 1) := ⟨combineMotzkin k L.1 R.1, isMotzkinPrefix_combine k L R⟩
      have hp2 : p.1 0 = 2 := by
        change combineMotzkin k L.1 R.1 0 = 2; exact combineMotzkin_zero k L.1 R.1
      let b := motzkinFirstZero p hp2
      have hbeq : b.val = k.val + 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hge1 : 1 ≤ b.val := by have := motzkinFirstZero_gt_one p hp2; omega
          have hb_le : b.val ≤ k.val + 1 := by omega
          have hcb := pathHeight_combine_le k L.1 R.1 b.val hge1 hb_le
          have hb0 : pathHeight p.1 b.val = 0 := motzkinFirstZero_eq_zero p hp2
          have := L.2.1 (b.val - 1) (by omega)
          change 0 ≤ pathHeight L.1 (b.val - 1) at this
          change pathHeight p.1 b.val = _ at hcb
          linarith
        · have hgt0 := motzkinFirstZero_pos_before p hp2 ⟨k.val + 2, by omega⟩
            (by dsimp; omega) (by dsimp; exact hgt)
          have hcb := pathHeight_combine_ge k L.1 R.1 hL0 (k.val + 2) le_rfl (by omega)
          simp only [Nat.sub_self, pathHeight_zero] at hcb
          change pathHeight p.1 (k.val + 2) = 0 at hcb
          dsimp at hgt0
          linarith
      have hkeq : (⟨b.val - 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      refine Sigma.ext hkeq (motzkinPair_heq hkeq _ _ L R ?_ ?_)
      · intro j
        change combineMotzkin k L.1 R.1 ⟨j.val + 1, by omega⟩ = L.1 ⟨j.val, _⟩
        have hkval : (⟨b.val - 2, by omega⟩ : Fin n).val = k.val := congrArg Fin.val hkeq
        rw [combineMotzkin_left k L.1 R.1 (Nat.succ_ne_zero j.val) (by dsimp; omega)]
        exact congrArg L.1 (Fin.ext rfl)
      · intro j
        have hkval : b.val - 2 = k.val := congrArg Fin.val hkeq
        change combineMotzkin k L.1 R.1 ⟨(b.val - 2) + 2 + j.val, by omega⟩ = R.1 ⟨j.val, _⟩
        rw [combineMotzkin_right k L.1 R.1 (by dsimp; omega)]
        exact congrArg R.1 (Fin.ext (by dsimp; omega))

private lemma card_motzkinPrefix_eq (n : ℕ) :
    Fintype.card (MotzkinPath n) = motzkinNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [motzkinNumber_zero, Fintype.card_eq_one_iff]
      refine ⟨⟨fun i => Fin.elim0 i, fun m _ => by simp, by simp⟩, fun p => ?_⟩
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    · rw [Fintype.card_congr (motzkinPrefixStepEquiv n), Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_prod, ih n (by omega)]
      have hsum : ∑ k : Fin n, Fintype.card (MotzkinPath k.val) *
            Fintype.card (MotzkinPath (n - 1 - k.val)) =
          ∑ k : Fin n, motzkinNumber k.val * motzkinNumber (n - 1 - k.val) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ih k.val (by omega), ih (n - 1 - k.val) (by omega)]
      rw [hsum, motzkinNumber_succ]

private lemma motzkinDiagramCount_succ_eq_motzkinNumber (n : ℕ) :
    motzkinDiagramCount (n + 1) = motzkinNumber n := by
  unfold motzkinDiagramCount
  rw [← Fintype.card_subtype, Fintype.card_congr (motzkinPathEquiv n), card_motzkinPrefix_eq]

private lemma motzkinDiagramCount_list_6 :
    motzkinDiagramCount 1 = 1 ∧ motzkinDiagramCount 2 = 1 ∧ motzkinDiagramCount 3 = 2 ∧
    motzkinDiagramCount 4 = 4 ∧ motzkinDiagramCount 5 = 9 ∧ motzkinDiagramCount 6 = 21 := by
  have hm3 : motzkinNumber 3 = 4 := by
    rw [motzkinNumber_succ, Fin.sum_univ_two]
    simp [motzkinNumber_zero, motzkinNumber_one, motzkinNumber_two]
  have hm4 : motzkinNumber 4 = 9 := by
    rw [motzkinNumber_succ, Fin.sum_univ_three]
    simp [motzkinNumber_zero, motzkinNumber_one, motzkinNumber_two, hm3]
  have hm5 : motzkinNumber 5 = 21 := by
    rw [motzkinNumber_succ, Fin.sum_univ_four]
    simp [motzkinNumber_zero, motzkinNumber_one, motzkinNumber_two, hm3, hm4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 0, motzkinNumber_zero]
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 1, motzkinNumber_one]
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 2, motzkinNumber_two]
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 3, hm3]
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 4, hm4]
  · rw [motzkinDiagramCount_succ_eq_motzkinNumber 5, hm5]

end Clause6

section Clause7

private abbrev SymMotzkinPath (n : ℕ) : Type :=
  {p : Fin n → Fin 3 // IsMotzkinPrefix n 0 p ∧ ∀ i : Fin n, p i.rev = (p i).rev}

private lemma sum_motzkinStep_eq_zero_of_sym {n : ℕ} (p : Fin n → Fin 3)
    (hsym : ∀ i : Fin n, p i.rev = (p i).rev) :
    ∑ i : Fin n, motzkinStep (p i) = 0 := by
  have hneg : ∑ i : Fin n, motzkinStep (p i) = - ∑ i : Fin n, motzkinStep (p i) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, hsym i, motzkinStep_rev]
    ring
  linarith

private noncomputable def symMotzkinDiagramEquiv (n : ℕ) :
    {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent ∧ P.IsSymmetric} ≃
      SymMotzkinPath n where
  toFun P :=
    ⟨(motzkinPathEquiv n ⟨P.1, P.2.1⟩).1,
     (motzkinPathEquiv n ⟨P.1, P.2.1⟩).2,
     (motzkinPathEquiv_symm n ⟨P.1, P.2.1⟩).mp P.2.2⟩
  invFun p :=
    let P := (motzkinPathEquiv n).symm ⟨p.1, p.2.1⟩
    ⟨P.1, P.2, by
      rw [motzkinPathEquiv_symm n P]
      have h : (motzkinPathEquiv n P).1 = p.1 :=
        congrArg Subtype.val ((motzkinPathEquiv n).right_inv ⟨p.1, p.2.1⟩)
      simpa [h] using p.2.2⟩
  left_inv P := by
    apply Subtype.ext
    have h : ((motzkinPathEquiv n).symm (motzkinPathEquiv n ⟨P.1, P.2.1⟩)).1 = P.1 :=
      congrArg Subtype.val ((motzkinPathEquiv n).left_inv ⟨P.1, P.2.1⟩)
    exact h
  right_inv p := by
    apply Subtype.ext
    have h : (motzkinPathEquiv n ((motzkinPathEquiv n).symm ⟨p.1, p.2.1⟩)).1 = p.1 :=
      congrArg Subtype.val ((motzkinPathEquiv n).right_inv ⟨p.1, p.2.1⟩)
    exact h

private lemma symmetricMotzkinDiagramCount_succ (n : ℕ) :
    symmetricMotzkinDiagramCount (n + 1) = Fintype.card (SymMotzkinPath n) := by
  unfold symmetricMotzkinDiagramCount
  rw [← Fintype.card_subtype, Fintype.card_congr (symMotzkinDiagramEquiv n)]

private lemma symmetricMotzkinDiagramCount_base :
    symmetricMotzkinDiagramCount 0 = 1 ∧ symmetricMotzkinDiagramCount 1 = 1 ∧
    symmetricMotzkinDiagramCount 2 = 1 ∧ symmetricMotzkinDiagramCount 3 = 2 ∧
    symmetricMotzkinDiagramCount 4 = 2 := by
  have h0 : symmetricMotzkinDiagramCount 0 = 1 := by
    unfold symmetricMotzkinDiagramCount
    rw [← Fintype.card_subtype, Fintype.card_eq_one_iff]
    let p0 : NoncrossingPartition 0 :=
      ncOfRel (fun _ _ => False)
        ⟨fun i => Fin.elim0 i, fun h => False.elim h, fun h _ => False.elim h⟩
        fun a => Fin.elim0 a
    refine ⟨⟨p0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun P => ?_⟩
    apply Subtype.ext
    apply nc_ext_mem
    intro i
    exact Fin.elim0 i
  have h1 : symmetricMotzkinDiagramCount 1 = 1 := by
    rw [symmetricMotzkinDiagramCount_succ 0, Fintype.card_eq_one_iff]
    refine ⟨⟨fun i => Fin.elim0 i, ⟨fun _ _ => by simp, by simp⟩,
      fun i => Fin.elim0 i⟩, fun p => ?_⟩
    apply Subtype.ext; funext i; exact Fin.elim0 i
  have h2 : symmetricMotzkinDiagramCount 2 = 1 := by
    rw [symmetricMotzkinDiagramCount_succ 1, Fintype.card_eq_one_iff]
    have huniq : IsMotzkinPrefix 1 0 (fun _ : Fin 1 => (1 : Fin 3)) ∧
        ∀ i : Fin 1, (1 : Fin 3) = (1 : Fin 3).rev := by
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun _ => rfl⟩
      · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
          simp [motzkinStep]
      · simp [motzkinStep]
    refine ⟨⟨fun _ => 1, huniq⟩, fun p => ?_⟩
    apply Subtype.ext; funext i
    have hi0 : i = 0 := Fin.ext (by omega)
    have hrev := p.2.2 0
    have h0r : (0 : Fin 1).rev = 0 := rfl
    rw [h0r] at hrev
    have hp0 : p.1 0 = 1 := by
      have hlt := Fin.isLt (p.1 0)
      rcases (by omega : (p.1 0).val = 0 ∨ (p.1 0).val = 1 ∨ (p.1 0).val = 2) with
        hv | hv | hv
      · have h0' : p.1 0 = 0 := Fin.ext hv
        rw [h0'] at hrev; exact absurd hrev (by decide)
      · exact Fin.ext hv
      · have h2' : p.1 0 = 2 := Fin.ext hv
        rw [h2'] at hrev; exact absurd hrev (by decide)
    change p.1 i = 1
    rw [hi0, hp0]
  have h3 : symmetricMotzkinDiagramCount 3 = 2 := by
    rw [symmetricMotzkinDiagramCount_succ 2]
    let f0 : Fin 2 → Fin 3 := fun _ => 1
    let f1 : Fin 2 → Fin 3 := ![2, 0]
    have hf0 : IsMotzkinPrefix 2 0 f0 ∧ ∀ i : Fin 2, f0 i.rev = (f0 i).rev := by
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun i => ?_⟩
      · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
          simp [f0, motzkinStep]
      · simp [f0, motzkinStep]
      · rfl
    have hf1 : IsMotzkinPrefix 2 0 f1 ∧ ∀ i : Fin 2, f1 i.rev = (f1 i).rev := by
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun i => ?_⟩
      · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
          simp [Fin.sum_univ_two, f1, motzkinStep]
      · simp [Fin.sum_univ_two, f1, motzkinStep]
      · fin_cases i <;> decide
    have heq : Fintype.card (SymMotzkinPath 2) = Fintype.card Bool := by
      refine Fintype.card_congr ⟨fun p => decide (p.1 0 = 2),
        fun b => if b then ⟨f1, hf1⟩ else ⟨f0, hf0⟩, ?_, ?_⟩
      · intro p
        have h0 := motzkinPrefix_zero_ne ⟨p.1, p.2.1⟩
        have := Fin.isLt (p.1 0)
        have hcases : p.1 0 = 1 ∨ p.1 0 = 2 := by
          have hne0 : (p.1 0).val ≠ 0 := fun h => h0 (Fin.ext h)
          rcases (by omega : (p.1 0).val = 1 ∨ (p.1 0).val = 2) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        apply Subtype.ext
        rcases hcases with hp1 | hp2
        · have hd : decide (p.1 0 = 2) = false := by rw [hp1]; decide
          dsimp only; rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
          funext i
          fin_cases i
          · exact hp1.symm
          · have hrev := p.2.2 0
            change p.1 1 = (p.1 0).rev at hrev
            change (1 : Fin 3) = p.1 1
            rw [hrev, hp1]; rfl
        · have hd : decide (p.1 0 = 2) = true := by rw [hp2]; decide
          dsimp only; rw [hd]; simp only [↓reduceIte]
          funext i
          fin_cases i
          · exact hp2.symm
          · have hrev := p.2.2 0
            change p.1 1 = (p.1 0).rev at hrev
            change (0 : Fin 3) = p.1 1
            rw [hrev, hp2]; rfl
      · intro b
        dsimp only
        cases b
        · simp [f0]
        · simp [f1]
    rw [heq, Fintype.card_bool]
  have h4 : symmetricMotzkinDiagramCount 4 = 2 := by
    rw [symmetricMotzkinDiagramCount_succ 3]
    let f0 : Fin 3 → Fin 3 := fun _ => 1
    let f1 : Fin 3 → Fin 3 := ![2, 1, 0]
    have hf0 : IsMotzkinPrefix 3 0 f0 ∧ ∀ i : Fin 3, f0 i.rev = (f0 i).rev := by
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun i => ?_⟩
      · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
          simp [f0, motzkinStep]
      · simp [f0, motzkinStep]
      · rfl
    have hf1 : IsMotzkinPrefix 3 0 f1 ∧ ∀ i : Fin 3, f1 i.rev = (f1 i).rev := by
      refine ⟨⟨fun m hm => ?_, ?_⟩, fun i => ?_⟩
      · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
          simp [Fin.sum_univ_three, f1, motzkinStep]
      · simp [Fin.sum_univ_three, f1, motzkinStep]
      · fin_cases i <;> decide
    have heq : Fintype.card (SymMotzkinPath 3) = Fintype.card Bool := by
      refine Fintype.card_congr ⟨fun p => decide (p.1 0 = 2),
        fun b => if b then ⟨f1, hf1⟩ else ⟨f0, hf0⟩, ?_, ?_⟩
      · intro p
        have h0 := motzkinPrefix_zero_ne ⟨p.1, p.2.1⟩
        have := Fin.isLt (p.1 0)
        have hcases : p.1 0 = 1 ∨ p.1 0 = 2 := by
          have hne0 : (p.1 0).val ≠ 0 := fun h => h0 (Fin.ext h)
          rcases (by omega : (p.1 0).val = 1 ∨ (p.1 0).val = 2) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hmid : p.1 1 = 1 := by
          have hrev := p.2.2 1
          have h1r : (1 : Fin 3).rev = 1 := rfl
          rw [h1r] at hrev
          have h1lt := Fin.isLt (p.1 1)
          rcases (by omega : (p.1 1).val = 0 ∨ (p.1 1).val = 1 ∨ (p.1 1).val = 2) with
            hv | hv | hv
          · have h0' : p.1 1 = 0 := Fin.ext hv
            rw [h0'] at hrev; exact absurd hrev (by decide)
          · exact Fin.ext hv
          · have h2' : p.1 1 = 2 := Fin.ext hv
            rw [h2'] at hrev; exact absurd hrev (by decide)
        apply Subtype.ext
        rcases hcases with hp1 | hp2
        · have hd : decide (p.1 0 = 2) = false := by rw [hp1]; decide
          dsimp only; rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
          funext i
          fin_cases i
          · exact hp1.symm
          · exact hmid.symm
          · have hrev := p.2.2 0
            change p.1 2 = (p.1 0).rev at hrev
            change (1 : Fin 3) = p.1 2
            rw [hrev, hp1]; rfl
        · have hd : decide (p.1 0 = 2) = true := by rw [hp2]; decide
          dsimp only; rw [hd]; simp only [↓reduceIte]
          funext i
          fin_cases i
          · exact hp2.symm
          · exact hmid.symm
          · have hrev := p.2.2 0
            change p.1 2 = (p.1 0).rev at hrev
            change (0 : Fin 3) = p.1 2
            rw [hrev, hp2]; rfl
      · intro b
        dsimp only
        cases b
        · simp [f0]
        · simp [f1]
    rw [heq, Fintype.card_bool]
  exact ⟨h0, h1, h2, h3, h4⟩

private def symWrap {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3) : Fin (m + 2) → Fin 3 := fun i =>
  if h0 : i.val = 0 then s
  else if hm : i.val = m + 1 then s.rev
  else q ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma symWrap_zero {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3) : symWrap s q 0 = s := by
  unfold symWrap
  simp only [Fin.val_zero, ↓reduceDIte]

private lemma symWrap_last {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3) :
    symWrap s q ⟨m + 1, by omega⟩ = s.rev := by
  unfold symWrap
  have h0 : m + 1 ≠ 0 := by omega
  simp only [h0, ↓reduceDIte]

private lemma symWrap_mid {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3) {i : Fin (m + 2)}
    (h0 : i.val ≠ 0) (hl : i.val ≠ m + 1) :
    symWrap s q i = q ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  unfold symWrap
  simp only [h0, hl, ↓reduceDIte]

private lemma symWrap_symm {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3)
    (hq : ∀ j : Fin m, q j.rev = (q j).rev) (i : Fin (m + 2)) :
    symWrap s q i.rev = (symWrap s q i).rev := by
  have hi := i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = m + 1 ∨ (0 < i.val ∧ i.val < m + 1)) with
    hi0 | him | ⟨h1, h2⟩
  · have hi_eq : i = 0 := Fin.ext hi0
    have hr_eq : i.rev = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; rw [hi0]; omega)
    rw [hr_eq, hi_eq, symWrap_zero, symWrap_last]
  · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him
    have hr_eq : i.rev = 0 := Fin.ext (by dsimp; rw [him]; omega)
    rw [hr_eq, hi_eq, symWrap_zero, symWrap_last, Fin.rev_rev]
  · have hr0 : i.rev.val ≠ 0 := by rw [Fin.val_rev]; omega
    have hrl : i.rev.val ≠ m + 1 := by rw [Fin.val_rev]; omega
    rw [symWrap_mid s q hr0 hrl, symWrap_mid s q (by omega) (by omega)]
    have hrev_j : (⟨i.rev.val - 1, by rw [Fin.val_rev]; omega⟩ : Fin m) =
        (⟨i.val - 1, by omega⟩ : Fin m).rev := by
      ext
      dsimp
      omega
    rw [hrev_j, hq]

private lemma pathHeight_symWrap_mid {m : ℕ} (s : Fin 3) (q : Fin m → Fin 3)
    (t : ℕ) (ht : t ≤ m) :
    pathHeight (symWrap s q) (t + 1) = motzkinStep s + pathHeight q t := by
  induction t with
  | zero =>
    rw [pathHeight_succ _ (by omega), pathHeight_zero, pathHeight_zero, add_zero, zero_add]
    change motzkinStep (symWrap s q 0) = motzkinStep s
    rw [symWrap_zero]
  | succ t ih =>
    rw [show t + 1 + 1 = (t + 1) + 1 by omega, pathHeight_succ _ (by omega), ih (by omega),
      pathHeight_succ q (by omega)]
    have hm := symWrap_mid s q (i := ⟨t + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    rw [hm]
    simp only [Nat.add_sub_cancel]
    ring

private lemma symWrap_one_prop {m : ℕ} (q : SymMotzkinPath m) :
    IsMotzkinPrefix (m + 2) 0 (symWrap 1 q.1) ∧
      ∀ i : Fin (m + 2), symWrap 1 q.1 i.rev = (symWrap 1 q.1 i).rev := by
  have hsym := symWrap_symm 1 q.1 q.2.2
  have hsum := sum_motzkinStep_eq_zero_of_sym (symWrap 1 q.1) hsym
  refine ⟨⟨fun t ht => ?_, hsum⟩, hsym⟩
  change 0 ≤ pathHeight (symWrap 1 q.1) t
  rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t ≤ m + 1) ∨ t = m + 2) with
    rfl | ⟨ht1, ht2⟩ | rfl
  · rw [pathHeight_zero]
  · rw [show t = (t - 1) + 1 by omega, pathHeight_symWrap_mid 1 q.1 (t - 1) (by omega)]
    have hs1 : motzkinStep 1 = 0 := rfl
    rw [hs1, zero_add]
    exact q.2.1.1 (t - 1) (by omega)
  · rw [pathHeight_top, hsum]

private lemma symWrap_two_prop {m : ℕ} (q : SymMotzkinPath m) :
    IsMotzkinPrefix (m + 2) 0 (symWrap 2 q.1) ∧
      ∀ i : Fin (m + 2), symWrap 2 q.1 i.rev = (symWrap 2 q.1 i).rev := by
  have hsym := symWrap_symm 2 q.1 q.2.2
  have hsum := sum_motzkinStep_eq_zero_of_sym (symWrap 2 q.1) hsym
  refine ⟨⟨fun t ht => ?_, hsum⟩, hsym⟩
  change 0 ≤ pathHeight (symWrap 2 q.1) t
  rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t ≤ m + 1) ∨ t = m + 2) with
    rfl | ⟨ht1, ht2⟩ | rfl
  · rw [pathHeight_zero]
  · rw [show t = (t - 1) + 1 by omega, pathHeight_symWrap_mid 2 q.1 (t - 1) (by omega)]
    have hs2 : motzkinStep 2 = 1 := rfl
    have hq := q.2.1.1 (t - 1) (by omega)
    change 0 ≤ pathHeight q.1 (t - 1) at hq
    omega
  · rw [pathHeight_top, hsum]

private abbrev SymIdx (m : ℕ) : Type :=
  {b : Fin (m + 1) // 2 ≤ b.val ∧ 2 * b.val ≤ m + 2}

private def symMidCombine {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3) :
    Fin (m + 2) → Fin 3 := fun i =>
  if h0 : i.val = 0 then 2
  else if hL : i.val < b.1.val - 1 then L ⟨i.val - 1, by have := b.2.1; omega⟩
  else if hb1 : i.val = b.1.val - 1 then 0
  else if hM : i.val < m + 2 - b.1.val then M ⟨i.val - b.1.val, by omega⟩
  else if hbm : i.val = m + 2 - b.1.val then 2
  else if hR : i.val < m + 1 then (L ⟨m - i.val, by have := b.2.2; omega⟩).rev
  else 0

private lemma symMidCombine_zero {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3) :
    symMidCombine b L M 0 = 2 := by
  unfold symMidCombine; simp only [Fin.val_zero, ↓reduceDIte]

private lemma symMidCombine_L {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (h0 : i.val ≠ 0) (hL : i.val < b.1.val - 1) :
    symMidCombine b L M i = L ⟨i.val - 1, by have := b.2.1; omega⟩ := by
  unfold symMidCombine; simp only [h0, hL, ↓reduceDIte]

private lemma symMidCombine_mid0 {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (hb1 : i.val = b.1.val - 1) :
    symMidCombine b L M i = 0 := by
  have := b.2.1
  have c0 : i.val ≠ 0 := by omega
  have cL : ¬ (i.val < b.1.val - 1) := by omega
  unfold symMidCombine; simp only [c0, cL, ↓reduceDIte]; simp only [hb1, ↓reduceDIte]

private lemma symMidCombine_M {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (hlo : b.1.val ≤ i.val) (hhi : i.val < m + 2 - b.1.val) :
    symMidCombine b L M i = M ⟨i.val - b.1.val, by omega⟩ := by
  have := b.2.1
  have c0 : i.val ≠ 0 := by omega
  have cL : ¬ (i.val < b.1.val - 1) := by omega
  have cb1 : i.val ≠ b.1.val - 1 := by omega
  unfold symMidCombine; simp only [c0, cL, cb1, hhi, ↓reduceDIte]

private lemma symMidCombine_mid2 {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (hbm : i.val = m + 2 - b.1.val) :
    symMidCombine b L M i = 2 := by
  have := b.2.1; have := b.2.2
  have c0 : i.val ≠ 0 := by omega
  have cL : ¬ (i.val < b.1.val - 1) := by omega
  have cb1 : i.val ≠ b.1.val - 1 := by omega
  have cM : ¬ (i.val < m + 2 - b.1.val) := by omega
  unfold symMidCombine; simp only [c0, cL, cb1, cM, ↓reduceDIte]; simp only [hbm, ↓reduceDIte]

private lemma symMidCombine_R {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (hlo : m + 2 - b.1.val < i.val) (hhi : i.val < m + 1) :
    symMidCombine b L M i = (L ⟨m - i.val, by have := b.2.2; omega⟩).rev := by
  have := b.2.1; have := b.2.2
  have c0 : i.val ≠ 0 := by omega
  have cL : ¬ (i.val < b.1.val - 1) := by omega
  have cb1 : i.val ≠ b.1.val - 1 := by omega
  have cM : ¬ (i.val < m + 2 - b.1.val) := by omega
  have cbm : i.val ≠ m + 2 - b.1.val := by omega
  unfold symMidCombine; simp only [c0, cL, cb1, cM, cbm, hhi, ↓reduceDIte]

private lemma symMidCombine_last {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    {i : Fin (m + 2)} (hil : i.val = m + 1) :
    symMidCombine b L M i = 0 := by
  have := b.2.1; have := b.2.2
  have c0 : i.val ≠ 0 := by omega
  have cL : ¬ (i.val < b.1.val - 1) := by omega
  have cb1 : i.val ≠ b.1.val - 1 := by omega
  have cM : ¬ (i.val < m + 2 - b.1.val) := by omega
  have cbm : i.val ≠ m + 2 - b.1.val := by omega
  have cR : ¬ (i.val < m + 1) := by omega
  unfold symMidCombine; simp only [c0, cL, cb1, cM, cbm, cR, ↓reduceDIte]

private lemma symMidCombine_symm {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    (hM : ∀ j : Fin (m + 2 - 2 * b.1.val), M j.rev = (M j).rev) (i : Fin (m + 2)) :
    symMidCombine b L M i.rev = (symMidCombine b L M i).rev := by
  have hi := i.isLt
  have hb1 : 2 ≤ b.1.val := b.2.1
  have hb2 : 2 * b.1.val ≤ m + 2 := b.2.2
  have hr : i.rev.val = m + 1 - i.val := by rw [Fin.val_rev]; omega
  rcases (by omega : i.val = 0 ∨ (0 < i.val ∧ i.val < b.1.val - 1) ∨
      i.val = b.1.val - 1 ∨ (b.1.val ≤ i.val ∧ i.val < m + 2 - b.1.val) ∨
      i.val = m + 2 - b.1.val ∨ (m + 2 - b.1.val < i.val ∧ i.val < m + 1) ∨
      i.val = m + 1) with
    hi0 | ⟨h1, h2⟩ | hb_eq | ⟨hm1, hm2⟩ | hbm_eq | ⟨hr1, hr2⟩ | hil
  · have hi0' : i = 0 := Fin.ext hi0
    have h0r : (0 : Fin (m + 2)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp)
    rw [hi0', h0r, symMidCombine_last b L M rfl, symMidCombine_zero]
    rfl
  · rw [symMidCombine_R b L M (by omega) (by omega), symMidCombine_L b L M (by omega) h2]
    congr 2; ext; dsimp; omega
  · rw [symMidCombine_mid2 b L M (by omega), symMidCombine_mid0 b L M hb_eq]; rfl
  · rw [symMidCombine_M b L M (by omega) (by omega), symMidCombine_M b L M hm1 hm2]
    have hj : (⟨i.rev.val - b.1.val, by omega⟩ : Fin (m + 2 - 2 * b.1.val)) =
        (⟨i.val - b.1.val, by omega⟩ : Fin (m + 2 - 2 * b.1.val)).rev := by
      ext; dsimp; omega
    rw [hj, hM]
  · rw [symMidCombine_mid0 b L M (by omega), symMidCombine_mid2 b L M hbm_eq]; rfl
  · rw [symMidCombine_L b L M (by omega) (by omega), symMidCombine_R b L M hr1 hr2,
      show (⟨i.rev.val - 1, by omega⟩ : Fin (b.1.val - 2)) =
        ⟨m - i.val, by omega⟩ from Fin.ext (by dsimp; omega), Fin.rev_rev]
  · have hil' : i = ⟨m + 1, by omega⟩ := Fin.ext hil
    have hrl : (⟨m + 1, by omega⟩ : Fin (m + 2)).rev = 0 :=
      Fin.ext (by dsimp; omega)
    rw [hil', hrl, symMidCombine_zero, symMidCombine_last b L M rfl]
    rfl

private lemma my_dite_pos {c : Prop} [Decidable c] {α : Sort*}
    {t : c → α} {e : ¬ c → α} (h : c) :
    (if hc : c then t hc else e hc) = t h := by
  split_ifs; rfl

private lemma my_dite_neg {c : Prop} [Decidable c] {α : Sort*}
    {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (if hc : c then t hc else e hc) = e h := by
  split_ifs; rfl

private lemma pathHeight_symMidCombine_le {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ b.1.val - 1) :
    pathHeight (symMidCombine b L M) t = 1 + pathHeight L (t - 1) := by
  have hb1 := b.2.1
  have hb2 := b.2.2
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht1) with rfl | ht_pos
    · rw [pathHeight_succ _ (by omega), pathHeight_zero, pathHeight_zero]
      change 0 + motzkinStep (symMidCombine b L M 0) = 1 + 0
      rw [symMidCombine_zero]; decide
    · rw [pathHeight_succ _ (by omega), ih ht_pos (by omega),
        show t + 1 - 1 = (t - 1) + 1 by omega, pathHeight_succ L (by omega)]
      rw [symMidCombine_L b L M (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
      ring

private lemma pathHeight_symMidCombine_mid {m : ℕ} (b : SymIdx m)
    (L : Fin (b.1.val - 2) → Fin 3) (M : Fin (m + 2 - 2 * b.1.val) → Fin 3)
    (hL0 : pathHeight L (b.1.val - 2) = 0)
    (t : ℕ) (ht1 : b.1.val ≤ t) (ht2 : t ≤ m + 2 - b.1.val) :
    pathHeight (symMidCombine b L M) t = pathHeight M (t - b.1.val) := by
  have hb1 := b.2.1
  have hb2 := b.2.2
  have hbase : pathHeight (symMidCombine b L M) b.1.val = 0 := by
    rw [show b.1.val = (b.1.val - 1) + 1 by omega, pathHeight_succ _ (by omega),
      pathHeight_symMidCombine_le b L M (b.1.val - 1) (by omega) le_rfl,
      show b.1.val - 1 - 1 = b.1.val - 2 by omega, hL0]
    rw [symMidCombine_mid0 b L M (i := ⟨b.1.val - 1, by omega⟩) rfl]
    decide
  have key : ∀ s : ℕ, b.1.val + s ≤ m + 2 - b.1.val →
      pathHeight (symMidCombine b L M) (b.1.val + s) = pathHeight M s := by
    intro s
    induction s with
    | zero => intro _; simpa [pathHeight_zero] using hbase
    | succ s ih =>
      intro hs
      rw [show b.1.val + (s + 1) = (b.1.val + s) + 1 by omega,
        pathHeight_succ _ (by omega), ih (by omega), pathHeight_succ M (by omega)]
      rw [symMidCombine_M b L M (i := ⟨b.1.val + s, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)]
      exact congrArg (fun x => pathHeight M s + motzkinStep x)
        (congrArg M (Fin.ext (by dsimp; omega)))
  have h := key (t - b.1.val) (by omega)
  rwa [show b.1.val + (t - b.1.val) = t by omega] at h

private lemma symMidCombine_prop {m : ℕ} (b : SymIdx m)
    (L : MotzkinPath (b.1.val - 2)) (M : SymMotzkinPath (m + 2 - 2 * b.1.val)) :
    IsMotzkinPrefix (m + 2) 0 (symMidCombine b L.1 M.1) ∧
      ∀ i : Fin (m + 2), symMidCombine b L.1 M.1 i.rev = (symMidCombine b L.1 M.1 i).rev := by
  have hb1 := b.2.1
  have hb2 := b.2.2
  have hL0 : pathHeight L.1 (b.1.val - 2) = 0 := by rw [pathHeight_top]; exact L.2.2
  have hsym := symMidCombine_symm b L.1 M.1 M.2.2
  have hsum := sum_motzkinStep_eq_zero_of_sym (symMidCombine b L.1 M.1) hsym
  have hge_le : ∀ t, t ≤ m + 2 - b.1.val → 0 ≤ pathHeight (symMidCombine b L.1 M.1) t := by
    intro t ht
    rcases (by omega : t = 0 ∨ (1 ≤ t ∧ t ≤ b.1.val - 1) ∨
        (b.1.val ≤ t ∧ t ≤ m + 2 - b.1.val)) with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [pathHeight_zero]
    · rw [pathHeight_symMidCombine_le b L.1 M.1 t h1 h2]
      have := L.2.1 (t - 1) (by omega)
      change 0 ≤ pathHeight L.1 (t - 1) at this
      omega
    · rw [pathHeight_symMidCombine_mid b L.1 M.1 hL0 t h1 h2]
      exact M.2.1.1 (t - b.1.val) (by omega)
  refine ⟨⟨fun t ht => ?_, hsum⟩, hsym⟩
  change 0 ≤ pathHeight (symMidCombine b L.1 M.1) t
  rcases le_or_gt t (m + 2 - b.1.val) with hle | hgt
  · exact hge_le t hle
  · have hrev := pathHeight_rev (symMidCombine b L.1 M.1) hsum hsym (m + 2 - t) (by omega)
    rw [show m + 2 - (m + 2 - t) = t by omega] at hrev
    rw [hrev]
    exact hge_le (m + 2 - t) (by omega)

private def symMotzkinStepInv {m : ℕ} :
    SymMotzkinPath m ⊕ SymMotzkinPath m ⊕
      (Σ b : SymIdx m, MotzkinPath (b.1.val - 2) × SymMotzkinPath (m + 2 - 2 * b.1.val)) →
    SymMotzkinPath (m + 2)
  | Sum.inl q => ⟨symWrap 1 q.1, symWrap_one_prop q⟩
  | Sum.inr (Sum.inl q) => ⟨symWrap 2 q.1, symWrap_two_prop q⟩
  | Sum.inr (Sum.inr ⟨b, L, M⟩) => ⟨symMidCombine b L.1 M.1, symMidCombine_prop b L M⟩

private lemma symMotzkinStepInv_inl_apply {m : ℕ} (q : SymMotzkinPath m) (i : Fin (m + 2)) :
    (symMotzkinStepInv (Sum.inl q)).1 i = symWrap 1 q.1 i := rfl

private lemma symMotzkinStepInv_inrl_apply {m : ℕ} (q : SymMotzkinPath m) (i : Fin (m + 2)) :
    (symMotzkinStepInv (Sum.inr (Sum.inl q))).1 i = symWrap 2 q.1 i := rfl

private lemma symMotzkinStepInv_inrr_apply {m : ℕ} (b : SymIdx m)
    (L : MotzkinPath (b.1.val - 2)) (M : SymMotzkinPath (m + 2 - 2 * b.1.val))
    (i : Fin (m + 2)) :
    (symMotzkinStepInv (Sum.inr (Sum.inr ⟨b, L, M⟩))).1 i = symMidCombine b L.1 M.1 i := rfl

private def symStepBranch1 {m : ℕ} (p : SymMotzkinPath (m + 2)) (h1 : p.1 0 = 1) :
    SymMotzkinPath m :=
  let f : Fin m → Fin 3 := fun j => p.1 ⟨j.val + 1, by omega⟩
  have hsym : ∀ j : Fin m, f j.rev = (f j).rev := by
    intro j
    have hj : (⟨j.rev.val + 1, by omega⟩ : Fin (m + 2)) =
        (⟨j.val + 1, by omega⟩ : Fin (m + 2)).rev := by
      ext; dsimp; omega
    change p.1 ⟨j.rev.val + 1, by omega⟩ = (p.1 ⟨j.val + 1, by omega⟩).rev
    rw [hj, p.2.2]
  have hsum := sum_motzkinStep_eq_zero_of_sym f hsym
  have hph : ∀ t ≤ m, pathHeight f t = pathHeight p.1 (t + 1) := by
    intro t ht
    induction t with
    | zero =>
      rw [pathHeight_zero, pathHeight_succ p.1 (Nat.zero_lt_succ _), pathHeight_zero]
      change 0 = 0 + motzkinStep (p.1 0)
      rw [h1]; simp [motzkinStep]
    | succ t ih =>
      rw [pathHeight_succ f (by omega), ih (by omega)]
      conv_rhs => rw [pathHeight_succ p.1 (by omega)]
  ⟨f, ⟨fun t ht => by
    change 0 ≤ pathHeight f t; rw [hph t ht]; exact p.2.1.1 (t + 1) (by omega), hsum⟩, hsym⟩

private lemma symStepBranch1_apply {m : ℕ} (p : SymMotzkinPath (m + 2)) (h1 : p.1 0 = 1)
    (j : Fin m) : (symStepBranch1 p h1).1 j = p.1 ⟨j.val + 1, by omega⟩ := rfl

private noncomputable def symStepBranch2 {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val = m + 2) :
    SymMotzkinPath m :=
  let hbgt := motzkinFirstZero_pos_before ⟨p.1, p.2.1⟩ hp2
  let f : Fin m → Fin 3 := fun j => p.1 ⟨j.val + 1, by omega⟩
  have hsym : ∀ j : Fin m, f j.rev = (f j).rev := by
    intro j
    have hj : (⟨j.rev.val + 1, by omega⟩ : Fin (m + 2)) =
        (⟨j.val + 1, by omega⟩ : Fin (m + 2)).rev := by
      ext; dsimp; omega
    change p.1 ⟨j.rev.val + 1, by omega⟩ = (p.1 ⟨j.val + 1, by omega⟩).rev
    rw [hj, p.2.2]
  have hsum := sum_motzkinStep_eq_zero_of_sym f hsym
  have hph : ∀ t ≤ m, pathHeight f t = pathHeight p.1 (t + 1) - 1 := by
    intro t ht
    induction t with
    | zero =>
      rw [pathHeight_zero, pathHeight_succ p.1 (Nat.zero_lt_succ _), pathHeight_zero]
      change 0 = 0 + motzkinStep (p.1 0) - 1
      rw [show p.1 0 = 2 from hp2]; simp [motzkinStep]
    | succ t ih =>
      rw [pathHeight_succ f (by omega), ih (by omega)]
      conv_rhs => rw [pathHeight_succ p.1 (by omega)]
      ring
  ⟨f, ⟨fun t ht => by
    change 0 ≤ pathHeight f t; rw [hph t ht]
    have hpos := hbgt ⟨t + 1, by omega⟩ (by dsimp; omega) (by dsimp; rw [hfull]; omega)
    dsimp at hpos; omega, hsum⟩, hsym⟩

private lemma symStepBranch2_apply {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val = m + 2) (j : Fin m) :
    (symStepBranch2 p hp2 hfull).1 j = p.1 ⟨j.val + 1, by omega⟩ := rfl

private lemma motzkinFirstZero_two_le {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2) :
    2 * (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≤ m + 2 := by
  have hbn := motzkinFirstZero_le ⟨p.1, p.2.1⟩ hp2
  have hb0 := motzkinFirstZero_eq_zero ⟨p.1, p.2.1⟩ hp2
  have hbgt := motzkinFirstZero_pos_before ⟨p.1, p.2.1⟩ hp2
  change pathHeight p.1 (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val = 0 at hb0
  by_contra hgt
  have hlt_b : m + 2 - (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val <
      (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val := by omega
  have hrev0 : pathHeight p.1 (m + 2 - (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val) = 0 := by
    rw [pathHeight_rev p.1 p.2.1.2 p.2.2 _ hbn, hb0]
  have hpos := hbgt ⟨m + 2 - (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val, by omega⟩
    (by dsimp; omega) (by dsimp; exact hlt_b)
  dsimp at hpos
  omega

private noncomputable def symStepBranch3Idx {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2) : SymIdx m :=
  have hb1 : 1 < (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val :=
    motzkinFirstZero_gt_one ⟨p.1, p.2.1⟩ hp2
  have hb_le2 : 2 * (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≤ m + 2 :=
    motzkinFirstZero_two_le p hp2 hfull
  ⟨⟨(motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val, by omega⟩,
    by dsimp; omega, by dsimp; exact hb_le2⟩

private lemma symStepBranch3Idx_val {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2) :
    (symStepBranch3Idx p hp2 hfull).1.val = (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val := rfl

private noncomputable def symStepBranch3L {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2) :
    MotzkinPath ((symStepBranch3Idx p hp2 hfull).1.val - 2) :=
  let split := motzkinSplitTwo ⟨p.1, p.2.1⟩ hp2
  ⟨fun j => split.2.1.1 ⟨j.val, by exact j.isLt⟩, split.2.1.2⟩

private lemma symStepBranch3L_apply {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2)
    (j : Fin ((symStepBranch3Idx p hp2 hfull).1.val - 2)) :
    (symStepBranch3L p hp2 hfull).1 j =
      (motzkinSplitTwo ⟨p.1, p.2.1⟩ hp2).2.1.1 ⟨j.val, by exact j.isLt⟩ := rfl

private noncomputable def symStepBranch3M {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2) :
    SymMotzkinPath (m + 2 - 2 * (symStepBranch3Idx p hp2 hfull).1.val) :=
  let bi := symStepBranch3Idx p hp2 hfull
  have hb0 : pathHeight p.1 bi.1.val = 0 := motzkinFirstZero_eq_zero ⟨p.1, p.2.1⟩ hp2
  let fM : Fin (m + 2 - 2 * bi.1.val) → Fin 3 :=
    fun j => p.1 ⟨bi.1.val + j.val, by have := j.isLt; have := bi.2.2; omega⟩
  have hsymM : ∀ j : Fin (m + 2 - 2 * bi.1.val), fM j.rev = (fM j).rev := by
    intro j
    have hj : (⟨bi.1.val + j.rev.val, by
          have := j.rev.isLt; have := bi.2.2; omega⟩ : Fin (m + 2)) =
        (⟨bi.1.val + j.val, by
          have := j.isLt; have := bi.2.2; omega⟩ : Fin (m + 2)).rev :=
      Fin.ext (by simp only [Fin.val_rev]; have := j.isLt; have := bi.2.2; omega)
    change p.1 ⟨bi.1.val + j.rev.val, _⟩ = (p.1 ⟨bi.1.val + j.val, _⟩).rev
    rw [hj, p.2.2]
  have hsumM := sum_motzkinStep_eq_zero_of_sym fM hsymM
  have hphM : ∀ t ≤ m + 2 - 2 * bi.1.val,
      pathHeight fM t = pathHeight p.1 (bi.1.val + t) := by
    intro t ht
    induction t with
    | zero =>
      rw [pathHeight_zero, show bi.1.val + 0 = bi.1.val by rfl, hb0]
    | succ t ih =>
      have ht' : t + 1 ≤ m + 2 - 2 * bi.1.val := ht
      rw [pathHeight_succ fM (by omega), ih (by omega),
        show bi.1.val + (t + 1) = (bi.1.val + t) + 1 by omega,
        pathHeight_succ p.1 (by have := bi.2.1; have := bi.2.2; omega)]
  ⟨fM, ⟨fun t ht => by
    change 0 ≤ pathHeight fM t
    have ht' : t ≤ m + 2 - 2 * bi.1.val := ht
    rw [hphM t ht']
    exact p.2.1.1 (bi.1.val + t) (by have := bi.2.1; have := bi.2.2; omega),
      hsumM⟩, hsymM⟩

private lemma symStepBranch3M_apply {m : ℕ} (p : SymMotzkinPath (m + 2))
    (hp2 : (⟨p.1, p.2.1⟩ : MotzkinPath (m + 2)).1 0 = 2)
    (hfull : (motzkinFirstZero ⟨p.1, p.2.1⟩ hp2).val ≠ m + 2)
    (j : Fin (m + 2 - 2 * (symStepBranch3Idx p hp2 hfull).1.val)) :
    (symStepBranch3M p hp2 hfull).1 j = p.1 ⟨(symStepBranch3Idx p hp2 hfull).1.val + j.val,
      by have := j.isLt; have := (symStepBranch3Idx p hp2 hfull).2.2; omega⟩ := rfl

private noncomputable def symMotzkinStepEquiv (m : ℕ) :
    SymMotzkinPath (m + 2) ≃
      SymMotzkinPath m ⊕ SymMotzkinPath m ⊕
        Σ b : SymIdx m, MotzkinPath (b.1.val - 2) × SymMotzkinPath (m + 2 - 2 * b.1.val) where
  toFun p :=
    open Classical in
    if h1 : p.1 0 = 1 then
      Sum.inl (symStepBranch1 p h1)
    else
      let p0 : MotzkinPath (m + 2) := ⟨p.1, p.2.1⟩
      have hp2 : p0.1 0 = 2 := by
        have h0 := motzkinPrefix_zero_ne p0
        have := Fin.isLt (p0.1 0)
        have hne0 : (p0.1 0).val ≠ 0 := fun h => h0 (Fin.ext h)
        have hne1 : (p0.1 0).val ≠ 1 := fun h => h1 (Fin.ext h)
        exact Fin.ext (by omega)
      if hfull : (motzkinFirstZero p0 hp2).val = m + 2 then
        Sum.inr (Sum.inl (symStepBranch2 p hp2 hfull))
      else
        Sum.inr (Sum.inr ⟨symStepBranch3Idx p hp2 hfull,
          symStepBranch3L p hp2 hfull, symStepBranch3M p hp2 hfull⟩)
  invFun := symMotzkinStepInv
  left_inv p := by
    classical
    dsimp only
    by_cases h1 : p.1 0 = 1
    · rw [my_dite_pos h1]
      apply Subtype.ext
      funext i
      rw [symMotzkinStepInv_inl_apply]
      have hi := i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = m + 1 ∨ (0 < i.val ∧ i.val < m + 1)) with
        hi0 | him | ⟨ha, hb⟩
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, symWrap_zero, h1]
      · have him_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him
        rw [him_eq, symWrap_last]
        have hr := p.2.2 0
        have h0r : (0 : Fin (m + 2)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp)
        rw [h0r, h1] at hr
        exact hr.symm
      · rw [symWrap_mid 1 _ (i := i) (by omega) (by omega), symStepBranch1_apply]
        exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · rw [my_dite_neg h1]
      let p0 : MotzkinPath (m + 2) := ⟨p.1, p.2.1⟩
      have hp2 : p0.1 0 = 2 := by
        have h0 := motzkinPrefix_zero_ne p0
        have := Fin.isLt (p0.1 0)
        have hne0 : (p0.1 0).val ≠ 0 := fun h => h0 (Fin.ext h)
        have hne1 : (p0.1 0).val ≠ 1 := fun h => h1 (Fin.ext h)
        exact Fin.ext (by omega)
      let b := motzkinFirstZero p0 hp2
      have hb1 : 1 < b.val := motzkinFirstZero_gt_one p0 hp2
      have hbn : b.val ≤ m + 2 := motzkinFirstZero_le p0 hp2
      have hb0 : pathHeight p0.1 b.val = 0 := motzkinFirstZero_eq_zero p0 hp2
      have hbgt := motzkinFirstZero_pos_before p0 hp2
      by_cases hfull : b.val = m + 2
      · rw [my_dite_pos hfull]
        apply Subtype.ext
        funext i
        rw [symMotzkinStepInv_inrl_apply]
        have hi := i.isLt
        rcases (by omega : i.val = 0 ∨ i.val = m + 1 ∨ (0 < i.val ∧ i.val < m + 1)) with
          hi0 | him | ⟨ha, hb⟩
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq, symWrap_zero, show p.1 0 = 2 from hp2]
        · have him_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him
          rw [him_eq, symWrap_last]
          have hr := p.2.2 0
          have h0r : (0 : Fin (m + 2)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp)
          rw [h0r, show p.1 0 = 2 from hp2] at hr
          exact hr.symm
        · rw [symWrap_mid 2 _ (i := i) (by omega) (by omega), symStepBranch2_apply]
          exact congrArg p.1 (Fin.ext (by dsimp; omega))
      · rw [my_dite_neg hfull]
        apply Subtype.ext
        funext i
        rw [symMotzkinStepInv_inrr_apply]
        have hi := i.isLt
        have hbv : (symStepBranch3Idx p hp2 hfull).1.val = b.val := rfl
        have hstep_b1 : p.1 ⟨b.val - 1, by omega⟩ = 0 := by
          have hsucc := pathHeight_succ p0.1 (k := b.val - 1) (by omega)
          rw [show b.val - 1 + 1 = b.val by omega, hb0] at hsucc
          have hpos := hbgt ⟨b.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp at hpos
          have hge := motzkinStep_ge_neg_one (p0.1 ⟨b.val - 1, by omega⟩)
          have hm : motzkinStep (p0.1 ⟨b.val - 1, by omega⟩) = -1 := by linarith
          dsimp [p0] at hm
          have := Fin.isLt (p.1 ⟨b.val - 1, by omega⟩)
          unfold motzkinStep at hm
          exact Fin.ext (by omega)
        rcases (by omega : i.val = 0 ∨ (0 < i.val ∧ i.val < b.val - 1) ∨
            i.val = b.val - 1 ∨ (b.val ≤ i.val ∧ i.val < m + 2 - b.val) ∨
            i.val = m + 2 - b.val ∨ (m + 2 - b.val < i.val ∧ i.val < m + 1) ∨
            i.val = m + 1) with
          hi0 | ⟨h_a, h_b⟩ | hb_eq | ⟨hm1, hm2⟩ | hbm_eq | ⟨hr1, hr2⟩ | hil
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq, symMidCombine_zero, show p.1 0 = 2 from hp2]
        · rw [symMidCombine_L _ _ _ (by omega) (by rw [hbv]; exact h_b), symStepBranch3L_apply]
          exact congrArg p.1 (Fin.ext (by dsimp [motzkinSplitTwo]; omega))
        · rw [symMidCombine_mid0 _ _ _ (by rw [hbv]; exact hb_eq), ← hstep_b1]
          exact congrArg p.1 (Fin.ext (by dsimp; exact hb_eq.symm))
        · rw [symMidCombine_M _ _ _ (by rw [hbv]; exact hm1) (by rw [hbv]; exact hm2),
            symStepBranch3M_apply]
          exact congrArg p.1 (Fin.ext (by dsimp; rw [hbv]; omega))
        · rw [symMidCombine_mid2 _ _ _ (by rw [hbv]; exact hbm_eq)]
          have hr : (⟨b.val - 1, by omega⟩ : Fin (m + 2)).rev = i :=
            Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
          rw [← hr, p.2.2, hstep_b1]; rfl
        · rw [symMidCombine_R _ _ _ (by rw [hbv]; exact hr1) hr2, symStepBranch3L_apply]
          have hidx : (⟨m + 1 - i.val, by omega⟩ : Fin (m + 2)).rev = i :=
            Fin.ext (by rw [Fin.val_rev]; dsimp; omega)
          have hpi : p.1 i = (p.1 ⟨m + 1 - i.val, by omega⟩).rev := by
            have hrp := p.2.2 ⟨m + 1 - i.val, by omega⟩
            rw [hidx] at hrp
            exact hrp
          rw [hpi]
          congr 1
          exact congrArg p.1 (Fin.ext (by dsimp [motzkinSplitTwo]; omega))
        · rw [symMidCombine_last _ _ _ hil]
          have hr : (0 : Fin (m + 2)).rev = i := Fin.ext (by simp [hil])
          rw [← hr, p.2.2, show p.1 0 = 2 from hp2]; rfl
  right_inv x := by
    classical
    dsimp only
    rcases x with q | q | ⟨b, L, M⟩
    · split_ifs with h_eq
      · apply congrArg Sum.inl
        apply Subtype.ext
        funext j
        rw [symStepBranch1_apply]
        change symWrap 1 q.1 ⟨j.val + 1, by omega⟩ = q.1 j
        rw [symWrap_mid 1 q.1 (i := ⟨j.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
        rfl
      · exfalso
        exact h_eq (symWrap_zero 1 q.1)
      · exfalso
        exact h_eq (symWrap_zero 1 q.1)
    · let p : MotzkinPath (m + 2) := ⟨symWrap 2 q.1, (symWrap_two_prop q).1⟩
      have hp2 : p.1 0 = 2 := symWrap_zero 2 q.1
      have hbfull : (motzkinFirstZero p hp2).val = m + 2 := by
        by_contra hne
        have hb1 := motzkinFirstZero_gt_one p hp2
        have hbn := motzkinFirstZero_le p hp2
        have hb0 := motzkinFirstZero_eq_zero p hp2
        have hph := pathHeight_symWrap_mid 2 q.1 ((motzkinFirstZero p hp2).val - 1) (by omega)
        rw [show (motzkinFirstZero p hp2).val - 1 + 1 = (motzkinFirstZero p hp2).val by omega]
          at hph
        change pathHeight p.1 (motzkinFirstZero p hp2).val = _ at hph
        rw [hb0] at hph
        have hq := q.2.1.1 ((motzkinFirstZero p hp2).val - 1) (by omega)
        change 0 ≤ pathHeight q.1 ((motzkinFirstZero p hp2).val - 1) at hq
        have hs2 : motzkinStep 2 = 1 := rfl
        omega
      split_ifs with h_eq h_full
      · exfalso
        change symWrap 2 q.1 0 = 1 at h_eq
        rw [symWrap_zero] at h_eq
        revert h_eq; decide
      · apply congrArg (Sum.inr ∘ Sum.inl)
        apply Subtype.ext
        funext j
        rw [symStepBranch2_apply]
        change symWrap 2 q.1 ⟨j.val + 1, by omega⟩ = q.1 j
        rw [symWrap_mid 2 q.1 (i := ⟨j.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
        rfl
      · exfalso
        change (motzkinFirstZero p hp2).val ≠ m + 2 at h_full
        exact h_full hbfull
    · have hb1 := b.2.1
      have hb2 := b.2.2
      let p : MotzkinPath (m + 2) := ⟨symMidCombine b L.1 M.1, (symMidCombine_prop b L M).1⟩
      have hp2 : p.1 0 = 2 := symMidCombine_zero b L.1 M.1
      let b0 := motzkinFirstZero p hp2
      have hL0 : pathHeight L.1 (b.1.val - 2) = 0 := by rw [pathHeight_top]; exact L.2.2
      have hb0_eq : b0.val = b.1.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hb0_gt := motzkinFirstZero_gt_one p hp2
          have hph := pathHeight_symMidCombine_le b L.1 M.1 b0.val (by omega) (by omega)
          have hz := motzkinFirstZero_eq_zero p hp2
          have hL_ge := L.2.1 (b0.val - 1) (by omega)
          change 0 ≤ pathHeight L.1 (b0.val - 1) at hL_ge
          change pathHeight p.1 b0.val = _ at hph
          linarith
        · have hpos := motzkinFirstZero_pos_before p hp2 ⟨b.1.val, by omega⟩
            (by dsimp; omega) (by dsimp; exact hgt)
          have hph := pathHeight_symMidCombine_mid b L.1 M.1 hL0 b.1.val le_rfl (by omega)
          simp only [Nat.sub_self, pathHeight_zero] at hph
          change pathHeight p.1 b.1.val = 0 at hph
          dsimp at hpos
          linarith
      have hnot_full : b0.val ≠ m + 2 := by omega
      split_ifs with h_eq h_full
      · exfalso
        change symMidCombine b L.1 M.1 0 = 1 at h_eq
        rw [symMidCombine_zero] at h_eq
        revert h_eq; decide
      · exfalso
        change b0.val = m + 2 at h_full
        exact hnot_full h_full
      · apply congrArg (Sum.inr ∘ Sum.inr)
        have hbeq : symStepBranch3Idx _ _ h_full = b :=
          Subtype.ext (Fin.ext (by rw [symStepBranch3Idx_val]; exact hb0_eq))
        refine Sigma.ext hbeq ?_
        have hpair : ∀ {b₁ b₂ : SymIdx m} (hb : b₁ = b₂)
            (L₁ : MotzkinPath (b₁.1.val - 2)) (M₁ : SymMotzkinPath (m + 2 - 2 * b₁.1.val))
            (L₂ : MotzkinPath (b₂.1.val - 2)) (M₂ : SymMotzkinPath (m + 2 - 2 * b₂.1.val))
            (hL : ∀ j : Fin (b₁.1.val - 2),
              L₁.1 j = L₂.1 ⟨j.val, by rw [← hb]; exact j.isLt⟩)
            (hM : ∀ j : Fin (m + 2 - 2 * b₁.1.val),
              M₁.1 j = M₂.1 ⟨j.val, by rw [← hb]; exact j.isLt⟩),
            HEq (L₁, M₁) (L₂, M₂) := by
          intro b₁ b₂ hb L₁ M₁ L₂ M₂ hL hM
          subst hb; rw [heq_iff_eq]
          exact Prod.ext (Subtype.ext (funext hL)) (Subtype.ext (funext hM))
        have hbeqv : (symStepBranch3Idx _ _ h_full).1.val = b.1.val := by
          rw [symStepBranch3Idx_val]; exact hb0_eq
        refine hpair hbeq _ _ L M ?_ ?_
        · intro j
          rw [symStepBranch3L_apply]
          have hj : j.val < b.1.val - 2 :=
            Nat.lt_of_lt_of_eq j.isLt (congrArg (· - 2) hbeqv)
          dsimp only [motzkinSplitTwo, symMotzkinStepInv]
          rw [symMidCombine_L b L.1 M.1 (Nat.succ_ne_zero j.val)
            (by dsimp; omega)]
          exact congrArg L.1 (Fin.ext (by simp))
        · intro j
          rw [symStepBranch3M_apply]
          have hj : j.val < m + 2 - 2 * b.1.val :=
            Nat.lt_of_lt_of_eq j.isLt (congrArg (fun x => m + 2 - 2 * x) hbeqv)
          have hle1 : (symStepBranch3Idx _ _ h_full).1.val + j.val ≤ b.1.val + j.val :=
            Nat.le_of_eq (congrArg (· + j.val) hbeqv)
          have hle2 : b.1.val ≤ (symStepBranch3Idx _ _ h_full).1.val := Nat.le_of_eq hbeqv.symm
          have hi1 : b.1.val ≤ (symStepBranch3Idx _ _ h_full).1.val + j.val :=
            Nat.le_trans hle2 (Nat.le_add_right _ _)
          have hi2 : (symStepBranch3Idx _ _ h_full).1.val + j.val < m + 2 - b.1.val :=
            by have := b.2.2; omega
          have hsub : (symStepBranch3Idx _ _ h_full).1.val + j.val - b.1.val = j.val :=
            Eq.trans (congrArg (· - b.1.val) (congrArg (· + j.val) hbeqv))
              (Nat.add_sub_cancel_left b.1.val j.val)
          dsimp only [symMotzkinStepInv]
          rw [symMidCombine_M b L.1 M.1 (by dsimp; exact hi1) (by dsimp; exact hi2)]
          exact congrArg M.1 (Fin.ext (by dsimp; exact hsub))

private lemma sum_symIdx_bij (m : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ b : SymIdx m, f (b.1.val - 2) (m + 2 - 2 * b.1.val)) =
      ∑ j ∈ Finset.Icc 3 ((m + 4) / 2), f (j - 3) (m + 4 - 2 * j) := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun b => 2 ≤ b.val ∧ 2 * b.val ≤ m + 2
  have hcoe : (∑ b : SymIdx m, f (b.1.val - 2) (m + 2 - 2 * b.1.val)) =
      ∑ b ∈ S, f (b.val - 2) (m + 2 - 2 * b.val) := by
    rw [← Finset.sum_coe_sort S fun b => f (b.val - 2) (m + 2 - 2 * b.val)]
    refine Fintype.sum_equiv
      { toFun := fun b => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩
        invFun := fun b => ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  rw [hcoe]
  refine Finset.sum_bij (fun b _ => b.val + 1) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_Icc]
    omega
  · intro a ha b hb hab
    ext; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    dsimp; omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [show b.val + 1 - 3 = b.val - 2 by omega,
      show m + 4 - 2 * (b.val + 1) = m + 2 - 2 * b.val by omega]

private lemma card_motzkinPath_eq_inst (k : ℕ) [inst : Fintype (MotzkinPath k)] :
    Fintype.card (MotzkinPath k) = motzkinDiagramCount (k + 1) := by
  have hc := card_motzkinPrefix_eq k
  rw [← motzkinDiagramCount_succ_eq_motzkinNumber k] at hc
  convert hc

private lemma card_symMotzkinPath_eq_inst (k : ℕ) [inst : Fintype (SymMotzkinPath k)] :
    Fintype.card (SymMotzkinPath k) = symmetricMotzkinDiagramCount (k + 1) := by
  have hc := (symmetricMotzkinDiagramCount_succ k).symm
  convert hc

private lemma symmetricMotzkinDiagramCount_rec (n : ℕ) (hn : 4 < n) :
    symmetricMotzkinDiagramCount n =
      2 * symmetricMotzkinDiagramCount (n - 2) +
        ∑ j ∈ Finset.Icc 3 ((n + 1) / 2),
          motzkinDiagramCount (j - 2) * symmetricMotzkinDiagramCount (n + 2 - 2 * j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 2 = m + 1 by omega,
    symmetricMotzkinDiagramCount_succ (m + 2),
    symmetricMotzkinDiagramCount_succ m,
    Fintype.card_congr (symMotzkinStepEquiv m),
    Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  have hprod :
      (∑ b : SymIdx m, Fintype.card (MotzkinPath (b.1.val - 2) ×
          SymMotzkinPath (m + 2 - 2 * b.1.val))) =
        ∑ b : SymIdx m, motzkinDiagramCount ((b.1.val - 2) + 1) *
          symmetricMotzkinDiagramCount ((m + 2 - 2 * b.1.val) + 1) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.card_prod, card_motzkinPath_eq_inst, card_symMotzkinPath_eq_inst]
  rw [hprod, sum_symIdx_bij m (fun a c => motzkinDiagramCount (a + 1) *
    symmetricMotzkinDiagramCount (c + 1))]
  have hcongr :
      (∑ j ∈ Finset.Icc 3 ((m + 4) / 2),
        motzkinDiagramCount ((j - 3) + 1) *
          symmetricMotzkinDiagramCount ((m + 4 - 2 * j) + 1)) =
      ∑ j ∈ Finset.Icc 3 ((m + 3 + 1) / 2),
        motzkinDiagramCount (j - 2) *
          symmetricMotzkinDiagramCount (m + 3 + 2 - 2 * j) := by
    rw [show (m + 3 + 1) / 2 = (m + 4) / 2 by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [show (j - 3) + 1 = j - 2 by omega,
      show (m + 4 - 2 * j) + 1 = m + 3 + 2 - 2 * j by omega]
  rw [hcongr]
  ring

end Clause7

section Clause8

private abbrev NonnegPref (n : ℕ) : Type :=
  {q : Fin n → Fin 3 // ∀ t ≤ n, 0 ≤ pathHeight q t}

private def symHalfMirror {m : ℕ} (q : Fin m → Fin 3) : Fin (2 * m) → Fin 3 :=
  fun i =>
    if h : i.val < m then q ⟨i.val, h⟩
    else (q ⟨2 * m - 1 - i.val, by have := i.isLt; omega⟩).rev

private lemma symHalfMirror_lt {m : ℕ} (q : Fin m → Fin 3) {i : Fin (2 * m)} (hi : i.val < m) :
    symHalfMirror q i = q ⟨i.val, hi⟩ := my_dite_pos hi

private lemma symHalfMirror_ge {m : ℕ} (q : Fin m → Fin 3)
    {i : Fin (2 * m)} (hi : m ≤ i.val) :
    symHalfMirror q i = (q ⟨2 * m - 1 - i.val, by have := i.isLt; omega⟩).rev :=
  my_dite_neg (by omega)

private lemma symHalfMirror_symm {m : ℕ} (q : Fin m → Fin 3) :
    ∀ i : Fin (2 * m), symHalfMirror q i.rev = (symHalfMirror q i).rev := by
  intro i
  have hi_lt := i.isLt
  have hrev : i.rev.val = 2 * m - 1 - i.val := by rw [Fin.val_rev]; omega
  by_cases hi : i.val < m
  · rw [symHalfMirror_ge q (by omega), symHalfMirror_lt q hi]
    congr 1
    exact congrArg q (Fin.ext (by dsimp; omega))
  · rw [symHalfMirror_lt q (by omega), symHalfMirror_ge q (by omega), Fin.rev_rev]
    exact congrArg q (Fin.ext (by dsimp; omega))

private lemma pathHeight_symHalfMirror_le {m : ℕ} (q : Fin m → Fin 3) :
    ∀ t ≤ m, pathHeight (symHalfMirror q) t = pathHeight q t := by
  intro t ht
  induction t with
  | zero => rw [pathHeight_zero, pathHeight_zero]
  | succ t ih =>
    rw [pathHeight_succ (symHalfMirror q) (by omega), pathHeight_succ q (by omega),
      ih (by omega), symHalfMirror_lt q (by dsimp; omega)]

private lemma symHalfMirror_prop {m : ℕ} (q : NonnegPref m) :
    (∀ t ≤ 2 * m, 0 ≤ pathHeight (symHalfMirror q.1) t) ∧
      ∑ i : Fin (2 * m), motzkinStep (symHalfMirror q.1 i) = 0 := by
  have hsum := sum_motzkinStep_eq_zero_of_sym (symHalfMirror q.1) (symHalfMirror_symm q.1)
  refine ⟨fun t ht => ?_, hsum⟩
  rcases le_or_gt t m with hle | hgt
  · rw [pathHeight_symHalfMirror_le q.1 t hle]
    exact q.2 t hle
  · have hrev := pathHeight_rev (symHalfMirror q.1) hsum (symHalfMirror_symm q.1) (2 * m - t)
      (by omega)
    rw [show 2 * m - (2 * m - t) = t by omega] at hrev
    rw [hrev, pathHeight_symHalfMirror_le q.1 (2 * m - t) (by omega)]
    exact q.2 (2 * m - t) (by omega)

private def symMotzkinEvenEquiv (m : ℕ) : SymMotzkinPath (2 * m) ≃ NonnegPref m where
  toFun p :=
    let f : Fin m → Fin 3 := fun j => p.1 ⟨j.val, by omega⟩
    have hph : ∀ t ≤ m, pathHeight f t = pathHeight p.1 t := by
      intro t ht
      induction t with
      | zero => rw [pathHeight_zero, pathHeight_zero]
      | succ t ih =>
        rw [pathHeight_succ f (by omega), pathHeight_succ p.1 (by omega), ih (by omega)]
    ⟨f, fun t ht => by rw [hph t ht]; exact p.2.1.1 t (by omega)⟩
  invFun q :=
    ⟨symHalfMirror q.1, ⟨fun t ht => (symHalfMirror_prop q).1 t ht,
      (symHalfMirror_prop q).2⟩, symHalfMirror_symm q.1⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    dsimp only
    have hi_lt := i.isLt
    by_cases hi : i.val < m
    · rw [symHalfMirror_lt _ hi]
    · rw [symHalfMirror_ge _ (by omega)]
      let k : Fin (2 * m) := ⟨2 * m - 1 - i.val, by omega⟩
      have hk : k.rev = i := Fin.ext (by rw [Fin.val_rev]; dsimp [k]; omega)
      change (p.1 ⟨k.val, by dsimp [k]; omega⟩).rev = p.1 i
      have hk' : (⟨k.val, by dsimp [k]; omega⟩ : Fin (2 * m)) = k := Fin.ext rfl
      rw [hk', ← p.2.2 k, hk]
  right_inv q := by
    apply Subtype.ext
    funext j
    dsimp only
    rw [symHalfMirror_lt _ (by dsimp; exact j.isLt)]

private lemma card_nonnegPref_eq (m : ℕ) [inst : Fintype (NonnegPref m)] :
    Fintype.card (NonnegPref m) = symmetricMotzkinDiagramCount (2 * m + 1) := by
  classical
  have h1 := card_symMotzkinPath_eq_inst (2 * m)
  have h2 : Fintype.card (SymMotzkinPath (2 * m)) = Fintype.card (NonnegPref m) :=
    Fintype.card_congr (symMotzkinEvenEquiv m)
  rw [← h2]
  convert h1

private def snocStep {m : ℕ} (q : Fin m → Fin 3) (s : Fin 3) : Fin (m + 1) → Fin 3 :=
  fun i => if h : i.val < m then q ⟨i.val, h⟩ else s

private lemma snocStep_lt {m : ℕ} (q : Fin m → Fin 3) (s : Fin 3)
    {i : Fin (m + 1)} (hi : i.val < m) : snocStep q s i = q ⟨i.val, hi⟩ := my_dite_pos hi

private lemma snocStep_last {m : ℕ} (q : Fin m → Fin 3) (s : Fin 3) :
    snocStep q s ⟨m, Nat.lt_succ_self m⟩ = s := my_dite_neg (by dsimp; omega)

private lemma pathHeight_snocStep_le {m : ℕ} (q : Fin m → Fin 3) (s : Fin 3) :
    ∀ t ≤ m, pathHeight (snocStep q s) t = pathHeight q t := by
  intro t ht
  induction t with
  | zero => rw [pathHeight_zero, pathHeight_zero]
  | succ t ih =>
    rw [pathHeight_succ (snocStep q s) (by omega), pathHeight_succ q (by omega),
      ih (by omega), snocStep_lt q s (by dsimp; omega)]

private lemma pathHeight_snocStep_top {m : ℕ} (q : Fin m → Fin 3) (s : Fin 3) :
    pathHeight (snocStep q s) (m + 1) = pathHeight q m + motzkinStep s := by
  rw [pathHeight_succ (snocStep q s) (Nat.lt_succ_self m),
    pathHeight_snocStep_le q s m le_rfl, snocStep_last]

private noncomputable def nonnegPrefSuccEquiv (m : ℕ) :
    NonnegPref (m + 1) ⊕ MotzkinPath m ≃ NonnegPref m × Fin 3 where
  toFun
    | Sum.inl p =>
      let f : Fin m → Fin 3 := fun j => p.1 ⟨j.val, by omega⟩
      have hph : ∀ t ≤ m, pathHeight f t = pathHeight p.1 t := by
        intro t ht
        induction t with
        | zero => rw [pathHeight_zero, pathHeight_zero]
        | succ t ih =>
          rw [pathHeight_succ f (by omega), pathHeight_succ p.1 (by omega), ih (by omega)]
      (⟨f, fun t ht => by rw [hph t ht]; exact p.2 t (by omega)⟩,
        p.1 ⟨m, Nat.lt_succ_self m⟩)
    | Sum.inr q => (⟨q.1, q.2.1⟩, (0 : Fin 3))
  invFun x :=
    open Classical in
    if hf : pathHeight x.1.1 m = 0 ∧ x.2 = 0 then
      Sum.inr ⟨x.1.1, x.1.2, by rw [← pathHeight_top]; exact hf.1⟩
    else
      Sum.inl ⟨snocStep x.1.1 x.2, fun t ht => by
        rcases le_or_gt t m with hle | hgt
        · rw [pathHeight_snocStep_le x.1.1 x.2 t hle]
          exact x.1.2 t hle
        · have htm : t = m + 1 := by omega
          rw [htm, pathHeight_snocStep_top]
          have hqm := x.1.2 m le_rfl
          by_cases hm0 : pathHeight x.1.1 m = 0
          · have hs0 : x.2 ≠ 0 := fun hs => hf ⟨hm0, hs⟩
            have := Fin.isLt x.2
            have hne : x.2.val ≠ 0 := fun h => hs0 (Fin.ext h)
            unfold motzkinStep
            omega
          · have hge := motzkinStep_ge_neg_one x.2
            omega⟩
  left_inv x := by
    classical
    rcases x with p | q
    · dsimp only
      have htop := p.2 (m + 1) le_rfl
      have hsucc := pathHeight_succ p.1 (Nat.lt_succ_self m)
      have hphm : pathHeight (fun j : Fin m => p.1 ⟨j.val, by omega⟩) m = pathHeight p.1 m := by
        have h : ∀ t ≤ m, pathHeight (fun j : Fin m => p.1 ⟨j.val, by omega⟩) t =
            pathHeight p.1 t := by
          intro t ht
          induction t with
          | zero => rw [pathHeight_zero, pathHeight_zero]
          | succ t ih =>
            rw [pathHeight_succ _ (by omega), pathHeight_succ p.1 (by omega), ih (by omega)]
        exact h m le_rfl
      have hnot : ¬ (pathHeight (fun j : Fin m => p.1 ⟨j.val, by omega⟩) m = 0 ∧
          p.1 ⟨m, Nat.lt_succ_self m⟩ = 0) := by
        rintro ⟨hm0, hs0⟩
        rw [hphm] at hm0
        rw [hm0, hs0] at hsucc
        have hm0step : motzkinStep 0 = -1 := rfl
        omega
      rw [my_dite_neg hnot]
      apply congrArg Sum.inl
      apply Subtype.ext
      funext i
      dsimp only
      have hi := i.isLt
      by_cases hil : i.val < m
      · rw [snocStep_lt _ _ hil]
      · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [him, snocStep_last]
    · dsimp only
      have hq0 : pathHeight q.1 m = 0 := by rw [pathHeight_top]; exact q.2.2
      rw [my_dite_pos ⟨hq0, rfl⟩]
  right_inv x := by
    classical
    rcases x with ⟨q, s⟩
    dsimp only
    by_cases hf : pathHeight q.1 m = 0 ∧ s = 0
    · rw [my_dite_pos hf]
      exact Prod.ext (Subtype.ext rfl) hf.2.symm
    · rw [my_dite_neg hf]
      dsimp only
      refine Prod.ext (Subtype.ext (funext fun j => ?_)) (snocStep_last q.1 s)
      dsimp only
      rw [snocStep_lt q.1 s j.isLt]

private lemma card_nonnegPref_succ (m : ℕ)
    [Fintype (NonnegPref (m + 1))] [Fintype (MotzkinPath m)] [Fintype (NonnegPref m)] :
    Fintype.card (NonnegPref (m + 1)) + Fintype.card (MotzkinPath m) =
      3 * Fintype.card (NonnegPref m) := by
  have hc := Fintype.card_congr (nonnegPrefSuccEquiv m)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  omega

private noncomputable def lastZero {m : ℕ} (p : NonnegPref m) : ℕ :=
  ((Finset.range (m + 1)).filter fun t => pathHeight p.1 t = 0).max'
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), pathHeight_zero p.1⟩⟩

private lemma lastZero_le {m : ℕ} (p : NonnegPref m) : lastZero p ≤ m := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (m + 1)).filter fun t => pathHeight p.1 t = 0)
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), pathHeight_zero p.1⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact Nat.lt_succ_iff.mp hmem.1

private lemma lastZero_eq_zero {m : ℕ} (p : NonnegPref m) :
    pathHeight p.1 (lastZero p) = 0 := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.range (m + 1)).filter fun t => pathHeight p.1 t = 0)
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), pathHeight_zero p.1⟩⟩
  rw [Finset.mem_filter] at hmem
  exact hmem.2

private lemma lastZero_pos_after {m : ℕ} (p : NonnegPref m) {u : ℕ}
    (hu1 : lastZero p < u) (hu2 : u ≤ m) : 0 < pathHeight p.1 u := by
  have hge := p.2 u hu2
  have hne : pathHeight p.1 u ≠ 0 := by
    intro hz
    have hmem : u ∈ (Finset.range (m + 1)).filter fun t => pathHeight p.1 t = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz⟩
    have hle : u ≤ lastZero p := Finset.le_max' _ u hmem
    omega
  omega

private lemma lastZero_step_eq_two {m : ℕ} (p : NonnegPref m) (hlt : lastZero p < m) :
    p.1 ⟨lastZero p, hlt⟩ = 2 := by
  have hpos := lastZero_pos_after p (Nat.lt_succ_self (lastZero p)) hlt
  rw [pathHeight_succ p.1 hlt, lastZero_eq_zero p] at hpos
  have := Fin.isLt (p.1 ⟨lastZero p, hlt⟩)
  unfold motzkinStep at hpos
  exact Fin.ext (by omega)

private def nonnegCombine {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3) : Fin m → Fin 3 :=
  fun i =>
    if h1 : i.val < j.val then L ⟨i.val, h1⟩
    else if h2 : i.val = j.val then 2
    else R ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩

private lemma nonnegCombine_lt {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3)
    {i : Fin m} (hi : i.val < j.val) : nonnegCombine j L R i = L ⟨i.val, hi⟩ :=
  my_dite_pos hi

private lemma nonnegCombine_mid {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3) :
    nonnegCombine j L R j = 2 := by
  unfold nonnegCombine
  rw [my_dite_neg (lt_irrefl j.val), my_dite_pos rfl]

private lemma nonnegCombine_gt {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3)
    {i : Fin m} (hi : j.val < i.val) :
    nonnegCombine j L R i = R ⟨i.val - (j.val + 1), by have := i.isLt; omega⟩ := by
  unfold nonnegCombine
  rw [my_dite_neg (by omega), my_dite_neg (by omega)]

private lemma pathHeight_nonnegCombine_le {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3) :
    ∀ t ≤ j.val, pathHeight (nonnegCombine j L R) t = pathHeight L t := by
  intro t ht
  induction t with
  | zero => rw [pathHeight_zero, pathHeight_zero]
  | succ t ih =>
    rw [pathHeight_succ (nonnegCombine j L R) (by have := j.isLt; omega),
      pathHeight_succ L (by omega), ih (by omega), nonnegCombine_lt j L R (by dsimp; omega)]

private lemma pathHeight_nonnegCombine_gt {m : ℕ} (j : Fin m)
    (L : Fin j.val → Fin 3) (R : Fin (m - 1 - j.val) → Fin 3) (hL0 : pathHeight L j.val = 0) :
    ∀ k ≤ m - 1 - j.val,
      pathHeight (nonnegCombine j L R) (j.val + 1 + k) = 1 + pathHeight R k := by
  intro k hk
  induction k with
  | zero =>
    rw [pathHeight_zero, show j.val + 1 + 0 = j.val + 1 by omega,
      pathHeight_succ (nonnegCombine j L R) j.isLt,
      pathHeight_nonnegCombine_le j L R j.val le_rfl, hL0]
    have hmj : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.ext rfl
    rw [hmj, nonnegCombine_mid]
    rfl
  | succ k ih =>
    have hj := j.isLt
    rw [show j.val + 1 + (k + 1) = (j.val + 1 + k) + 1 by omega,
      pathHeight_succ (nonnegCombine j L R) (by omega), ih (by omega),
      pathHeight_succ R (by omega), nonnegCombine_gt j L R (by dsimp; omega)]
    have hsub : (⟨j.val + 1 + k - (j.val + 1), by omega⟩ : Fin (m - 1 - j.val)) =
        ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hsub]
    ring

private lemma nonnegCombine_prop {m : ℕ} (j : Fin m)
    (L : MotzkinPath j.val) (R : NonnegPref (m - 1 - j.val)) :
    ∀ t ≤ m, 0 ≤ pathHeight (nonnegCombine j L.1 R.1) t := by
  intro t ht
  have hL0 : pathHeight L.1 j.val = 0 := by rw [pathHeight_top]; exact L.2.2
  rcases le_or_gt t j.val with hle | hgt
  · rw [pathHeight_nonnegCombine_le j L.1 R.1 t hle]
    exact L.2.1 t hle
  · have ht_eq : t = j.val + 1 + (t - (j.val + 1)) := by omega
    rw [ht_eq, pathHeight_nonnegCombine_gt j L.1 R.1 hL0 (t - (j.val + 1)) (by omega)]
    have hR := R.2 (t - (j.val + 1)) (by omega)
    omega

private lemma lastZero_nonnegCombine {m : ℕ} (j : Fin m)
    (L : MotzkinPath j.val) (R : NonnegPref (m - 1 - j.val)) :
    lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ = j.val := by
  have hj := j.isLt
  have hL0 : pathHeight L.1 j.val = 0 := by rw [pathHeight_top]; exact L.2.2
  have hzj : pathHeight (nonnegCombine j L.1 R.1) j.val = 0 := by
    rw [pathHeight_nonnegCombine_le j L.1 R.1 j.val le_rfl, hL0]
  have hle1 : j.val ≤ lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ :=
    Finset.le_max' _ j.val (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hzj⟩)
  have hle2 : lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ ≤ j.val := by
    by_contra hgt
    have hz := lastZero_eq_zero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩
    have hle_m := lastZero_le ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩
    set t := lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩
    have ht_eq : t = j.val + 1 + (t - (j.val + 1)) := by omega
    change pathHeight (nonnegCombine j L.1 R.1) t = 0 at hz
    rw [ht_eq, pathHeight_nonnegCombine_gt j L.1 R.1 hL0 (t - (j.val + 1)) (by omega)] at hz
    have hR := R.2 (t - (j.val + 1)) (by omega)
    omega
  omega

private noncomputable def decompRight {m : ℕ} (p : NonnegPref m) (hlt : lastZero p < m) :
    Σ j : Fin m, MotzkinPath j.val × NonnegPref (m - 1 - j.val) :=
  let j : Fin m := ⟨lastZero p, hlt⟩
  have hphL : ∀ t ≤ j.val, pathHeight (fun i : Fin j.val => p.1 ⟨i.val, by omega⟩) t =
      pathHeight p.1 t := by
    intro t ht
    induction t with
    | zero => rw [pathHeight_zero, pathHeight_zero]
    | succ t ih =>
      rw [pathHeight_succ _ (by omega), pathHeight_succ p.1 (by omega), ih (by omega)]
  let L : MotzkinPath j.val :=
    ⟨fun i => p.1 ⟨i.val, by omega⟩,
      fun t ht => by
        change 0 ≤ pathHeight (fun i : Fin j.val => p.1 ⟨i.val, by omega⟩) t
        rw [hphL t ht]; exact p.2 t (by omega),
      by rw [← pathHeight_top, hphL j.val le_rfl]; exact lastZero_eq_zero p⟩
  have hphR : ∀ u ≤ m - 1 - j.val,
      pathHeight (fun i : Fin (m - 1 - j.val) => p.1 ⟨j.val + 1 + i.val, by omega⟩) u =
        pathHeight p.1 (j.val + 1 + u) - 1 := by
    intro u hu
    induction u with
    | zero =>
      rw [pathHeight_zero, show j.val + 1 + 0 = j.val + 1 by omega,
        pathHeight_succ p.1 hlt, lastZero_eq_zero p,
        show (⟨j.val, hlt⟩ : Fin m) = ⟨lastZero p, hlt⟩ from rfl,
        lastZero_step_eq_two p hlt]
      rfl
    | succ u ih =>
      rw [pathHeight_succ _ (by omega), ih (by omega),
        show j.val + 1 + (u + 1) = (j.val + 1 + u) + 1 by omega,
        pathHeight_succ p.1 (by omega)]
      ring
  let R : NonnegPref (m - 1 - j.val) :=
    ⟨fun i => p.1 ⟨j.val + 1 + i.val, by omega⟩, fun u hu => by
      change 0 ≤ pathHeight
        (fun i : Fin (m - 1 - j.val) => p.1 ⟨j.val + 1 + i.val, by omega⟩) u
      rw [hphR u hu]
      have hjv : j.val = lastZero p := rfl
      have hpos := lastZero_pos_after p (u := j.val + 1 + u)
        (by rw [hjv]; omega) (by omega)
      omega⟩
  ⟨j, L, R⟩

private noncomputable def nonnegPrefDecompEquiv (m : ℕ) :
    NonnegPref m ≃
      MotzkinPath m ⊕ Σ j : Fin m, MotzkinPath j.val × NonnegPref (m - 1 - j.val) where
  toFun p :=
    open Classical in
    if hfull : lastZero p = m then
      Sum.inl ⟨p.1, p.2, by
        have hz := lastZero_eq_zero p
        rw [hfull] at hz
        rw [← pathHeight_top]
        exact hz⟩
    else
      Sum.inr (decompRight p (lt_of_le_of_ne (lastZero_le p) hfull))
  invFun
    | Sum.inl L => ⟨L.1, L.2.1⟩
    | Sum.inr ⟨j, L, R⟩ => ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩
  left_inv p := by
    classical
    dsimp only
    by_cases hfull : lastZero p = m
    · rw [my_dite_pos hfull]
    · have hlt : lastZero p < m := lt_of_le_of_ne (lastZero_le p) hfull
      rw [my_dite_neg hfull]
      apply Subtype.ext
      funext i
      dsimp only [decompRight]
      have hi := i.isLt
      rcases lt_trichotomy i.val (lastZero p) with hlt_i | heq_i | hgt_i
      · rw [nonnegCombine_lt _ _ _ (by dsimp; exact hlt_i)]
      · have hi_eq : i = ⟨lastZero p, hlt⟩ := Fin.ext heq_i
        rw [hi_eq, nonnegCombine_mid, lastZero_step_eq_two p hlt]
      · rw [nonnegCombine_gt _ _ _ (by dsimp; exact hgt_i)]
        exact congrArg p.1 (Fin.ext (by dsimp; omega))
  right_inv x := by
    classical
    dsimp only
    rcases x with L | ⟨j, L, R⟩
    · have hfull : lastZero ⟨L.1, L.2.1⟩ = m := by
        refine le_antisymm (lastZero_le _) ?_
        have hm0 : pathHeight L.1 m = 0 := by rw [pathHeight_top]; exact L.2.2
        exact Finset.le_max' _ m
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), hm0⟩)
      rw [my_dite_pos hfull]
    · have hfull : lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ ≠ m := by
        rw [lastZero_nonnegCombine]
        exact ne_of_lt j.isLt
      rw [my_dite_neg hfull]
      dsimp only [decompRight]
      apply congrArg Sum.inr
      have hj_eq : (⟨lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩,
          lt_of_le_of_ne (lastZero_le _) hfull⟩ : Fin m) = j :=
        Fin.ext (lastZero_nonnegCombine j L R)
      refine Sigma.ext hj_eq ?_
      have hpair : ∀ {j₁ j₂ : Fin m} (hj : j₁ = j₂)
          (L₁ : MotzkinPath j₁.val) (R₁ : NonnegPref (m - 1 - j₁.val))
          (L₂ : MotzkinPath j₂.val) (R₂ : NonnegPref (m - 1 - j₂.val))
          (hL : ∀ i : Fin j₁.val, L₁.1 i = L₂.1 ⟨i.val, by rw [← hj]; exact i.isLt⟩)
          (hR : ∀ i : Fin (m - 1 - j₁.val),
            R₁.1 i = R₂.1 ⟨i.val, by rw [← hj]; exact i.isLt⟩),
          HEq (L₁, R₁) (L₂, R₂) := by
        intro j₁ j₂ hj L₁ R₁ L₂ R₂ hL hR
        subst hj; rw [heq_iff_eq]
        exact Prod.ext (Subtype.ext (funext hL)) (Subtype.ext (funext hR))
      refine hpair hj_eq _ _ L R ?_ ?_
      · intro i
        have hi' : i.val < j.val := Nat.lt_of_lt_of_eq i.isLt (congrArg Fin.val hj_eq)
        dsimp only
        rw [nonnegCombine_lt j L.1 R.1 hi']
      · intro i
        have hi' : i.val < m - 1 - j.val :=
          Nat.lt_of_lt_of_eq i.isLt (congrArg (fun x : Fin m => m - 1 - x.val) hj_eq)
        have hlz : lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ = j.val :=
          lastZero_nonnegCombine j L R
        have hlt_gt : j.val < lastZero ⟨nonnegCombine j L.1 R.1, nonnegCombine_prop j L R⟩ + 1 +
            i.val := by have := Nat.le_of_eq hlz.symm; omega
        dsimp only
        rw [nonnegCombine_gt j L.1 R.1 hlt_gt]
        exact congrArg R.1 (Fin.ext (by
          dsimp
          exact Eq.trans (congrArg (fun t => t + 1 + i.val - (j.val + 1)) hlz)
            (Nat.add_sub_cancel_left (j.val + 1) i.val)))

private lemma clause8_recurrence :
    let a : ℕ → ℕ := fun k => if k = 0 then 1 else symmetricMotzkinDiagramCount (2 * k - 1)
    ∀ n, 1 ≤ n →
      a n = ∑ j ∈ Finset.range n, motzkinDiagramCount (j + 1) * a (n - 1 - j) ∧
        (a (n + 1) : ℤ) = 3 * a n - motzkinDiagramCount n := by
  classical
  intro a n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha_succ : ∀ k, a (k + 1) = Fintype.card (NonnegPref k) := by
    intro k
    dsimp only [a]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, card_nonnegPref_eq k]
  have ha0 : a 0 = 1 := rfl
  constructor
  · have hc := Fintype.card_congr (nonnegPrefDecompEquiv m)
    rw [Fintype.card_sum, Fintype.card_sigma] at hc
    have hsum :
        (∑ j : Fin m, Fintype.card (MotzkinPath j.val × NonnegPref (m - 1 - j.val))) =
          ∑ j ∈ Finset.range m, motzkinDiagramCount (j + 1) * a (m - j) := by
      have h1 :
          (∑ j : Fin m, Fintype.card (MotzkinPath j.val × NonnegPref (m - 1 - j.val))) =
            ∑ j : Fin m, motzkinDiagramCount (j.val + 1) * a (m - j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, card_motzkinPath_eq_inst j.val,
          show m - j.val = (m - 1 - j.val) + 1 by omega, ha_succ]
      rw [h1, Fin.sum_univ_eq_sum_range (fun j => motzkinDiagramCount (j + 1) * a (m - j))]
    rw [ha_succ m, hc, hsum, card_motzkinPath_eq_inst m]
    rw [show m + 1 - 1 = m by omega, Finset.sum_range_succ, Nat.sub_self, ha0, Nat.mul_one,
      add_comm]
  · have hsucc := card_nonnegPref_succ m
    rw [← ha_succ (m + 1), ← ha_succ m, card_motzkinPath_eq_inst m] at hsucc
    omega

end Clause8

section Clause9

private def ofDigits3 (m : ℕ) (f : Fin m → Fin 3) : ℕ :=
  ∑ i : Fin m, (f i).val * 3 ^ i.val

private lemma ofDigits3_lt (m : ℕ) (f : Fin m → Fin 3) : ofDigits3 m f < 3 ^ m := by
  induction m with
  | zero => simp [ofDigits3]
  | succ m ih =>
    rw [ofDigits3, Fin.sum_univ_succ]
    have h0 := (f 0).isLt
    have htail := ih (fun j => f j.succ)
    have hsum :
        (∑ x : Fin m, (f x.succ).val * 3 ^ (x.succ : Fin (m + 1)).val) =
          3 * ofDigits3 m (fun j => f j.succ) := by
      simp only [Fin.val_succ, pow_succ', ofDigits3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Fin.val_zero, pow_zero, Nat.mul_one, pow_succ']
    omega

private lemma digits3_ofDigits3_add (m : ℕ) (f : Fin m → Fin 3) (y : ℕ) (hy : y ≠ 0) :
    Nat.digits 3 (ofDigits3 m f + y * 3 ^ m) =
      (List.ofFn fun i : Fin m => (f i).val) ++ Nat.digits 3 y := by
  induction m generalizing y with
  | zero => simp [ofDigits3]
  | succ m ih =>
    rw [ofDigits3, Fin.sum_univ_succ, List.ofFn_succ]
    have hsum :
        (∑ x : Fin m, (f x.succ).val * 3 ^ (x.succ : Fin (m + 1)).val) =
          3 * ofDigits3 m (fun j => f j.succ) := by
      simp only [Fin.val_succ, pow_succ', ofDigits3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Fin.val_zero, pow_zero, Nat.mul_one, pow_succ']
    have heq :
        (f 0).val + 3 * ofDigits3 m (fun j => f j.succ) + y * (3 * 3 ^ m) =
          (f 0).val + 3 * (ofDigits3 m (fun j => f j.succ) + y * 3 ^ m) := by ring
    have hne : ofDigits3 m (fun j => f j.succ) + y * 3 ^ m ≠ 0 := by
      have hp : 0 < 3 ^ m := pow_pos (by decide) m
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy
      have hmul : 0 < y * 3 ^ m := Nat.mul_pos hy1 hp
      omega
    rw [heq, Nat.digits_add 3 (by decide) (f 0).val _ (f 0).isLt (Or.inr hne),
      ih (fun j => f j.succ) y hy]
    rfl

private lemma exists_ofDigits3 (m r : ℕ) (hr : r < 3 ^ m) :
    ∃ f : Fin m → Fin 3, ofDigits3 m f = r := by
  induction m generalizing r with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hr
    exact ⟨Fin.elim0, by simp [ofDigits3, hr]⟩
  | succ m ih =>
    have hr3 : r / 3 < 3 ^ m := by rw [pow_succ'] at hr; omega
    obtain ⟨g, hg⟩ := ih (r / 3) hr3
    let f : Fin (m + 1) → Fin 3 := Fin.cons ⟨r % 3, Nat.mod_lt r (by decide)⟩ g
    refine ⟨f, ?_⟩
    rw [ofDigits3, Fin.sum_univ_succ]
    have hsum :
        (∑ x : Fin m, (f x.succ).val * 3 ^ (x.succ : Fin (m + 1)).val) = 3 * ofDigits3 m g := by
      simp only [f, Fin.cons_succ, Fin.val_succ, pow_succ', ofDigits3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, show f 0 = ⟨r % 3, Nat.mod_lt r (by decide)⟩ from Fin.cons_zero _ _,
      hg, Fin.val_zero, pow_zero, Nat.mul_one, Nat.mod_add_div r 3]

private lemma list_ofFn_sum {m : ℕ} (g : Fin m → ℕ) :
    (List.ofFn g).sum = ∑ i : Fin m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih (fun j => g j.succ)]

private lemma pathHeight_add_eq_sum_val {m : ℕ} (f : Fin m → Fin 3) :
    pathHeight f m + m = ∑ i : Fin m, ((f i).val : ℤ) := by
  rw [pathHeight_top]
  have h1 :
      (∑ i : Fin m, motzkinStep (f i)) + (m : ℤ) = ∑ i : Fin m, (motzkinStep (f i) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold motzkinStep
  ring

private noncomputable abbrev cInt (m : ℕ) (h : ℤ) : ℕ :=
  (Finset.univ.filter fun f : Fin m → Fin 3 => pathHeight f m = h).card

private noncomputable abbrev goodCount (m : ℕ) (h : ℤ) : ℕ :=
  (Finset.univ.filter fun p : NonnegPref m => pathHeight p.1 m = h).card

private lemma decode_digits3_inj {m q₁ q₂ : ℕ} (hq1 : q₁ = 1 ∨ q₁ = 2)
    (hq2 : q₂ = 1 ∨ q₂ = 2) (f₁ f₂ : Fin m → Fin 3)
    (h : ofDigits3 m f₁ + q₁ * 3 ^ m = ofDigits3 m f₂ + q₂ * 3 ^ m) :
    q₁ = q₂ ∧ f₁ = f₂ := by
  have hl1 := ofDigits3_lt m f₁
  have hl2 := ofDigits3_lt m f₂
  have hq : q₁ = q₂ := by
    rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> omega
  refine ⟨hq, ?_⟩
  subst hq
  have hdig := congrArg (Nat.digits 3) h
  rw [digits3_ofDigits3_add m f₁ q₁ (by rcases hq1 with rfl | rfl <;> omega),
    digits3_ofDigits3_add m f₂ q₁ (by rcases hq1 with rfl | rfl <;> omega)] at hdig
  have hlist :
      List.ofFn (fun i : Fin m => (f₁ i).val) =
        List.ofFn (fun i : Fin m => (f₂ i).val) :=
    List.append_cancel_right hdig
  funext i
  have hel := congrArg (fun l : List ℕ => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hel
  exact Fin.ext hel

private lemma div_pow3_cases {m k : ℕ} (h1 : 3 ^ m ≤ k) (h2 : k < 3 ^ (m + 1)) :
    k / 3 ^ m = 1 ∨ k / 3 ^ m = 2 := by
  have hp : 0 < 3 ^ m := pow_pos (by decide) m
  have h1' : 1 ≤ k / 3 ^ m := Nat.div_pos h1 hp
  have h2' : k / 3 ^ m < 3 := by
    by_contra hge
    have hq3 : 3 ≤ k / 3 ^ m := by omega
    have h3 : 3 ^ m * 3 ≤ 3 ^ m * (k / 3 ^ m) := Nat.mul_le_mul_left (3 ^ m) hq3
    have hdiv := Nat.div_add_mod k (3 ^ m)
    rw [pow_succ', mul_comm 3 (3 ^ m)] at h2
    omega
  omega

private noncomputable def base3Decode (m k : ℕ) : Fin m → Fin 3 :=
  Classical.choose (exists_ofDigits3 m (k % 3 ^ m) (Nat.mod_lt k (pow_pos (by decide) m)))

private lemma ofDigits3_base3Decode (m k : ℕ) :
    ofDigits3 m (base3Decode m k) = k % 3 ^ m :=
  Classical.choose_spec (exists_ofDigits3 m (k % 3 ^ m) (Nat.mod_lt k (pow_pos (by decide) m)))

private lemma pathHeight_base3Decode {m k : ℕ}
    (hk : k ∈ (Finset.Ico (3 ^ m) (3 ^ (m + 1))).filter fun k => (Nat.digits 3 k).sum = m + 1) :
    pathHeight (base3Decode m k) m = (if k / 3 ^ m = 1 then 0 else -1) := by
  have hkf := Finset.mem_filter.mp hk
  have hIco := Finset.mem_Ico.mp hkf.1
  have hq := div_pow3_cases hIco.1 hIco.2
  have hdiv := Nat.div_add_mod k (3 ^ m)
  have hf := ofDigits3_base3Decode m k
  have hk_eq : ofDigits3 m (base3Decode m k) + (k / 3 ^ m) * 3 ^ m = k := by
    rw [hf, mul_comm]; exact hdiv.symm.trans (add_comm _ _) |> Eq.symm
  have hdig :
      Nat.digits 3 k =
        (List.ofFn fun i : Fin m => (base3Decode m k i).val) ++ [k / 3 ^ m] := by
    have hq0 : k / 3 ^ m ≠ 0 := by omega
    have hq3 : k / 3 ^ m < 3 := by omega
    nth_rw 1 [← hk_eq]
    rw [digits3_ofDigits3_add m (base3Decode m k) (k / 3 ^ m) hq0,
      Nat.digits_of_lt 3 (k / 3 ^ m) hq0 hq3]
  have hsum_nat : (∑ i : Fin m, (base3Decode m k i).val) + k / 3 ^ m = m + 1 := by
    have h1 := hkf.2
    rw [hdig, List.sum_append, List.sum_singleton, list_ofFn_sum] at h1
    exact h1
  have hsum_int :
      (∑ i : Fin m, ((base3Decode m k i).val : ℤ)) + ((k / 3 ^ m : ℕ) : ℤ) = m + 1 := by
    exact_mod_cast hsum_nat
  have hph := pathHeight_add_eq_sum_val (base3Decode m k)
  split_ifs with hq1
  · omega
  · omega

private noncomputable def base3Equiv (m : ℕ) :
    {k : ℕ // k ∈ (Finset.Ico (3 ^ m) (3 ^ (m + 1))).filter
        fun k => (Nat.digits 3 k).sum = m + 1} ≃
      {f : Fin m → Fin 3 // pathHeight f m = 0} ⊕
        {f : Fin m → Fin 3 // pathHeight f m = -1} where
  toFun k :=
    if hq1 : k.1 / 3 ^ m = 1 then
      Sum.inl ⟨base3Decode m k.1, by
        have h := pathHeight_base3Decode k.2
        simp only [hq1, ↓reduceIte] at h
        exact h⟩
    else
      Sum.inr ⟨base3Decode m k.1, by
        have h := pathHeight_base3Decode k.2
        simp only [hq1, ↓reduceIte] at h
        exact h⟩
  invFun
    | Sum.inl ⟨f, hf⟩ =>
      ⟨ofDigits3 m f + 1 * 3 ^ m, by
        have hlt := ofDigits3_lt m f
        have hph := pathHeight_add_eq_sum_val f
        have hdig : Nat.digits 3 (ofDigits3 m f + 1 * 3 ^ m) =
            (List.ofFn fun i : Fin m => (f i).val) ++ [1] := by
          rw [digits3_ofDigits3_add m f 1 (by decide), Nat.digits_of_lt 3 1 (by decide) (by decide)]
        have hsum : (Nat.digits 3 (ofDigits3 m f + 1 * 3 ^ m)).sum = m + 1 := by
          rw [hdig, List.sum_append, List.sum_singleton, list_ofFn_sum]
          zify
          omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [pow_succ']; omega⟩, hsum⟩⟩
    | Sum.inr ⟨f, hf⟩ =>
      ⟨ofDigits3 m f + 2 * 3 ^ m, by
        have hlt := ofDigits3_lt m f
        have hph := pathHeight_add_eq_sum_val f
        have hdig : Nat.digits 3 (ofDigits3 m f + 2 * 3 ^ m) =
            (List.ofFn fun i : Fin m => (f i).val) ++ [2] := by
          rw [digits3_ofDigits3_add m f 2 (by decide), Nat.digits_of_lt 3 2 (by decide) (by decide)]
        have hsum : (Nat.digits 3 (ofDigits3 m f + 2 * 3 ^ m)).sum = m + 1 := by
          rw [hdig, List.sum_append, List.sum_singleton, list_ofFn_sum]
          zify
          omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [pow_succ']; omega⟩, hsum⟩⟩
  left_inv k := by
    dsimp only
    have hk := Finset.mem_filter.mp k.2
    have hIco := Finset.mem_Ico.mp hk.1
    have hq := div_pow3_cases hIco.1 hIco.2
    have hdiv := Nat.div_add_mod k.1 (3 ^ m)
    have hf := ofDigits3_base3Decode m k.1
    split_ifs with hq1
    · apply Subtype.ext
      dsimp only
      rw [hf, one_mul, add_comm]
      rw [hq1, mul_one] at hdiv
      exact hdiv
    · apply Subtype.ext
      dsimp only
      have hq2 : k.1 / 3 ^ m = 2 := by omega
      rw [hf, mul_comm 2 (3 ^ m), add_comm]
      rw [hq2] at hdiv
      exact hdiv
  right_inv x := by
    dsimp only
    have hp : 0 < 3 ^ m := pow_pos (by decide) m
    rcases x with ⟨f, hf⟩ | ⟨f, hf⟩
    · have hlt := ofDigits3_lt m f
      have hdiv : (ofDigits3 m f + 1 * 3 ^ m) / 3 ^ m = 1 := by
        rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
      rw [my_dite_pos hdiv]
      apply congrArg Sum.inl
      apply Subtype.ext
      have hmod : (ofDigits3 m f + 1 * 3 ^ m) % 3 ^ m = ofDigits3 m f := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hinj := decode_digits3_inj (Or.inl rfl) (Or.inl rfl)
        (base3Decode m (ofDigits3 m f + 1 * 3 ^ m)) f
        (by rw [ofDigits3_base3Decode, hmod])
      exact hinj.2
    · have hlt := ofDigits3_lt m f
      have hdiv : (ofDigits3 m f + 2 * 3 ^ m) / 3 ^ m = 2 := by
        rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
      have hne1 : (ofDigits3 m f + 2 * 3 ^ m) / 3 ^ m ≠ 1 := by omega
      rw [my_dite_neg hne1]
      apply congrArg Sum.inr
      apply Subtype.ext
      have hmod : (ofDigits3 m f + 2 * 3 ^ m) % 3 ^ m = ofDigits3 m f := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hinj := decode_digits3_inj (Or.inr rfl) (Or.inr rfl)
        (base3Decode m (ofDigits3 m f + 2 * 3 ^ m)) f
        (by rw [ofDigits3_base3Decode, hmod])
      exact hinj.2

private lemma base3SumCount (m : ℕ) :
    ((Finset.Ico (3 ^ m) (3 ^ (m + 1))).filter
        fun k => (Nat.digits 3 k).sum = m + 1).card = cInt m 0 + cInt m (-1) := by
  classical
  have hc := Fintype.card_congr (base3Equiv m)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype, Fintype.card_subtype] at hc
  exact hc

private lemma pathHeight_rev_steps {m : ℕ} (f : Fin m → Fin 3) (t : ℕ) (ht : t ≤ m) :
    pathHeight (fun i => (f i).rev) t = - pathHeight f t := by
  induction t with
  | zero => simp [pathHeight_zero]
  | succ t ih =>
    rw [pathHeight_succ _ (by omega), pathHeight_succ f (by omega), ih (by omega),
      motzkinStep_rev]
    ring

private lemma cInt_neg (m : ℕ) (h : ℤ) : cInt m (-h) = cInt m h := by
  classical
  dsimp only [cInt]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).rev, by
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [pathHeight_rev_steps f m le_rfl, hf.2, neg_neg]⟩
      invFun := fun ⟨f, hf⟩ => ⟨fun i => (f i).rev, by
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [pathHeight_rev_steps f m le_rfl, hf.2]⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.rev_rev (f i))
      right_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.rev_rev (f i)) }

private lemma pathHeight_le_self {m : ℕ} (f : Fin m → Fin 3) (t : ℕ) (ht : t ≤ m) :
    pathHeight f t ≤ t := by
  induction t with
  | zero => rw [pathHeight_zero]; omega
  | succ t ih =>
    rw [pathHeight_succ f (by omega)]
    have h1 := motzkinStep_le_one (f ⟨t, by omega⟩)
    have h2 := ih (by omega)
    omega

private lemma firstNeg_props {m : ℕ} (f : Fin m → Fin 3)
    (hbad : ∃ t ≤ m, pathHeight f t < 0) :
    0 < Nat.find hbad ∧ Nat.find hbad ≤ m ∧ pathHeight f (Nat.find hbad) = -1 ∧
      (∀ t < Nat.find hbad, 0 ≤ pathHeight f t) := by
  classical
  have hspec := Nat.find_spec hbad
  have hmin : ∀ t < Nat.find hbad, ¬ (t ≤ m ∧ pathHeight f t < 0) :=
    fun t ht => Nat.find_min hbad ht
  have hpos : 0 < Nat.find hbad := by
    by_contra h0
    have hz : Nat.find hbad = 0 := by omega
    rw [hz, pathHeight_zero] at hspec
    omega
  have hle : Nat.find hbad ≤ m := hspec.1
  have hprev : 0 ≤ pathHeight f (Nat.find hbad - 1) := by
    by_contra hneg
    exact hmin (Nat.find hbad - 1) (by omega) ⟨by omega, by omega⟩
  have hsucc := pathHeight_succ f (k := Nat.find hbad - 1) (by omega)
  rw [show Nat.find hbad - 1 + 1 = Nat.find hbad by omega] at hsucc
  have hge := motzkinStep_ge_neg_one (f ⟨Nat.find hbad - 1, by omega⟩)
  have heq : pathHeight f (Nat.find hbad) = -1 := by omega
  refine ⟨hpos, hle, heq, fun t ht => ?_⟩
  by_contra hneg
  exact hmin t ht ⟨by omega, by omega⟩

private def reflectAt {m : ℕ} (t₀ : ℕ) (f : Fin m → Fin 3) : Fin m → Fin 3 :=
  fun i => if i.val < t₀ then f i else (f i).rev

private lemma reflectAt_invol {m : ℕ} (t₀ : ℕ) (f : Fin m → Fin 3) :
    reflectAt t₀ (reflectAt t₀ f) = f := by
  funext i
  unfold reflectAt
  split_ifs <;> simp

private lemma pathHeight_reflectAt_le {m : ℕ} (t₀ : ℕ) (f : Fin m → Fin 3) :
    ∀ t ≤ t₀, t ≤ m → pathHeight (reflectAt t₀ f) t = pathHeight f t := by
  intro t ht hm
  induction t with
  | zero => rw [pathHeight_zero, pathHeight_zero]
  | succ t ih =>
    rw [pathHeight_succ (reflectAt t₀ f) (by omega), pathHeight_succ f (by omega),
      ih (by omega) (by omega)]
    have hlt : (⟨t, by omega⟩ : Fin m).val < t₀ := by dsimp; omega
    simp only [reflectAt, hlt, ↓reduceIte]

private lemma pathHeight_reflectAt_ge {m : ℕ} (t₀ : ℕ) (f : Fin m → Fin 3)
    (ht0 : t₀ ≤ m) :
    ∀ t, t₀ ≤ t → t ≤ m →
      pathHeight (reflectAt t₀ f) t = 2 * pathHeight f t₀ - pathHeight f t := by
  intro t ht1 ht2
  obtain ⟨k, rfl⟩ : ∃ k, t = t₀ + k := ⟨t - t₀, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [pathHeight_reflectAt_le t₀ f t₀ le_rfl ht0]
    ring
  | succ k ih =>
    rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega,
      pathHeight_succ (reflectAt t₀ f) (by omega), pathHeight_succ f (by omega),
      ih (by omega) (by omega)]
    have hge : ¬ ((⟨t₀ + k, by omega⟩ : Fin m).val < t₀) := by dsimp; omega
    simp only [reflectAt, hge, ↓reduceIte, motzkinStep_rev]
    ring

private noncomputable def badReflectEquiv (m k : ℕ) :
    {f : Fin m → Fin 3 // (∃ t ≤ m, pathHeight f t < 0) ∧ pathHeight f m = (k : ℤ)} ≃
      {g : Fin m → Fin 3 // pathHeight g m = -2 - (k : ℤ)} where
  toFun
    | ⟨f, hbad, hf⟩ =>
      ⟨reflectAt (Nat.find hbad) f, by
        have hp := firstNeg_props f hbad
        rw [pathHeight_reflectAt_ge (Nat.find hbad) f hp.2.1 m hp.2.1 le_rfl, hp.2.2.1, hf]
        ring⟩
  invFun
    | ⟨g, hg⟩ =>
      ⟨reflectAt (Nat.find (⟨m, le_rfl, by omega⟩ : ∃ t ≤ m, pathHeight g t < 0)) g, by
        have hbad : ∃ t ≤ m, pathHeight g t < 0 := ⟨m, le_rfl, by omega⟩
        have hp := firstNeg_props g hbad
        set t₀ := Nat.find hbad
        have hbad' : ∃ t ≤ m, pathHeight (reflectAt t₀ g) t < 0 :=
          ⟨t₀, hp.2.1,
            by rw [pathHeight_reflectAt_le t₀ g t₀ le_rfl hp.2.1, hp.2.2.1]; omega⟩
        have hm := pathHeight_reflectAt_ge t₀ g hp.2.1 m hp.2.1 le_rfl
        rw [hp.2.2.1, hg] at hm
        exact ⟨hbad', by omega⟩⟩
  left_inv := fun ⟨f, hbad, hf⟩ => by
    classical
    apply Subtype.ext
    dsimp only
    set t₀ := Nat.find hbad
    have hp := firstNeg_props f hbad
    have hbad_g : ∃ t ≤ m, pathHeight (reflectAt t₀ f) t < 0 :=
      ⟨t₀, hp.2.1, by rw [pathHeight_reflectAt_le t₀ f t₀ le_rfl hp.2.1, hp.2.2.1]; omega⟩
    have ht_eq : Nat.find hbad_g = t₀ := by
      refine le_antisymm (Nat.find_min' hbad_g ⟨hp.2.1, by
          rw [pathHeight_reflectAt_le t₀ f t₀ le_rfl hp.2.1, hp.2.2.1]; omega⟩) ?_
      have hsp := Nat.find_spec hbad_g
      by_contra hlt
      have hnn := hp.2.2.2 (Nat.find hbad_g) (by omega)
      rw [pathHeight_reflectAt_le t₀ f _ (by omega) (by omega)] at hsp
      omega
    rw [ht_eq, reflectAt_invol]
  right_inv := fun ⟨g, hg⟩ => by
    classical
    apply Subtype.ext
    dsimp only
    have hbad : ∃ t ≤ m, pathHeight g t < 0 := ⟨m, le_rfl, by omega⟩
    set t₀ := Nat.find hbad
    have hp := firstNeg_props g hbad
    have hbad' : ∃ t ≤ m, pathHeight (reflectAt t₀ g) t < 0 :=
      ⟨t₀, hp.2.1, by rw [pathHeight_reflectAt_le t₀ g t₀ le_rfl hp.2.1, hp.2.2.1]; omega⟩
    have ht_eq : Nat.find hbad' = t₀ := by
      refine le_antisymm (Nat.find_min' hbad' ⟨hp.2.1, by
          rw [pathHeight_reflectAt_le t₀ g t₀ le_rfl hp.2.1, hp.2.2.1]; omega⟩) ?_
      have hsp := Nat.find_spec hbad'
      by_contra hlt
      have hnn := hp.2.2.2 (Nat.find hbad') (by omega)
      rw [pathHeight_reflectAt_le t₀ g _ (by omega) (by omega)] at hsp
      omega
    rw [ht_eq, reflectAt_invol]

private lemma cInt_eq_good_add (m k : ℕ) :
    cInt m (k : ℤ) = goodCount m (k : ℤ) + cInt m ((k + 2 : ℕ) : ℤ) := by
  classical
  have heq : -2 - (k : ℤ) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
  have hc1 :
      cInt m (k : ℤ) =
        goodCount m (k : ℤ) +
          Fintype.card {f : Fin m → Fin 3 //
            (∃ t ≤ m, pathHeight f t < 0) ∧ pathHeight f m = (k : ℤ)} := by
    have he :
        {f : Fin m → Fin 3 // pathHeight f m = (k : ℤ)} ≃
          {p : NonnegPref m // pathHeight p.1 m = (k : ℤ)} ⊕
            {f : Fin m → Fin 3 //
              (∃ t ≤ m, pathHeight f t < 0) ∧ pathHeight f m = (k : ℤ)} :=
      { toFun := fun ⟨f, hf⟩ =>
          if h : ∀ t ≤ m, 0 ≤ pathHeight f t then Sum.inl ⟨⟨f, h⟩, hf⟩
          else Sum.inr ⟨f, ⟨by push Not at h; exact h, hf⟩⟩
        invFun := fun
          | Sum.inl ⟨p, hp⟩ => ⟨p.1, hp⟩
          | Sum.inr ⟨f, _, hf⟩ => ⟨f, hf⟩
        left_inv := fun ⟨f, hf⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun
          | Sum.inl ⟨p, hp⟩ => by
            dsimp only
            rw [my_dite_pos p.2]
          | Sum.inr ⟨f, hbad, hf⟩ => by
            dsimp only
            have hnot : ¬ ∀ t ≤ m, 0 ≤ pathHeight f t := fun h => by
              obtain ⟨t, ht, hlt⟩ := hbad; have := h t ht; omega
            rw [my_dite_neg hnot] }
    have hcard := Fintype.card_congr he
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype] at hcard
    exact hcard
  have hc2 := (Fintype.card_congr (badReflectEquiv m k)).trans (Fintype.card_subtype _)
  rw [hc1, hc2, heq]
  exact congrArg (goodCount m k + ·) (cInt_neg m (k + 2 : ℕ))

private lemma card_nonnegPref_eq_sum_good (m : ℕ) [Fintype (NonnegPref m)] :
    Fintype.card (NonnegPref m) = ∑ k ∈ Finset.range (m + 1), goodCount m (k : ℤ) := by
  classical
  have h1 :
      NonnegPref m ≃
        Σ k : Fin (m + 1), {p : NonnegPref m // pathHeight p.1 m = (k.val : ℤ)} :=
    { toFun := fun p =>
        have h0 := p.2 m le_rfl
        have hle := pathHeight_le_self p.1 m le_rfl
        ⟨⟨(pathHeight p.1 m).toNat, by omega⟩, p, by dsimp; omega⟩
      invFun := fun ⟨_, p, _⟩ => p
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, p, hk⟩ => by
        have hk' : (⟨(pathHeight p.1 m).toNat, by
            have := p.2 m le_rfl; have := pathHeight_le_self p.1 m le_rfl; omega⟩ :
            Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
        refine Sigma.ext hk' ?_
        have hfn : ∀ {k₁ k₂ : Fin (m + 1)} (h : k₁ = k₂)
            (p₁ : {p : NonnegPref m // pathHeight p.1 m = k₁.val})
            (p₂ : {p : NonnegPref m // pathHeight p.1 m = k₂.val}),
            p₁.1 = p₂.1 → HEq p₁ p₂ := by
          intro k₁ k₂ h p₁ p₂ hp
          subst h; rw [heq_iff_eq]; exact Subtype.ext hp
        exact hfn hk' _ ⟨p, hk⟩ rfl }
  have hc := Fintype.card_congr h1
  rw [Fintype.card_sigma] at hc
  have hsum :
      (∑ k : Fin (m + 1), Fintype.card {p : NonnegPref m // pathHeight p.1 m = (k.val : ℤ)}) =
        ∑ k ∈ Finset.range (m + 1), goodCount m (k : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      Fintype.card {p : NonnegPref m // pathHeight p.1 m = (k : ℤ)})]
    refine Finset.sum_congr rfl fun k _ => by convert Fintype.card_subtype _
  rw [← hsum]
  convert hc

private lemma cInt_eq_zero_of_gt (m k : ℕ) (hk : m < k) : cInt m (k : ℤ) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _
  have hle := pathHeight_le_self f m le_rfl
  omega

private lemma clause9_base3 :
    ∀ n, 1 ≤ n → symmetricMotzkinDiagramCount (2 * n - 1) =
      ((Finset.Ico (3 ^ (n - 1)) (3 ^ n)).filter fun k => (Nat.digits 3 k).sum = n).card := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega,
    ← card_nonnegPref_eq m, card_nonnegPref_eq_sum_good m, base3SumCount m]
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((cInt m (k : ℤ) : ℤ) - cInt m ((k + 2 : ℕ) : ℤ))) =
        (cInt m 0 : ℤ) + cInt m 1 - cInt m (N : ℤ) - cInt m ((N + 1 : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show N + 1 + 1 = N + 2 from rfl]
      ring
  have hgood : ∀ k : ℕ,
      (goodCount m (k : ℤ) : ℤ) = (cInt m (k : ℤ) : ℤ) - cInt m ((k + 2 : ℕ) : ℤ) := by
    intro k
    have hc := cInt_eq_good_add m k
    omega
  have hsum_int :
      ((∑ k ∈ Finset.range (m + 1), goodCount m (k : ℤ) : ℕ) : ℤ) =
        (cInt m 0 : ℤ) + cInt m (-1) := by
    rw [Nat.cast_sum]
    calc
      (∑ k ∈ Finset.range (m + 1), (goodCount m (k : ℤ) : ℤ))
        = ∑ k ∈ Finset.range (m + 1),
            ((cInt m (k : ℤ) : ℤ) - cInt m ((k + 2 : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun k _ => hgood k
      _ = (cInt m 0 : ℤ) + cInt m 1 - cInt m ((m + 1 : ℕ) : ℤ) -
            cInt m ((m + 2 : ℕ) : ℤ) := htele (m + 1)
      _ = (cInt m 0 : ℤ) + cInt m (-1) := by
        rw [cInt_eq_zero_of_gt m (m + 1) (by omega), cInt_eq_zero_of_gt m (m + 2) (by omega),
          ← cInt_neg m 1]
        ring
  exact_mod_cast hsum_int

end Clause9

private lemma ss_mul_val {a b c d va vb : ℕ} (ha : a = c) (hb : b = d)
    (hc : secondaryStructureCount c = va) (hd : secondaryStructureCount d = vb) :
    secondaryStructureCount a * secondaryStructureCount b = va * vb := by
  subst ha hb; rw [hc, hd]

private lemma ss_five : secondaryStructureCount 5 = 8 := by
  have h := secondaryStructureCount_rec_icc (n := 5) (by omega)
  have hIcc : (Finset.Icc 3 5 : Finset ℕ) = {3, 4, 5} := by ext x; simp; omega
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  have t0 : secondaryStructureCount (5 - 1) = 4 := by
    rw [show 5 - 1 = 4 from rfl]; exact ss_four
  have t1 : secondaryStructureCount (3 - 2) * secondaryStructureCount (5 - 3) = 1 * 1 :=
    ss_mul_val rfl rfl ss_one ss_two
  have t2 : secondaryStructureCount (4 - 2) * secondaryStructureCount (5 - 4) = 1 * 1 :=
    ss_mul_val rfl rfl ss_two ss_one
  have t3 : secondaryStructureCount (5 - 2) * secondaryStructureCount (5 - 5) = 2 * 1 :=
    ss_mul_val rfl rfl ss_three ss_zero
  rw [h, t0, t1, t2, t3]
  rfl

private lemma eval_ss6 (f : ℕ → ℕ)
    (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 1) (h3 : f 3 = 2) (h4 : f 4 = 4) (h5 : f 5 = 8)
    (hrec : ∀ n, 3 ≤ n →
      f n = f (n - 1) + ∑ j ∈ Finset.Icc 3 n, f (j - 2) * f (n - j)) :
    f 6 = 17 := by
  have h := hrec 6 (by omega)
  have hIcc : (Finset.Icc 3 6 : Finset ℕ) = {3, 4, 5, 6} := by ext x; simp; omega
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [h, show 6 - 1 = 5 from rfl, show 3 - 2 = 1 from rfl, show 6 - 3 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show 6 - 2 = 4 from rfl, show 6 - 6 = 0 from rfl,
    h5, h1, h3, h2, h4, h0]
  rfl

private lemma ss_six : secondaryStructureCount 6 = 17 :=
  eval_ss6 secondaryStructureCount ss_zero ss_one ss_two ss_three ss_four ss_five
    (fun _ hn => secondaryStructureCount_rec_icc hn)

private lemma eval_ss7 (f : ℕ → ℕ)
    (h0 : f 0 = 1) (h1 : f 1 = 1) (h2 : f 2 = 1) (h3 : f 3 = 2) (h4 : f 4 = 4) (h5 : f 5 = 8)
    (h6 : f 6 = 17)
    (hrec : ∀ n, 3 ≤ n →
      f n = f (n - 1) + ∑ j ∈ Finset.Icc 3 n, f (j - 2) * f (n - j)) :
    f 7 = 37 := by
  have h := hrec 7 (by omega)
  have hIcc : (Finset.Icc 3 7 : Finset ℕ) = {3, 4, 5, 6, 7} := by ext x; simp; omega
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  rw [h, show 7 - 1 = 6 from rfl, show 3 - 2 = 1 from rfl, show 7 - 3 = 4 from rfl,
    show 4 - 2 = 2 from rfl, show 7 - 4 = 3 from rfl, show 7 - 2 = 5 from rfl,
    show 7 - 7 = 0 from rfl, h6, h1, h4, h2, h3, h5, h0]
  rfl

private lemma ss_seven : secondaryStructureCount 7 = 37 :=
  eval_ss7 secondaryStructureCount ss_zero ss_one ss_two ss_three ss_four ss_five ss_six
    (fun _ hn => secondaryStructureCount_rec_icc hn)

private lemma ss_list_7 :
    (List.range 7).map (fun n => secondaryStructureCount (n + 1)) = [1, 1, 2, 4, 8, 17, 37] := by
  rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide]
  simp only [List.map_cons, List.map_nil]
  rw [show secondaryStructureCount (0 + 1) = 1 from ss_one,
    show secondaryStructureCount (1 + 1) = 1 from ss_two,
    show secondaryStructureCount (2 + 1) = 2 from ss_three,
    show secondaryStructureCount (3 + 1) = 4 from ss_four,
    show secondaryStructureCount (4 + 1) = 8 from ss_five,
    show secondaryStructureCount (5 + 1) = 17 from ss_six,
    show secondaryStructureCount (6 + 1) = 37 from ss_seven]

end Domains.Biology.Bioinformatics.SymmetricNoncrossingArcDiagrams

namespace WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted

open NoncrossingPartition MetaMathlibExt Cslib.Bioinformatics.RNA.PartitionFunction
open Domains.Biology.Bioinformatics.SymmetricNoncrossingArcDiagrams

/-- **Enumeration of symmetric noncrossing arc diagrams** (Gil and Lopez, *Involve* 16(1) (2023)
107–126, Section 2: the remark after Figure 6, Theorem 2.1 quoted from Waterman (1978),
Theorem 2.2 and Proposition 2.4; Section 4: the Motzkin arc diagrams, the bijection `(4.1)` with
Motzkin paths, Theorems 4.2, 4.4 and 4.6). Write `S_n`, `R_n`, `M_n` and `L_n` for
`secondaryStructureCount n`, `symmetricSecondaryStructureCount n`, `motzkinDiagramCount n` and
`symmetricMotzkinDiagramCount n`.

1. For every `n`, the simple RNA secondary structures on `n` nodes correspond bijectively to the
involutions `σ` of `{0, …, n - 1}` with no transposition `(i, i + 1)`
(`ArcDiagram.crossingDiagrams n`) that avoid the pattern `3412` (there are no positions
`a < b < c < d` with `σ c < σ d < σ a < σ b`), the block of each node `i` being `{i, σ i}`; such
a structure is symmetric if and only if `σ` equals its reverse complement
`i ↦ n - 1 - σ (n - 1 - i)` (`ArcDiagram.symmetricCrossingDiagrams n`).
2. `S_1, …, S_7` are `1, 1, 2, 4, 8, 17, 37`; `S_0 = S_1 = S_2 = 1` and
`S_n = S_{n-1} + ∑_{j=3}^{n} S_{j-2} S_{n-j}` for every `n ≥ 3` (Waterman's recursion), so
`S_n = watermanNumber 1 n` for every `n`.
3. `R_1, …, R_10` are `1, 1, 2, 2, 4, 5, 9, 12, 21, 29`.
4. (Theorem 2.2.) `R_0 = R_1 = R_2 = 1`, `R_3 = R_4 = 2`, `R_5 = 4` and
`R_n = 2 R_{n-2} + ∑_{j=3}^{⌊n/2⌋} S_{j-2} R_{n-2j}` for every `n ≥ 6`.
5. (Proposition 2.4.) For every `n ≥ 1`, `R_{2n+1} = R_{2n} + R_{2n-1}` and
`R_{2n} = R_{2n-1} + R_{2n-2} - S_{n-1}` (in `ℤ`).
6. `M_1, …, M_6` are `1, 1, 2, 4, 9, 21`, and `M_{n+1}` is the Motzkin number `M(n)` for every
`n`; for every `n`, the arc diagrams of Motzkin type on `n + 1` nodes correspond bijectively to
the Motzkin paths with `n` steps, a diagram being symmetric if and only if its path equals its
mirror image (`p (n - 1 - i)` is the reverse of the step `p i` for every `i`).
7. (Theorem 4.2.) `L_0 = L_1 = L_2 = 1`, `L_3 = L_4 = 2` and
`L_n = 2 L_{n-2} + ∑_{j=3}^{⌊(n+1)/2⌋} M_{j-2} L_{n+2-2j}` for every `n > 4`.
8. (Theorem 4.4.) With `a_0 = 1` and `a_k = L_{2k-1}` for `k ≥ 1`, for every `n ≥ 1`,
`a_n = ∑_{j=0}^{n-1} M_{j+1} a_{n-1-j}` and `a_{n+1} = 3 a_n - M_n` (in `ℤ`).
9. (Theorem 4.6.) For every `n ≥ 1`, `L_{2n-1}` is the number of base-`3` numbers with `n`
digits whose digits sum to `n`: the numbers `k` with `3^{n-1} ≤ k < 3^n` whose base-`3`
digits sum to `n`. -/
public theorem symmetricArcDiagram_enumeration :
    (∀ n, ∃ e : {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent} ≃
        {σ : Fin n → Fin n // σ ∈ ArcDiagram.crossingDiagrams n ∧
          ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ a ∧ σ a < σ b},
        ∀ P, (∀ i, P.1.block i = {i, (e P).1 i}) ∧
          (P.1.IsSymmetric ↔ (e P).1 ∈ ArcDiagram.symmetricCrossingDiagrams n)) ∧
    (List.range 7).map (fun n => secondaryStructureCount (n + 1)) = [1, 1, 2, 4, 8, 17, 37] ∧
    secondaryStructureCount 0 = 1 ∧ secondaryStructureCount 1 = 1 ∧
    secondaryStructureCount 2 = 1 ∧
    (∀ n, 3 ≤ n → secondaryStructureCount n = secondaryStructureCount (n - 1) +
      ∑ j ∈ Finset.Icc 3 n, secondaryStructureCount (j - 2) * secondaryStructureCount (n - j)) ∧
    (∀ n, secondaryStructureCount n = watermanNumber 1 n) ∧
    (List.range 10).map (fun n => symmetricSecondaryStructureCount (n + 1)) =
      [1, 1, 2, 2, 4, 5, 9, 12, 21, 29] ∧
    symmetricSecondaryStructureCount 0 = 1 ∧ symmetricSecondaryStructureCount 1 = 1 ∧
    symmetricSecondaryStructureCount 2 = 1 ∧ symmetricSecondaryStructureCount 3 = 2 ∧
    symmetricSecondaryStructureCount 4 = 2 ∧ symmetricSecondaryStructureCount 5 = 4 ∧
    (∀ n, 6 ≤ n → symmetricSecondaryStructureCount n =
      2 * symmetricSecondaryStructureCount (n - 2) + ∑ j ∈ Finset.Icc 3 (n / 2),
        secondaryStructureCount (j - 2) * symmetricSecondaryStructureCount (n - 2 * j)) ∧
    (∀ n, 1 ≤ n →
      symmetricSecondaryStructureCount (2 * n + 1) =
          symmetricSecondaryStructureCount (2 * n) +
            symmetricSecondaryStructureCount (2 * n - 1) ∧
        (symmetricSecondaryStructureCount (2 * n) : ℤ) =
          symmetricSecondaryStructureCount (2 * n - 1) +
            symmetricSecondaryStructureCount (2 * n - 2) - secondaryStructureCount (n - 1)) ∧
    motzkinDiagramCount 1 = 1 ∧ motzkinDiagramCount 2 = 1 ∧ motzkinDiagramCount 3 = 2 ∧
    motzkinDiagramCount 4 = 4 ∧ motzkinDiagramCount 5 = 9 ∧ motzkinDiagramCount 6 = 21 ∧
    (∀ n, motzkinDiagramCount (n + 1) = motzkinNumber n) ∧
    (∀ n, ∃ e : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent} ≃
        {p : Fin n → Fin 3 // IsMotzkinPrefix n 0 p},
        ∀ P, P.1.IsSymmetric ↔ ∀ i, (e P).1 i.rev = ((e P).1 i).rev) ∧
    symmetricMotzkinDiagramCount 0 = 1 ∧ symmetricMotzkinDiagramCount 1 = 1 ∧
    symmetricMotzkinDiagramCount 2 = 1 ∧ symmetricMotzkinDiagramCount 3 = 2 ∧
    symmetricMotzkinDiagramCount 4 = 2 ∧
    (∀ n, 4 < n → symmetricMotzkinDiagramCount n =
      2 * symmetricMotzkinDiagramCount (n - 2) + ∑ j ∈ Finset.Icc 3 ((n + 1) / 2),
        motzkinDiagramCount (j - 2) * symmetricMotzkinDiagramCount (n + 2 - 2 * j)) ∧
    (let a : ℕ → ℕ := fun k => if k = 0 then 1 else symmetricMotzkinDiagramCount (2 * k - 1)
      ∀ n, 1 ≤ n → a n = ∑ j ∈ Finset.range n, motzkinDiagramCount (j + 1) * a (n - 1 - j) ∧
        (a (n + 1) : ℤ) = 3 * a n - motzkinDiagramCount n) ∧
    (∀ n, 1 ≤ n → symmetricMotzkinDiagramCount (2 * n - 1) =
      ((Finset.Ico (3 ^ (n - 1)) (3 ^ n)).filter fun k => (Nat.digits 3 k).sum = n).card) := by
  refine ⟨fun n => ⟨clause1Equiv n, fun P => ?_⟩, ss_list_7, ss_zero, ss_one, ss_two,
    fun n hn => secondaryStructureCount_rec_icc hn,
    secondaryStructureCount_eq_watermanNumber, r_list_10, r_zero, r_one, r_two, r_three,
    r_four, r_five, fun n hn => symmetricSecondaryStructureCount_rec_icc (by omega),
    r_prop_2_4, ?_, ?_, ?_, ?_, ?_, ?_, motzkinDiagramCount_succ_eq_motzkinNumber,
    fun n => ⟨motzkinPathEquiv n, fun P => motzkinPathEquiv_symm n P⟩,
    symmetricMotzkinDiagramCount_base.1,
    symmetricMotzkinDiagramCount_base.2.1,
    symmetricMotzkinDiagramCount_base.2.2.1,
    symmetricMotzkinDiagramCount_base.2.2.2.1,
    symmetricMotzkinDiagramCount_base.2.2.2.2,
    symmetricMotzkinDiagramCount_rec, clause8_recurrence, clause9_base3⟩
  · exact ⟨fun i => involutionOf_spec P.2.1 i, involutionOf_isSymmetric P.2.1 P.2.2⟩
  · exact motzkinDiagramCount_list_6.1
  · exact motzkinDiagramCount_list_6.2.1
  · exact motzkinDiagramCount_list_6.2.2.1
  · exact motzkinDiagramCount_list_6.2.2.2.1
  · exact motzkinDiagramCount_list_6.2.2.2.2.1
  · exact motzkinDiagramCount_list_6.2.2.2.2.2

end WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted
