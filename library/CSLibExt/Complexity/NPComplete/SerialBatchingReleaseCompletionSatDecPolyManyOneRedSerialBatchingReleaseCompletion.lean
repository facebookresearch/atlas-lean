/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SerialBatchingReleaseCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to serial batching with release dates

This module proves `satDec_polyManyOneRed_serialBatchingReleaseCompletion`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion

open Finset

section Helpers

variable {J : Type} [Fintype J]

/-- Batch completion for a finite set of jobs indexed by an arbitrary finite type. -/
private def finish (p : J → ℕ) (H : ℕ) (b : J → ℕ) (S : ℕ → ℕ) (j : J) : ℕ :=
  S (b j) + H + ∑ a ∈ univ.filter (fun a => b a = b j), p a

/-- Feasibility written in terms of the processing and release functions. -/
private def Fits (p r : J → ℕ) (H K : ℕ) : Prop :=
  ∃ (b : J → ℕ) (S : ℕ → ℕ), (∀ j l, b j < b l → finish p H b S j ≤ S (b l)) ∧
    (∀ j, r j ≤ S (b j) + H) ∧ ∑ j, finish p H b S j ≤ K

omit [Fintype J] in
private theorem lowerSum (A : Finset J) (f : J → ℕ) (c : ℕ)
    (hc : ∀ j ∈ A, c ≤ f j) : A.card * c ≤ ∑ j ∈ A, f j := by
  simpa [Nat.mul_comm] using (sum_le_sum hc : (∑ _ ∈ A, c) ≤ ∑ j ∈ A, f j)

private theorem finish_ge {p : J → ℕ} {H : ℕ} {b : J → ℕ} {S : ℕ → ℕ}
    (j : J) (A : Finset J) (h : ∀ a ∈ A, b a = b j) :
    S (b j) + H + (∑ a ∈ A, p a) ≤ finish p H b S j := by
  classical
  apply Nat.add_le_add_left
  apply sum_le_sum_of_subset
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, h a ha⟩

-- With enough setup time, one additional setup outweighs all the processing that
-- could be saved by splitting these jobs.
private theorem tailLower {p : J → ℕ} {H : ℕ} {b : J → ℕ} {S : ℕ → ℕ}
    (ord : ∀ j l, b j < b l → finish p H b S j ≤ S (b l))
    (A : Finset J) (t : ℕ) (ht : ∀ j ∈ A, t ≤ S (b j))
    (hH : A.card * (∑ j ∈ A, p j) ≤ H) :
    A.card * (t + H + ∑ j ∈ A, p j) ≤ ∑ j ∈ A, finish p H b S j := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image b hA
  by_cases he : ∀ j ∈ A, b j = b a
  · apply lowerSum
    intro j hj
    exact (Nat.add_le_add_right (Nat.add_le_add_right (ht j hj) H) _).trans
      (finish_ge j A fun l hl => (he l hl).trans (he j hj).symm)
  · push Not at he
    obtain ⟨j, hj, hne⟩ := he
    have hbase (l) (hl : l ∈ A) : t + H ≤ finish p H b S l := by
      unfold finish
      have := ht l hl
      omega
    have hj' := (hbase a ha).trans (ord a j (lt_of_le_of_ne (hmin j hj) hne.symm))
    have hj'' : t + H + H ≤ finish p H b S j := by
      unfold finish
      omega
    have hall := lowerSum (A.erase j) (finish p H b S) (t + H)
      fun l hl => hbase l (mem_of_mem_erase hl)
    have hcard := card_erase_add_one hj
    rw [Nat.mul_add]
    calc
      A.card * (t + H) + A.card * (∑ l ∈ A, p l) ≤ A.card * (t + H) + H :=
        Nat.add_le_add_left hH _
      _ = (A.erase j).card * (t + H) + (t + H + H) := by
        nth_rw 1 [← hcard]
        ring
      _ ≤ ∑ l ∈ A, finish p H b S l := by
        rw [← sum_erase_add _ _ hj]
        exact Nat.add_le_add hall hj''

/-- The cost with a prefix of exactly `k` jobs and processing load `T`. -/
private def idealCost (k m H T U : ℕ) : ℕ :=
  k * (H + T) + m * (2 * H + T) + (k + 1) * (3 * H + T + U)

-- The first batch of released jobs determines the prefix. Even one additional setup
-- before it, or a single prefix item in that batch, delays all released jobs too much.
private theorem extractPrefix [DecidableEq J] {p : J → ℕ} (I : Finset J) {k m H T U G : ℕ}
    (hn : I.card = 2 * k + 1) (hm : Iᶜ.card = m) (hmpos : 0 < m)
    (hW : ∑ j ∈ I, p j = T + U) (hH : I.card * (T + U) + G ≤ H)
    (hgap : ∀ j ∈ I, G ≤ p j)
    (hover : ∀ A ⊆ I, k < A.card → T + G ≤ ∑ j ∈ A, p j)
    (hpenalty : I.card * (3 * H + T + U) < m * G)
    (hf : Fits p (fun j => if j ∈ I then 0 else 2 * H + T) H (idealCost k m H T U)) :
    ∃ A ⊆ I, A.card = k ∧ ∑ j ∈ A, p j = T := by
  classical
  obtain ⟨b, S, ord, rel, cost⟩ := hf
  let C := finish p H b S
  let R := 2 * H + T
  let V := 3 * H + T + U
  have hr j (hj : j ∈ Iᶜ) : R ≤ S (b j) + H := by
    simpa [R, mem_compl.mp hj] using rel j
  obtain ⟨a, ha, hmin⟩ := Iᶜ.exists_min_image b (card_pos.mp (hm ▸ hmpos))
  have hanchor j (hj : j ∈ Iᶜ) : C a ≤ C j := by
    rcases (hmin j hj).eq_or_lt with he | hl
    · simp [C, finish, he]
    · exact (ord a j hl).trans (by unfold C finish; omega)
  have hmon : k * (H + T) + (k + 1) * V ≤ I.card * V := by
    have h := Nat.mul_le_mul_left k (show H + T ≤ V by dsimp [V]; omega)
    rw [hn]
    nlinarith only [h]
  have hsmall : ¬ R + G ≤ C a := by
    intro h
    have hb := lowerSum Iᶜ C (R + G) fun j hj => h.trans (hanchor j hj)
    rw [hm] at hb
    have he := (sum_le_sum_of_subset (subset_univ Iᶜ) :
      (∑ j ∈ Iᶜ, C j) ≤ ∑ j, C j)
    change ∑ j, C j ≤ idealCost k m H T U at cost
    unfold idealCost at cost
    change I.card * V < m * G at hpenalty
    change k * (H + T) + m * R + (k + 1) * V ≥ ∑ j, C j at cost
    nlinarith only [hmon, hpenalty, hb, he, cost]
  have hnomix j (hj : j ∈ I) : b j ≠ b a := by
    intro he
    have hb := finish_ge (p := p) (H := H) (S := S) a {j} (by simpa)
    rw [sum_singleton] at hb
    change _ ≤ C a at hb
    exact hsmall (by have := hr a ha; have := hgap j hj; omega)
  let A := I.filter fun j => b j < b a
  let L := I.filter fun j => ¬ b j < b a
  let X := ∑ j ∈ A, p j
  let Y := ∑ j ∈ L, p j
  have hsplit : X + Y = T + U := (sum_filter_add_sum_filter_not I _ p).trans hW
  have hcards : A.card + L.card = I.card := by
    exact card_filter_add_card_filter_not (s := I) (fun j => b j < b a)
  have hTG : T + G ≤ H := by
    have hh := Nat.mul_le_mul_right (T + U) (show 1 ≤ I.card by omega)
    rw [one_mul] at hh
    omega
  have hsame j (hj : j ∈ A) l (hl : l ∈ A) : b j = b l := by
    have hj' : b j < b a := (mem_filter.mp (show j ∈ A from hj)).2
    have hl' : b l < b a := (mem_filter.mp (show l ∈ A from hl)).2
    rcases lt_trichotomy (b j) (b l) with hd | he | hd
    · have h1 := ord j l hd
      have h2 := ord l a hl'
      unfold finish at h1 h2
      have h3 : S (b a) + H ≤ C a := by unfold C finish; omega
      exact (hsmall (by dsimp [R]; omega)).elim
    · exact he
    · have h1 := ord l j hd
      have h2 := ord j a hj'
      unfold finish at h1 h2
      have h3 : S (b a) + H ≤ C a := by unfold C finish; omega
      exact (hsmall (by dsimp [R]; omega)).elim
  have hfirst j (hj : j ∈ A) : H + X ≤ C j := by
    have h := finish_ge (p := p) (H := H) (S := S) j A fun l hl => hsame l hl j hj
    change S (b j) + H + X ≤ C j at h
    omega
  have hR : R ≤ C a := by
    have := hr a ha
    unfold C finish
    omega
  have hX : 2 * H + X ≤ C a := by
    rcases A.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · have hx : X = 0 := by simp [X, he]
      dsimp [R] at hR
      omega
    · have := (hfirst j hj).trans (ord j a (mem_filter.mp hj).2)
      unfold C finish
      omega
  have hlate j (hj : j ∈ L) : C a ≤ S (b j) := by
    obtain ⟨hi, hnlt⟩ := mem_filter.mp hj
    exact ord a j (lt_of_le_of_ne (Nat.le_of_not_gt hnlt) (hnomix j hi).symm)
  have hW' : L.card * Y ≤ H :=
    (Nat.mul_le_mul (by omega : L.card ≤ I.card) (by omega : Y ≤ T + U)).trans (by omega)
  have hbL : L.card * (C a + H + Y) ≤ ∑ j ∈ L, C j :=
    tailLower ord L (C a) hlate hW'
  have hbA := lowerSum A C (H + X) hfirst
  have hbM := lowerSum Iᶜ C (C a) hanchor
  have hbound : A.card * (H + X) + m * C a + L.card * (C a + H + Y) ≤
      idealCost k m H T U := by
    change (∑ j, C j) ≤ _ at cost
    rw [← sum_add_sum_compl I, ← sum_filter_add_sum_filter_not I (fun j => b j < b a)] at cost
    change (∑ j ∈ A, C j) + (∑ j ∈ L, C j) + (∑ j ∈ Iᶜ, C j) ≤ _ at cost
    rw [hm] at hbM
    omega
  have hv : V ≤ C a + H + Y := by dsimp [V]; omega
  have heq : A.card = k := by
    rcases lt_trichotomy A.card k with h | h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      have hc : L.card = k + 1 + (d + 1) := by omega
      have hb := Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left A.card (show H ≤ H + X by omega))
          (Nat.mul_le_mul_left m hR)) (Nat.mul_le_mul_left L.card hv)
      have hh : k * T < 2 * H + T + U := by
        have hmul := Nat.mul_le_mul (show k ≤ I.card by omega) (show T ≤ T + U by omega)
        have hpos : 0 < H := by
          by_contra! hh
          have : G = 0 := by omega
          simp [this] at hpenalty
        omega
      have hprod := Nat.mul_le_mul_left d (show H ≤ V by dsimp [V]; omega)
      have hbad := hb.trans hbound
      change _ ≤ k * (H + T) + m * R + (k + 1) * V at hbad
      rw [hc] at hbad
      dsimp [V] at hprod hbad
      nlinarith only [hbad, congrArg (· * H) hd, hh, hprod]
    · exact h
    · have hx := hover A (filter_subset _ _) h
      exact (hsmall (by dsimp [R]; omega)).elim
  refine ⟨A, filter_subset _ _, heq, ?_⟩
  have hl : L.card = k + 1 := by omega
  rw [heq, hl, idealCost] at hbound
  change k * (H + X) + m * C a + (k + 1) * (C a + H + Y) ≤
    k * (H + T) + m * R + (k + 1) * V at hbound
  rcases lt_trichotomy X T with h | h | h
  · have hb := Nat.add_le_add (Nat.mul_le_mul_left m hR)
      (Nat.mul_le_mul_left (k + 1) (show R + H + Y ≤ C a + H + Y by omega))
    have hs := congrArg (k * ·) hsplit
    dsimp [R, V] at hb hbound
    nlinarith only [hb, hbound, hs, hsplit, h]
  · exact h
  · have hm' := Nat.mul_le_mul_right m (show R + 1 ≤ C a by dsimp [R]; omega)
    have hn' := Nat.mul_le_mul_left k (show H + T ≤ H + X by omega)
    have hl' := Nat.mul_le_mul_left (k + 1) hv
    nlinarith only [hm', hn', hl', hbound, hmpos]

-- Divide each batch start by the common scale. The scaled load of a batch is
-- a multiple of the scale, so rounding preserves the order and the release constraints.
private theorem roundFits {p q r : J → ℕ} {D H K : ℕ} (hD : 0 < D)
    (hp : ∀ j, D * p j ≤ q j)
    (hf : Fits q (fun j => D * r j) (D * H) (D * K + (D - 1))) :
    Fits p r H K := by
  classical
  obtain ⟨b, S, ord, rel, cost⟩ := hf
  let S' := fun i => S i / D
  have hs i : D * S' i ≤ S i := by
    simpa [S', Nat.mul_comm] using Nat.div_mul_le_self (S i) D
  have hc j : D * finish p H b S' j ≤ finish q (D * H) b S j := by
    simp only [finish, Nat.mul_add, mul_sum]
    gcongr
    · exact hs _
    · exact hp _
  refine ⟨b, S', ?_, ?_, ?_⟩
  · intro j l hj
    apply (Nat.le_div_iff_mul_le hD).2
    rw [Nat.mul_comm]
    exact (hc j).trans (ord j l hj)
  · intro j
    have hh := (Nat.le_div_iff_mul_le hD).2 (by simpa [Nat.mul_comm] using rel j)
    have he : (S (b j) + D * H) / D = S' (b j) + H := by
      exact Nat.add_mul_div_left _ _ hD
    rwa [he] at hh
  · have h := (sum_le_sum (fun j _ => hc j)).trans cost
    rw [← mul_sum] at h
    by_contra! hn
    have := Nat.mul_le_mul_left D hn
    rw [Nat.mul_succ] at this
    omega

private theorem buildSchedule [DecidableEq J] (I : Finset J) (p : J → ℕ) {k m H T U D : ℕ}
    (hn : I.card = 2 * k + 1) (hm : Iᶜ.card = m) (hW : ∑ j ∈ I, p j = T + U)
    (A : Finset J) (hAI : A ⊆ I) (hA : A.card = k) (hT : ∑ j ∈ A, p j = T) :
    Fits (fun j => if j ∈ I then D * p j else 1)
      (fun j => D * (if j ∈ I then 0 else 2 * H + T)) (D * H)
      (D * idealCost k m H T U + m * (m + k + 1)) := by
  classical
  let L := I \ A
  let b := fun j => if j ∈ A then 0 else if j ∈ I then 2 else 1
  let S := fun i : ℕ => if i = 0 then 0
    else if i = 1 then D * (H + T) else D * (2 * H + T) + m
  let q := fun j => if j ∈ I then D * p j else 1
  let C := finish q (D * H) b S
  have hL : L.card = k + 1 := by
    have h : L.card + A.card = I.card := card_sdiff_add_card_eq_card hAI
    omega
  have hU : ∑ j ∈ L, p j = U := by
    have h : (∑ j ∈ L, p j) + (∑ j ∈ A, p j) = ∑ j ∈ I, p j := sum_sdiff hAI
    omega
  have f₀ : univ.filter (fun j => b j = 0) = A := by
    ext j; by_cases h : j ∈ I <;> simp [b, h]
  have f₁ : univ.filter (fun j => b j = 1) = Iᶜ := by
    ext j
    by_cases h : j ∈ A
    · simp [b, h, hAI h]
    · simp [b, h]
  have f₂ : univ.filter (fun j => b j = 2) = L := by
    ext j; by_cases h : j ∈ A <;> simp [b, h, L]
  have e₀ j (hj : j ∈ A) : C j = S 1 := by
    have h : b j = 0 := by simp [b, hj]
    have he : ∑ l ∈ A, q l = D * T := by
      rw [← hT, mul_sum]
      exact sum_congr rfl fun l hl => ite_eq_left (hAI hl)
    simp only [C, finish, h, f₀, he]
    simp [S, Nat.mul_add]
  have e₁ j (hj : j ∈ Iᶜ) : C j = S 2 := by
    have hi := mem_compl.mp hj
    have h : b j = 1 := by simp [b, hi, show j ∉ A from fun h => hi (hAI h)]
    have he : ∑ l ∈ Iᶜ, q l = m := by
      calc
        ∑ l ∈ Iᶜ, q l = ∑ _ ∈ Iᶜ, (1 : ℕ) :=
          sum_congr rfl fun l hl => ite_eq_right (mem_compl.mp hl)
        _ = m := by simp [hm]
    simp only [C, finish, h, f₁, he]
    simp only [S, Nat.reduceEqDiff, ite_false, ite_true]
    ring
  have e₂ j (hj : j ∈ L) : C j = D * (3 * H + T + U) + m := by
    obtain ⟨hi, ha⟩ := mem_sdiff.mp hj
    have h : b j = 2 := by simp [b, hi, ha]
    have he : ∑ l ∈ L, q l = D * U := by
      rw [← hU, mul_sum]
      exact sum_congr rfl fun l hl => ite_eq_left (mem_sdiff.mp hl).1
    simp only [C, finish, h, f₂, he]
    simp only [S, Nat.reduceEqDiff, ite_false]
    ring
  refine ⟨b, S, ?_, ?_, ?_⟩
  · intro j l hl
    change C j ≤ S (b l)
    by_cases hj : j ∈ A
    · rw [e₀ j hj]
      by_cases hlA : l ∈ A
      · simp [b, hj, hlA] at hl
      · by_cases hlI : l ∈ I
        · have hmul := Nat.mul_le_mul_left D (show H + T ≤ 2 * H + T by omega)
          simpa [S, b, hlA, hlI] using hmul.trans (Nat.le_add_right _ _)
        · simp [b, hlA, hlI]
    · by_cases hjI : j ∈ I
      · by_cases hlA : l ∈ A <;> by_cases hlI : l ∈ I <;>
          simp [b, hj, hjI, hlA, hlI] at hl
      · rw [e₁ j (mem_compl.mpr hjI)]
        by_cases hlA : l ∈ A <;> by_cases hlI : l ∈ I <;>
          simp [b, hj, hjI, hlA, hlI] at hl ⊢
  · intro j
    by_cases hj : j ∈ I
    · simp [hj]
    · have h : j ∉ A := fun h => hj (hAI h)
      simp only [hj, ite_false, b, h, S, Nat.one_ne_zero, ite_true]
      exact le_of_eq (by ring)
  · change ∑ j, C j ≤ _
    rw [← sum_add_sum_compl I, ← sum_sdiff hAI (f := C)]
    have h₀ : ∑ j ∈ A, C j = k * S 1 := by
      rw [← hA]
      simpa [Nat.mul_comm] using (sum_congr rfl e₀)
    have h₁ : ∑ j ∈ Iᶜ, C j = m * S 2 := by
      rw [← hm]
      simpa [Nat.mul_comm] using (sum_congr rfl e₁)
    have h₂ : ∑ j ∈ L, C j = (k + 1) * (D * (3 * H + T + U) + m) := by
      rw [← hL]
      simpa [Nat.mul_comm] using (sum_congr rfl e₂)
    change (∑ j ∈ L, C j) + (∑ j ∈ A, C j) + (∑ j ∈ Iᶜ, C j) ≤ _
    rw [h₀, h₁, h₂]
    change (k + 1) * (D * (3 * H + T + U) + m) + k * (D * (H + T)) +
      m * (D * (2 * H + T) + m) ≤ _
    exact le_of_eq (by unfold idealCost; ring)

/-- A translation of the instance's job indices along an equivalence. -/
private theorem fits_iff_instance (i : SerialBatchingReleaseCompletionInstance)
    (e : J ≃ Fin (numJobs i)) :
    Fits (proc i ∘ e) (release i ∘ e) i.1 i.2.2 ↔
      SerialBatchingReleaseCompletionFeasible i := by
  classical
  have hc (b : Fin (numJobs i) → ℕ) (S : ℕ → ℕ) (j : J) :
      finish (proc i ∘ e) i.1 (b ∘ e) S j = completion i b S (e j) := by
    unfold finish completion batchCompletion
    congr 1
    have hf : (univ.filter fun a => (b ∘ e) a = (b ∘ e) j).map e.toEmbedding =
        univ.filter fun a => b a = b (e j) := by
      ext a
      obtain ⟨a, rfl⟩ := e.surjective a
      simp
    rw [← hf, sum_map]
    rfl
  constructor
  · rintro ⟨b, S, ho, hr, hk⟩
    let b' := b ∘ e.symm
    have hb : b' ∘ e = b := by ext; simp [b']
    refine ⟨b', S, ?_, ?_, ?_⟩
    · intro j l
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨l, rfl⟩ := e.surjective l
      change b' (e j) < b' (e l) → completion i b' S (e j) ≤ S (b' (e l))
      rw [← hc b' S j, hb]
      simpa only [b', Function.comp_apply, e.symm_apply_apply] using ho j l
    · intro j
      obtain ⟨j, rfl⟩ := e.surjective j
      simpa [b'] using hr j
    · calc
        ∑ j, completion i b' S j = ∑ j, completion i b' S (e j) :=
          (e.sum_comp (completion i b' S)).symm
        _ ≤ i.2.2 := by simpa only [← hc b' S, hb] using hk
  · rintro ⟨b, S, ho, hr, hk⟩
    refine ⟨b ∘ e, S, ?_, fun j => hr (e j), ?_⟩
    · intro j l hj
      rw [hc]
      exact ho (e j) (e l) hj
    · simp_rw [hc]
      exact (e.sum_comp (completion i b S)).le.trans hk

-- The weight shift makes one additional prefix item exceed the load target by
-- more than the total unshifted contribution. The released jobs amplify that excess.
private def base (t : ℕ) : ℕ := 4 * (t + 1)
private def capacity (k t : ℕ) : ℕ := k * base t + t
private def remainder (k t : ℕ) : ℕ := (2 * k + 1) * base t + t
private def setup (k t : ℕ) : ℕ := ((2 * k + 1) * (3 * k + 2) + 1) * base t
private def anchors (k : ℕ) : ℕ :=
  4 * ((2 * k + 1) * (3 * ((2 * k + 1) * (3 * k + 2) + 1) + (3 * k + 2)) + 1)
-- Unit processing times for the released jobs add at most this much cost minus one.
private def scale (k : ℕ) : ℕ := anchors k * (anchors k + k + 1) + 1

/-- Shift the original weights, pad with zero contributions, and add one item too large
for the prefix. -/
private def weights (xs : List ℕ) : List ℕ :=
  (xs.length + 1) * base xs.sum ::
    ((xs.map fun a => base xs.sum + 2 * a) ++ List.replicate xs.length (base xs.sum))

private theorem sum_shift (xs : List ℕ) (B : ℕ) :
    (xs.map (fun a => B + 2 * a)).sum = xs.length * B + 2 * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem weights_length (xs : List ℕ) : (weights xs).length = 2 * xs.length + 1 := by
  simp [weights]
  omega

private theorem sum_replicate_nat (n B : ℕ) : (List.replicate n B).sum = n * B := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem weights_sum (xs : List ℕ) :
    (weights xs).sum = capacity xs.length xs.sum + remainder xs.length xs.sum := by
  simp only [weights, List.sum_cons, List.sum_append, sum_shift, sum_replicate_nat,
    capacity, remainder]
  ring

private theorem weights_ge (xs : List ℕ) {a : ℕ} (ha : a ∈ weights xs) :
    base xs.sum ≤ a := by
  simp only [weights, List.mem_cons, List.mem_append, List.mem_map] at ha
  rcases ha with rfl | ⟨v, _, rfl⟩ | h
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · omega
  · obtain rfl := List.eq_of_mem_replicate h
    exact le_rfl

private theorem weights_partition (xs : List ℕ) :
    (∃ ys : List ℕ, ys.Sublist (weights xs) ∧ ys.length = xs.length ∧
      ys.sum = capacity xs.length xs.sum) ↔ Partition.PartitionFeasible xs := by
  constructor
  · rintro ⟨ys, hys, hn, hs⟩
    unfold weights at hys
    rcases List.sublist_cons_iff.mp hys with h | ⟨zs, rfl, _⟩
    · obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp h
      obtain ⟨s, hs', rfl⟩ := List.sublist_map_iff.mp hu
      obtain ⟨d, _, rfl⟩ := List.sublist_replicate_iff.mp hv
      simp only [List.length_append, List.length_map, List.length_replicate] at hn
      simp only [List.sum_append, sum_shift, sum_replicate_nat, capacity] at hs
      have hmul := congrArg (· * base xs.sum) hn
      rw [Nat.add_mul] at hmul
      exact ⟨s, hs', by omega⟩
    · simp only [List.sum_cons, capacity, Nat.add_mul, one_mul] at hs
      unfold base at hs
      omega
  · rintro ⟨s, hs, ht⟩
    let d := xs.length - s.length
    have hd : s.length + d = xs.length := by have := hs.length_le; omega
    refine ⟨s.map (fun a => base xs.sum + 2 * a) ++ List.replicate d (base xs.sum),
      (List.Sublist.append (hs.map _) (List.sublist_replicate_iff.mpr
        ⟨d, Nat.sub_le .., rfl⟩)).cons _, by simpa, ?_⟩
    simp only [List.sum_append, sum_shift, sum_replicate_nat, capacity]
    have hmul := congrArg (· * base xs.sum) hd
    rw [Nat.add_mul] at hmul
    omega

private theorem index_subset (ws : List ℕ) (k T : ℕ) :
    (∃ A : Finset (Fin ws.length), A.card = k ∧ ∑ j ∈ A, ws.get j = T) ↔
      ∃ ys : List ℕ, ys.Sublist ws ∧ ys.length = k ∧ ys.sum = T := by
  classical
  let F := List.finRange ws.length
  have hF : (F.map ws.get) = ws := by rw [← List.ofFn_eq_map, List.ofFn_get]
  constructor
  · rintro ⟨A, hA, hT⟩
    let L := F.filter (· ∈ A)
    have hnodup : L.Nodup := (List.nodup_finRange _).filter _
    have hset : L.toFinset = A := by ext; simp [L, F]
    refine ⟨L.map ws.get, ?_, ?_, ?_⟩
    · have h := (List.filter_sublist (p := fun j => decide (j ∈ A)) (l := F)).map ws.get
      rwa [hF] at h
    · rw [List.length_map, ← List.toFinset_card_of_nodup hnodup, hset, hA]
    · rw [← List.sum_toFinset _ hnodup, hset, hT]
  · rintro ⟨ys, hys, hlen, hsum⟩
    rw [← hF] at hys
    obtain ⟨L, hL, rfl⟩ := List.sublist_map_iff.mp hys
    have hnodup : L.Nodup := (List.nodup_finRange _).sublist hL
    exact ⟨L.toFinset, by simpa [List.toFinset_card_of_nodup hnodup] using hlen,
      (List.sum_toFinset _ hnodup).trans hsum⟩

private def gadget (xs : List ℕ) : SerialBatchingReleaseCompletionInstance :=
  let k := xs.length
  let H := setup k xs.sum
  let T := capacity k xs.sum
  let m := anchors k
  let D := scale k
  (D * H, ((weights xs).map fun a => (D * a, 0)) ++ List.replicate m (1, D * (2 * H + T)),
    D * idealCost k m H T (remainder k xs.sum) + m * (m + k + 1))

private theorem gadget_iff (xs : List ℕ) :
    SerialBatchingReleaseCompletionFeasible (gadget xs) ↔ Partition.PartitionFeasible xs := by
  classical
  let ws := weights xs
  let k := xs.length
  let t := xs.sum
  let B := base t
  let n := 2 * k + 1
  let m := anchors k
  let H := setup k t
  let T := capacity k t
  let U := remainder k t
  let D := scale k
  let e₀ : Fin ws.length ↪ (Fin ws.length ⊕ Fin m) := ⟨Sum.inl, Sum.inl_injective⟩
  let e₁ : Fin m ↪ (Fin ws.length ⊕ Fin m) := ⟨Sum.inr, Sum.inr_injective⟩
  let I := univ.map e₀
  let p : Fin ws.length ⊕ Fin m → ℕ := Sum.elim ws.get (fun _ => 0)
  have hi j : Sum.inl j ∈ I := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hc j : Sum.inr j ∉ I := by simp [I, e₀]
  have hm : Iᶜ = univ.map e₁ := by
    ext j
    cases j with
    | inl j => simp [hi j, e₁]
    | inr j => simp [hc j, e₁]
  have hin : I.card = n := by simpa [I, n, ws] using weights_length xs
  have hmc : Iᶜ.card = m := by simp [hm]
  have hsum : ∑ j ∈ I, p j = T + U := by
    rw [sum_map]
    change ∑ j, ws.get j = _
    rw [← List.toFinset_finRange ws.length, List.sum_toFinset _ (List.nodup_finRange _),
      ← List.ofFn_eq_map, List.ofFn_get]
    exact weights_sum xs
  have hG j (hj : j ∈ I) : B ≤ p j := by
    obtain ⟨l, _, rfl⟩ := mem_map.mp hj
    exact weights_ge xs (List.get_mem ws l)
  have hgadget : Fits (fun j => if j ∈ I then D * p j else 1)
      (fun j => D * (if j ∈ I then 0 else 2 * H + T)) (D * H)
      (D * idealCost k m H T U + m * (m + k + 1)) ↔
        SerialBatchingReleaseCompletionFeasible (gadget xs) := by
    let e : Fin ws.length ⊕ Fin m ≃ Fin (numJobs (gadget xs)) :=
      finSumFinEquiv.trans (finCongr (by simp [numJobs, gadget, ws, m, k]))
    have hp : proc (gadget xs) ∘ e = fun j => if j ∈ I then D * p j else 1 := by
      funext j
      cases j with
      | inl j =>
        simp only [Function.comp_apply, ite_eq_left (hi j), p, Sum.elim_inl, proc]
        change (((ws.map (fun a => (D * a, 0))) ++
          List.replicate m (1, D * (2 * H + T)))[j.val]).1 = _
        rw [List.getElem_append_left (by simp), List.getElem_map]
        rfl
      | inr j =>
        simp only [Function.comp_apply, ite_eq_right (hc j), proc]
        change (((ws.map (fun a => (D * a, 0))) ++
          List.replicate m (1, D * (2 * H + T)))[ws.length + j.val]).1 = _
        rw [List.getElem_append_right (by simp)]
        simp
    have hr : release (gadget xs) ∘ e =
        fun j => D * (if j ∈ I then 0 else 2 * H + T) := by
      funext j
      cases j with
      | inl j =>
        simp only [Function.comp_apply, ite_eq_left (hi j), Nat.mul_zero, release]
        change (((ws.map (fun a => (D * a, 0))) ++
          List.replicate m (1, D * (2 * H + T)))[j.val]).2 = _
        rw [List.getElem_append_left (by simp), List.getElem_map]
      | inr j =>
        simp only [Function.comp_apply, ite_eq_right (hc j), release]
        change (((ws.map (fun a => (D * a, 0))) ++
          List.replicate m (1, D * (2 * H + T)))[ws.length + j.val]).2 = _
        rw [List.getElem_append_right (by simp)]
        simp
    rw [← hp, ← hr]
    exact fits_iff_instance _ e
  rw [← hgadget, ← weights_partition, ← index_subset]
  constructor
  · intro hf
    have hD : 0 < D := by simp [D, scale]
    have hv : m * (m + k + 1) = D - 1 := by simp [D, scale, m, k]
    rw [hv] at hf
    have hf' := roundFits hD (p := p) (fun j => by
      cases j with
      | inl j => simp [hi j]
      | inr j => simp [hc j, p]) hf
    have hW : T + U ≤ (3 * k + 2) * B := by
      have ht : 2 * t ≤ B := by simp [B, base]; omega
      change k * B + t + ((2 * k + 1) * B + t) ≤ _
      nlinarith only [ht]
    have hg : t + 1 ≤ B := by simp [B, base]
    have hH : I.card * (T + U) + (t + 1) ≤ H := by
      have hh := Nat.mul_le_mul_left n hW
      rw [← Nat.mul_assoc] at hh
      rw [hin]
      calc
        n * (T + U) + (t + 1) ≤ n * (3 * k + 2) * B + B := Nat.add_le_add hh hg
        _ = H := by
          change _ = (n * (3 * k + 2) + 1) * B
          ring
    have hover (A : Finset _) (hAI : A ⊆ I) (hA : k < A.card) :
        T + (t + 1) ≤ ∑ j ∈ A, p j := by
      have h := lowerSum A p B fun j hj => hG j (hAI hj)
      have hl := Nat.mul_le_mul_right B (show k + 1 ≤ A.card by omega)
      have hb : t + (t + 1) ≤ B := by simp [B, base]; omega
      change k * B + t + (t + 1) ≤ _
      rw [Nat.add_mul, one_mul] at hl
      omega
    have hpen : I.card * (3 * H + T + U) < m * (t + 1) := by
      let c := n * (3 * k + 2) + 1
      have hle : 3 * H + T + U ≤ (3 * c + (3 * k + 2)) * B := by
        change 3 * (c * B) + T + U ≤ _
        nlinarith only [hW]
      rw [hin]
      refine (Nat.mul_le_mul_left n hle).trans_lt ?_
      have hm' : m = 4 * (n * (3 * c + (3 * k + 2)) + 1) := rfl
      rw [hm']
      have hb : 0 < B := by simp [B, base]
      change _ < 4 * (n * (3 * c + (3 * k + 2)) + 1) * (t + 1)
      calc
        _ = (n * (3 * c + (3 * k + 2))) * B := by ring
        _ < (n * (3 * c + (3 * k + 2)) + 1) * B :=
          Nat.mul_lt_mul_of_pos_right (by omega) hb
        _ = _ := by change _ * (4 * (t + 1)) = _; ring
    obtain ⟨A, hAI, hA, hT⟩ := extractPrefix I hin hmc (by simp [m, anchors]) hsum hH
      (fun j hj => hg.trans (hG j hj))
      hover hpen hf'
    let F := A.preimage e₀ e₀.injective.injOn
    have hmap : F.map e₀ = A := by
      ext j
      cases j with
      | inl j => simp [F, e₀]
      | inr j =>
        have hn : Sum.inr j ∉ A := fun h => hc j (hAI h)
        simp [F, e₀, hn]
    rw [← hmap, card_map] at hA
    rw [← hmap, sum_map] at hT
    exact ⟨F, hA, hT⟩
  · rintro ⟨A, hA, hT⟩
    exact buildSchedule I p hin hmc hsum (A.map e₀) (map_subset_map.mpr (subset_univ A))
      (by simpa using hA) (by simpa [p, e₀] using hT)

private theorem gadget_wellFormed (xs : List ℕ) : WellFormed (gadget xs) := by
  have hd : 0 < scale xs.length := by simp [scale]
  have hs : 0 < setup xs.length xs.sum := by simp [setup, base]
  refine ⟨Nat.mul_pos hd hs, ?_, ?_⟩
  · intro j hj
    change j ∈ ((weights xs).map fun a => (scale xs.length * a, 0)) ++
      List.replicate (anchors xs.length) (1, _) at hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact Nat.mul_pos hd ((by simp [base] : 0 < base xs.sum).trans_le (weights_ge xs ha))
    · rw [List.eq_of_mem_replicate h]
      exact Nat.one_pos
  · change 0 < _ + anchors xs.length * (anchors xs.length + xs.length + 1)
    have h : 0 < anchors xs.length := by simp [anchors]
    exact Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos h (by omega)))


open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool
private abbrev Binary (f : Bits → ℕ) := IsPolyTime (fun x => encodeNat (f x))
private abbrev Unary (f : Bits → ℕ) := IsPolyTime (fun x => List.replicate (f x) false)

private theorem binaryAdd {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x + g x) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem binaryMul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x * g x) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem binaryConst (a : ℕ) : Binary (fun _ => a) := polyConst _

private theorem unaryLength {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary (fun x => (f x).length) := by
  simpa [Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem unaryBinary {f : Bits → ℕ} (hf : Unary f) : Binary f := by
  have h := (hf.comp polyFramedLength).comp polyFirstFrame
  simpa [Function.comp_def, show ∀ b, firstFrame (delimit b) = b from fun b => by
    simpa using firstFrame_delimit b []] using h

-- A constant output per unary index produces a list of copies.
private theorem rangeCopies {α : Type} (n : ℕ) (l : List α) :
    (List.range n).flatMap (fun _ => l) = (List.replicate n l).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatten_append]
    simp

private theorem polyCopies {n : Bits → ℕ} {f : Bits → Bits}
    (hn : Unary n) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (List.replicate (n x) (f x)).flatten) := by
  simpa only [rangeCopies] using
    (polyFlatMapRange (f := fun x _ => f x) hn (polyAfterFrame.comp hf))

private theorem unaryAdd {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x + g x) := by
  simpa only [Unary, List.replicate_add] using polyAppend hf hg

private theorem unaryMul {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x * g x) := by
  have he (n m : ℕ) :
      (List.replicate n (List.replicate m false)).flatten = List.replicate (n * m) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (n * m) m,
        List.replicate_add]
  simpa only [he] using polyCopies hf hg

private theorem unaryConst (a : ℕ) : Unary (fun _ => a) := polyConst _

private def countInput (x : Bits) : ℕ := (marks [false] x).length

private def sumPayload (x : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum x)

private def sumInput (x : Bits) : ℕ := decodeNat (sumPayload x)

private theorem countInput_poly : Unary countInput :=
  unaryLength (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem sumInput_poly : Binary sumInput :=
  by
    unfold Binary sumInput sumPayload
    simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      using (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame).comp
        Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem countInput_correct {x : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) : countInput x = xs.length := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, countInput, marks_frames, List.length_map]
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.replicate_succ]

private theorem sumInput_correct {x : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) : sumInput x = xs.sum := by
  simp [sumInput, sumPayload, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat]

private theorem anchors_poly : Unary (fun x => anchors (countInput x)) := by
  have h₁ := unaryConst 1
  have h₂ := unaryConst 2
  have h₃ := unaryConst 3
  have hn := unaryAdd (unaryMul h₂ countInput_poly) h₁
  have hc := unaryAdd (unaryMul h₃ countInput_poly) h₂
  have hs := unaryAdd (unaryMul hn hc) h₁
  exact unaryMul (unaryConst 4) (unaryAdd (unaryMul hn (unaryAdd (unaryMul h₃ hs) hc)) h₁)

private theorem parameter_poly :
    Binary (fun x => base (sumInput x)) ∧
    Binary (fun x => setup (countInput x) (sumInput x)) ∧
    Binary (fun x => capacity (countInput x) (sumInput x)) ∧
    Binary (fun x => remainder (countInput x) (sumInput x)) ∧
    Binary (fun x => scale (countInput x)) := by
  have hk := unaryBinary countInput_poly
  have hm := unaryBinary anchors_poly
  have h₁ := binaryConst 1
  have h₂ := binaryConst 2
  have h₃ := binaryConst 3
  have hB := binaryMul (binaryConst 4) (binaryAdd sumInput_poly h₁)
  have hn := binaryAdd (binaryMul h₂ hk) h₁
  have hc := binaryAdd (binaryMul h₃ hk) h₂
  exact ⟨hB, binaryMul (binaryAdd (binaryMul hn hc) h₁) hB,
    binaryAdd (binaryMul hk hB) sumInput_poly, binaryAdd (binaryMul hn hB) sumInput_poly,
    binaryAdd (binaryMul hm (binaryAdd (binaryAdd hm hk) h₁)) h₁⟩

/-- The framed representation of one job. -/
private def writeJob (p r : ℕ) : Bits := delimit (delimit (encodeNat p) ++ encodeNat r)

private theorem polyJob {p r : Bits → ℕ} (hp : Binary p) (hr : Binary r) :
    IsPolyTime (fun x => writeJob (p x) (r x)) :=
  (polyPack hp hr).comp polyDelimit

private def atInput (x : Bits) (j : ℕ) : ℕ := decodeNat (frameAt (encodeNat j) x)

private theorem atInput_correct {x : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) (j : ℕ) (hj : j < xs.length) :
    atInput x j = xs[j] := by
  have h' := frameAt_decode h (j := encodeNat j) (by simpa [decode_encodeNat] using hj)
  change some (atInput x j) = some _ at h'
  simpa only [decode_encodeNat] using Option.some.inj h'

private def writeItems (x : Bits) : Bits :=
  let k := countInput x
  let t := sumInput x
  let D := scale k
  writeJob (D * ((k + 1) * base t)) 0 ++
    ((List.range k).flatMap (fun j => writeJob (D * (base t + 2 * atInput x j)) 0) ++
      (List.replicate k (writeJob (D * base t) 0)).flatten)

private theorem polyItems : IsPolyTime writeItems := by
  obtain ⟨hB, _, _, _, hD⟩ := parameter_poly
  have hk := unaryBinary countInput_poly
  have h₀ := polyJob (binaryMul hD (binaryMul (binaryAdd hk (binaryConst 1)) hB)) (binaryConst 0)
  have h₂ := polyCopies countInput_poly (polyJob (binaryMul hD hB) (binaryConst 0))
  have hi := unaryBinary (unaryLength polyFirstFrame)
  have hval : Binary (fun z => atInput (afterFrame z) (firstFrame z).length) :=
    by
      unfold Binary atInput
      simpa only [Function.comp_def,
        Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
        (polyFrameAt hi polyAfterFrame).comp
          Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have h₁ := polyFlatMapRange (f := fun x j =>
      writeJob (scale (countInput x) * (base (sumInput x) + 2 * atInput x j)) 0)
    countInput_poly (polyJob
      (binaryMul (polyAfterFrame.comp hD)
        (binaryAdd (polyAfterFrame.comp hB) (binaryMul (binaryConst 2) hval)))
      (binaryConst 0))
  exact polyAppend h₀ (polyAppend h₁ h₂)

private def writeAnchors (x : Bits) : Bits :=
  let k := countInput x
  let t := sumInput x
  (List.replicate (anchors k)
    (writeJob 1 (scale k * (2 * setup k t + capacity k t)))).flatten

private def writeInstance (x : Bits) : Bits :=
  let k := countInput x
  let t := sumInput x
  let H := setup k t
  let T := capacity k t
  let m := anchors k
  let D := scale k
  delimit (encodeNat (D * H)) ++ (delimit (writeItems x ++ writeAnchors x) ++
    encodeNat (D * idealCost k m H T (remainder k t) + m * (m + k + 1)))

private theorem polyWriteInstance : IsPolyTime writeInstance := by
  obtain ⟨_, hH, hT, hU, hD⟩ := parameter_poly
  have hk := unaryBinary countInput_poly
  have hm := unaryBinary anchors_poly
  have hr := binaryAdd (binaryMul (binaryConst 2) hH) hT
  have ha : IsPolyTime writeAnchors :=
    polyCopies anchors_poly (polyJob (binaryConst 1) (binaryMul hD hr))
  have hcost : Binary (fun x => idealCost (countInput x) (anchors (countInput x))
      (setup (countInput x) (sumInput x)) (capacity (countInput x) (sumInput x))
      (remainder (countInput x) (sumInput x))) := by
    exact binaryAdd (binaryAdd (binaryMul hk (binaryAdd hH hT)) (binaryMul hm hr))
      (binaryMul (binaryAdd hk (binaryConst 1))
        (binaryAdd (binaryAdd (binaryMul (binaryConst 3) hH) hT) hU))
  exact polyPack (binaryMul hD hH) (polyPack (polyAppend polyItems ha)
    (binaryAdd (binaryMul hD hcost) (binaryMul hm (binaryAdd (binaryAdd hm hk) (binaryConst 1)))))

private theorem encodeJobs (jobs : List (ℕ × ℕ)) :
    bitEncode jobs = (jobs.map fun j => writeJob j.1 j.2).flatten := by
  change ((jobs.map _).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem writeInstance_correct {x : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) : writeInstance x = bitEncode (gadget xs) := by
  have hk := countInput_correct h
  have ht := sumInput_correct h
  have he : (List.range xs.length).map (atInput x) = xs := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp [atInput_correct h j h₂]
  unfold writeInstance writeItems writeAnchors
  rw [hk, ht]
  change _ = delimit (encodeNat _) ++ (delimit (bitEncode (_ : List (ℕ × ℕ))) ++ encodeNat _)
  rw [encodeJobs]
  simp only [gadget, weights, List.map_append, List.map_cons, List.map_map, List.map_replicate,
    List.flatten_append, List.flatten_cons, Function.comp_def]
  have hg (f : ℕ → Bits) :
      (List.range xs.length).flatMap (fun j => f (atInput x j)) = (xs.map f).flatten := by
    rw [List.flatMap_def]
    change ((List.range xs.length).map (f ∘ atInput x)).flatten = _
    rw [← List.map_map, he]
  rw [hg (fun a => writeJob (scale xs.length * (base xs.sum + 2 * a)) 0)]

private def reduce (x : Bits) : Bits :=
  if (undelimitBlocks x).isSome then writeInstance x else [true]

private theorem reduce_correct (x : Bits) :
    Partition.partitionDec x = serialBatchingReleaseCompletionDec (reduce x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    have hh : undelimitBlocks x = none := by
      rw [decode_list_nat] at h
      simpa using h
    simp [Partition.partitionDec, serialBatchingReleaseCompletionDec, reduce, h, hh,
      show bitDecode (α := SerialBatchingReleaseCompletionInstance) [true] = none from rfl]
  | some xs =>
    have hh : (undelimitBlocks x).isSome = true := by
      rw [decode_list_nat] at h
      cases hh : undelimitBlocks x <;> simp_all
    simp [reduce, hh, writeInstance_correct h, Partition.partitionDec, h,
      serialBatchingReleaseCompletionDec, gadget_wellFormed, gadget_iff]

private theorem partition_to_batching :
    Cslib.Complexity.PolyManyOneRed Partition.partitionDec serialBatchingReleaseCompletionDec :=
  ⟨reduce, polyIte polyUndelimitBlocksIsSome polyWriteInstance (polyConst [true]), reduce_correct⟩

end Helpers

/-- **SAT reduces to SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, class s-batch; Lenstra, Rinnooy Kan and
Brucker (1977). -/
public theorem satDec_polyManyOneRed_serialBatchingReleaseCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serialBatchingReleaseCompletionDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_to_batching

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion
