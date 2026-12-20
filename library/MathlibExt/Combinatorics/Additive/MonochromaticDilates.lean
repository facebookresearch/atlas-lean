/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

/-!
# Monochromatic sumsets with two prescribed dilations

This module copies the proof of Theorem 1.5 of Zhengxing Lian and Rongzhong Xiao,
*Monochromatic Polynomial sumset structures on N* (arXiv:2404.05226v1), from the
Lian–Xiao formalization. Its argument counts color agreements in finite windows
and applies the infinite pigeonhole principle to the window patterns.
-/

namespace PNat

open Finset

private def agreementCount (f : ℕ → Bool) (a b H n : ℕ) : ℕ :=
  ((range H).filter fun h => f (a * n + h) = f (b * n + h)).card

private lemma filter_count_le_of_injection {α β : Type*}
    (s : Finset α) (t : Finset β) (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (u : α → β)
    (hu : Function.Injective u) (hm : ∀ x ∈ s, P x → u x ∈ t ∧ Q (u x)) :
    (s.filter P).card ≤ (t.filter Q).card := by
  apply Finset.card_le_card_of_injOn u
  · intro x hx
    rcases mem_filter.mp hx with ⟨hx, hP⟩
    exact mem_filter.mpr (hm x hx hP)
  · exact hu.injOn

private lemma filter_count_le_sum {α : Type*} (s : Finset α)
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ x ∈ s, P x → Q x ∨ R x) :
    (s.filter P).card ≤ (s.filter Q).card + (s.filter R).card := by
  classical
  apply le_trans (Finset.card_le_card (t := s.filter Q ∪ s.filter R) ?_)
    (Finset.card_union_le _ _)
  intro x hx
  rcases mem_filter.mp hx with ⟨hx, hP⟩
  rcases h x hx hP with hQ | hR
  · exact mem_union_left _ (mem_filter.mpr ⟨hx, hQ⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx, hR⟩)

private lemma binary_alternative (x y z : Bool) (h : y ≠ z) : x = y ∨ x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

private lemma agreement_count_on (f : ℕ → Bool) (a b H K n : ℕ)
    (h : agreementCount f a b H n ≤ K) (s : Finset ℕ) (u : ℕ → ℕ)
    (hu : Function.Injective u) (hH : ∀ i ∈ s, u i < H) :
    (s.filter fun i => f (a * n + u i) = f (b * n + u i)).card ≤ K := by
  apply le_trans _ h
  exact filter_count_le_of_injection s (range H) _ _ u hu
    (fun i hi he => ⟨mem_range.mpr (hH i hi), he⟩)

private lemma affine_injective (d e : ℕ) (hd : 0 < d) :
    Function.Injective (fun i : ℕ => e + d * i) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

private lemma cross_pairs_bound (g : ℕ → Bool) (L K : ℕ)
    (h : ∀ t < L,
      ((range L).filter fun i => g i ≠ g (i + t)).card ≤ K) :
    ((range L).filter fun i => g i = false).card *
      ((range L).filter fun i => g i = true).card ≤ L * K := by
  classical
  let Z := (range L).filter fun i => g i = false
  let O := (range L).filter fun i => g i = true
  let Q := (range L).biUnion fun t =>
    ((range L).filter fun i => g i ≠ g (i + t)).image (fun i => (t, i))
  have hQ : Q.card ≤ L * K := by
    apply (Finset.card_biUnion_le).trans
    calc
      ∑ t ∈ range L,
          (((range L).filter fun i => g i ≠ g (i + t)).image
            (fun i => (t, i))).card
          ≤ ∑ t ∈ range L, K := by
            apply Finset.sum_le_sum
            intro t ht
            exact Finset.card_image_le.trans (h t (mem_range.mp ht))
      _ = L * K := by simp
  have hinj : Set.InjOn
      (fun p : ℕ × ℕ => (p.1 - p.2 + (p.2 - p.1), min p.1 p.2))
      (Z ×ˢ O : Finset (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hpZ : g p.1 = false := (mem_filter.mp (mem_product.mp hp).1).2
    have hpO : g p.2 = true := (mem_filter.mp (mem_product.mp hp).2).2
    have hqZ : g q.1 = false := (mem_filter.mp (mem_product.mp hq).1).2
    have hqO : g q.2 = true := (mem_filter.mp (mem_product.mp hq).2).2
    have he₁ := congrArg Prod.fst hpq
    have he₂ := congrArg Prod.snd hpq
    dsimp at he₁ he₂
    rcases le_total p.1 p.2 with hp' | hp'
    · rcases le_total q.1 q.2 with hq' | hq'
      · simp only [min_eq_left hp', min_eq_left hq'] at he₂
        apply Prod.ext <;> omega
      · simp only [min_eq_left hp', min_eq_right hq'] at he₂
        have : false = true := hpZ.symm.trans ((congrArg g he₂).trans hqO)
        exact Bool.noConfusion this
    · rcases le_total q.1 q.2 with hq' | hq'
      · simp only [min_eq_right hp', min_eq_left hq'] at he₂
        have : true = false := hpO.symm.trans ((congrArg g he₂).trans hqZ)
        exact Bool.noConfusion this
      · simp only [min_eq_right hp', min_eq_right hq'] at he₂
        apply Prod.ext <;> omega
  have hcard : (Z ×ˢ O).card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (p.1 - p.2 + (p.2 - p.1), min p.1 p.2)) _ hinj
    intro p hp
    have hpZ := mem_filter.mp (mem_product.mp hp).1
    have hpO := mem_filter.mp (mem_product.mp hp).2
    have hp₁ := mem_range.mp hpZ.1
    have hp₂ := mem_range.mp hpO.1
    apply mem_biUnion.mpr
    refine ⟨p.1 - p.2 + (p.2 - p.1), mem_range.mpr (by omega), ?_⟩
    apply mem_image.mpr
    refine ⟨min p.1 p.2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, rfl⟩
    rcases le_total p.1 p.2 with hp' | hp'
    · rw [min_eq_left hp']
      have he : p.1 + (p.1 - p.2 + (p.2 - p.1)) = p.2 := by omega
      rw [he, hpZ.2, hpO.2]
      exact Bool.false_ne_true
    · rw [min_eq_right hp']
      have he : p.2 + (p.1 - p.2 + (p.2 - p.1)) = p.1 := by omega
      rw [he, hpO.2, hpZ.2]
      exact Ne.symm Bool.false_ne_true
  simpa only [Finset.card_product, Z, O] using hcard.trans hQ

private lemma almost_single_color (g : ℕ → Bool) (L K : ℕ)
    (h : ∀ t < L,
      ((range L).filter fun i => g i ≠ g (i + t)).card ≤ 2 * K) :
    ∃ c : Bool, ((range L).filter fun i => g i ≠ c).card ≤ 4 * K := by
  have hprod := cross_pairs_bound g L (2 * K) h
  let z := ((range L).filter fun i => g i = false).card
  let o := ((range L).filter fun i => g i = true).card
  have hsum : z + o = L := by
    have hn : (fun i => ¬g i = false) = (fun i => g i = true) := by
      funext i
      cases g i <;> simp
    have hc := Finset.card_filter_add_card_filter_not (s := range L)
      (p := fun i => g i = false)
    simpa only [hn, card_range] using hc
  have hsmall : z ≤ 4 * K ∨ o ≤ 4 * K := by
    by_contra hn
    have hz : 4 * K + 1 ≤ z := by omega
    have ho : 4 * K + 1 ≤ o := by omega
    have hz' := Nat.mul_le_mul_left o hz
    have ho' := Nat.mul_le_mul_left z ho
    change z * o ≤ L * (2 * K) at hprod
    nlinarith only [hprod, hsum, hz', ho', hz, ho]
  rcases hsmall with hz | ho
  · refine ⟨true, ?_⟩
    have he : (fun i => g i ≠ true) = (fun i => g i = false) := by
      funext i
      cases g i <;> simp
    simp only [he]
    exact hz
  · refine ⟨false, ?_⟩
    have he : (fun i => g i ≠ false) = (fun i => g i = true) := by
      funext i
      cases g i <;> simp
    simp only [he]
    exact ho

private lemma sparse_agreements_give_slow_change (f : ℕ → Bool)
    (a d H K N L : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hH : a * d * L + a * (a + d) * L < H)
    (h : ∀ n ≥ N, agreementCount f a (a + d) H n ≤ K) :
    ∀ n ≥ N + a * L, ∀ t < L,
      ((range L).filter fun i =>
        f (a * n + a * d * i) ≠ f (a * n + a * d * (i + t))).card ≤ 2 * K := by
  intro n hn t ht
  let m := n - a * t
  have hmt : a * t ≤ n := by
    have := Nat.mul_le_mul_left a (Nat.le_of_lt ht)
    omega
  have hmn : m + a * t = n := Nat.sub_add_cancel hmt
  have hm : N ≤ m := by
    have := Nat.mul_le_mul_left a (Nat.le_of_lt ht)
    dsimp [m]
    omega
  have h₁ : ((range L).filter fun i =>
      f (a * n + a * d * i) = f ((a + d) * n + a * d * i)).card ≤ K := by
    apply agreement_count_on f a (a + d) H K n (h n (by omega))
      (range L) (fun i => a * d * i)
    · simpa only [zero_add] using affine_injective (a * d) 0 (Nat.mul_pos ha hd)
    · intro i hi
      have := Nat.mul_le_mul_left (a * d) (Nat.le_of_lt (mem_range.mp hi))
      omega
  have h₂ : ((range L).filter fun i =>
      f (a * m + (a * d * i + a * (a + d) * t)) =
        f ((a + d) * m + (a * d * i + a * (a + d) * t))).card ≤ K := by
    apply agreement_count_on f a (a + d) H K m (h m hm) (range L)
      (fun i => a * d * i + a * (a + d) * t)
    · simpa only [add_comm] using affine_injective (a * d) (a * (a + d) * t)
        (Nat.mul_pos ha hd)
    · intro i hi
      have hi' := Nat.mul_le_mul_left (a * d) (Nat.le_of_lt (mem_range.mp hi))
      have ht' := Nat.mul_le_mul_left (a * (a + d)) (Nat.le_of_lt ht)
      omega
  apply le_trans (filter_count_le_sum (range L)
    (fun i => f (a * n + a * d * i) ≠ f (a * n + a * d * (i + t)))
    (fun i => f (a * n + a * d * i) = f ((a + d) * n + a * d * i))
    (fun i => f (a * m + (a * d * i + a * (a + d) * t)) =
      f ((a + d) * m + (a * d * i + a * (a + d) * t))) ?_) (by omega)
  intro i _ hi
  have e₁ : a * m + (a * d * i + a * (a + d) * t) =
      a * n + a * d * (i + t) := by rw [← hmn]; ring
  have e₂ : (a + d) * m + (a * d * i + a * (a + d) * t) =
      (a + d) * n + a * d * i := by rw [← hmn]; ring
  rw [e₁, e₂]
  rcases binary_alternative (f ((a + d) * n + a * d * i))
      (f (a * n + a * d * i)) (f (a * n + a * d * (i + t))) hi with he | he
  · exact Or.inl he.symm
  · exact Or.inr he.symm

private lemma overlapping_windows (g : ℕ → Bool) (q L M : ℕ) (c e : Bool)
    (hL : 2 * M + 1 < L)
    (hc : ((range L).filter fun i => g (q + i) ≠ c).card ≤ M)
    (he : ((range L).filter fun i => g (q + 1 + i) ≠ e).card ≤ M) :
    c = e := by
  by_contra hce
  have h₁ : ((range (L - 1)).filter fun i => g (q + 1 + i) ≠ c).card ≤ M := by
    apply le_trans _ hc
    apply filter_count_le_of_injection (range (L - 1)) (range L) _ _ (fun i => i + 1)
    · intro i j h
      exact Nat.add_right_cancel h
    · intro i hi hh
      refine ⟨mem_range.mpr (by have := mem_range.mp hi; omega), ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hh
  have h₂ : ((range (L - 1)).filter fun i => g (q + 1 + i) ≠ e).card ≤ M := by
    apply le_trans _ he
    apply Finset.card_le_card
    intro i hi
    rcases mem_filter.mp hi with ⟨hi, hi'⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi; omega), hi'⟩
  have hs := filter_count_le_sum (range (L - 1)) (fun _ => True)
    (fun i => g (q + 1 + i) ≠ c) (fun i => g (q + 1 + i) ≠ e)
    (fun i _ _ => by
      by_cases hh : g (q + 1 + i) = c
      · exact Or.inr (fun hh' => hce (hh.symm.trans hh'))
      · exact Or.inl hh)
  simp only [filter_true, card_range] at hs
  omega

private lemma eventual_window_color (g : ℕ → Bool) (L M N : ℕ) (hL : 2 * M + 1 < L)
    (h : ∀ q ≥ N, ∃ c : Bool,
      ((range L).filter fun i => g (q + i) ≠ c).card ≤ M) :
    ∃ c : Bool, ∀ q ≥ N,
      ((range L).filter fun i => g (q + i) ≠ c).card ≤ M := by
  have hx : ∀ k, ∃ c : Bool,
      ((range L).filter fun i => g (N + k + i) ≠ c).card ≤ M :=
    fun k => h (N + k) (Nat.le_add_right _ _)
  choose c hc using hx
  have hstep : ∀ k, c k = c (k + 1) := by
    intro k
    apply overlapping_windows g (N + k) L M (c k) (c (k + 1)) hL (hc k)
    simpa only [Nat.add_assoc] using hc (k + 1)
  have hconst : ∀ k, c k = c 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hstep k).symm.trans ih
  refine ⟨c 0, ?_⟩
  intro q hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  simpa only [hconst] using hc k

private lemma agreement_count_not_bounded (f : ℕ → Bool) (a d K : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ H : ℕ, ∀ N : ℕ, ∃ n ≥ N, K < agreementCount f a (a + d) H n := by
  let L := 10 * K + 2
  let H := a * d * L + a * (a + d) * L + 1
  refine ⟨H, ?_⟩
  intro N
  by_contra! h
  have hbnd : ∀ n ≥ N, agreementCount f a (a + d) H n ≤ K := h
  let M := N + a * L
  have hslow := sparse_agreements_give_slow_change f a d H K N L ha hd
    (by dsimp [H]; omega) hbnd
  let g := fun q => f (a * d * q)
  have hw : ∀ q ≥ M, ∃ c : Bool,
      ((range L).filter fun i => g (q + i) ≠ c).card ≤ 4 * K := by
    intro q hq
    have hdq : M ≤ d * q := hq.trans (Nat.le_mul_of_pos_left q hd)
    obtain ⟨c, hc⟩ := almost_single_color
      (fun i => f (a * (d * q) + a * d * i)) L K
      (hslow (d * q) hdq)
    refine ⟨c, ?_⟩
    have he (i : ℕ) : g (q + i) = f (a * (d * q) + a * d * i) := by
      dsimp [g]
      congr 1
      ring
    simpa only [he] using hc
  obtain ⟨c, hc⟩ := eventual_window_color g L (4 * K) M (by dsimp [L]; omega) hw
  let n := a * d * M
  have haM : M ≤ a * M := Nat.le_mul_of_pos_left M ha
  have hbM : M ≤ (a + d) * M := Nat.le_mul_of_pos_left M (by omega)
  have hn : N ≤ n := by
    apply (show N ≤ M by dsimp [M]; omega).trans
    exact Nat.le_mul_of_pos_left M (Nat.mul_pos ha hd)
  have hca := hc (a * M) haM
  have hcb := hc ((a + d) * M) hbM
  have hea (i : ℕ) : g (a * M + i) = f (a * n + a * d * i) := by
    dsimp [g, n]
    congr 1
    ring
  have heb (i : ℕ) : g ((a + d) * M + i) = f ((a + d) * n + a * d * i) := by
    dsimp [g, n]
    congr 1
    ring
  simp only [hea] at hca
  simp only [heb] at hcb
  have hbad : ((range L).filter fun i =>
      f (a * n + a * d * i) ≠ f ((a + d) * n + a * d * i)).card ≤ 8 * K := by
    apply le_trans (filter_count_le_sum (range L) _
      (fun i => f (a * n + a * d * i) ≠ c)
      (fun i => f ((a + d) * n + a * d * i) ≠ c) ?_) (by omega)
    intro i _ hi
    by_cases hh : f (a * n + a * d * i) = c
    · exact Or.inr (fun hh' => hi (hh.trans hh'.symm))
    · exact Or.inl hh
  have hgood : ((range L).filter fun i =>
      f (a * n + a * d * i) = f ((a + d) * n + a * d * i)).card ≤ K := by
    apply agreement_count_on f a (a + d) H K n (hbnd n hn) (range L)
      (fun i => a * d * i)
    · simpa only [zero_add] using affine_injective (a * d) 0 (Nat.mul_pos ha hd)
    · intro i hi
      have := Nat.mul_le_mul_left (a * d) (Nat.le_of_lt (mem_range.mp hi))
      dsimp [H]
      omega
  have hsum := Finset.card_filter_add_card_filter_not (s := range L)
    (p := fun i => f (a * n + a * d * i) = f ((a + d) * n + a * d * i))
  rw [card_range] at hsum
  have hsle : L ≤ K + 8 * K := by
    rw [← hsum]
    exact Nat.add_le_add hgood hbad
  have hL : L = 10 * K + 2 := rfl
  omega

private lemma infinite_many_agreements (f : ℕ → Bool) (a d r : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∃ (B : Finset ℕ) (C : Set ℕ) (c : Bool),
      B.card = r ∧ C.Infinite ∧ (∀ k ∈ C, 0 < k) ∧
        ∀ h ∈ B, ∀ k ∈ C, f (a * k + h) = c ∧ f ((a + d) * k + h) = c := by
  classical
  obtain ⟨H, hH⟩ := agreement_count_not_bounded f a d (2 * r) ha hd
  let S := {n : ℕ | 0 < n ∧ 2 * r < agreementCount f a (a + d) H n}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hn, hc⟩ := hH (N + 1)
    exact ⟨n, ⟨by omega, hc⟩, by omega⟩
  let p := fun n : ℕ => fun i : Fin H => (f (a * n + i), f ((a + d) * n + i))
  let : Infinite S := Set.infinite_coe_iff.mpr hS
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber (fun n : S => p n)
  let T : Set S := {n | p n = v}
  let C := Subtype.val '' T
  have hC : C.Infinite := (Set.infinite_coe_iff.mp hv).image Subtype.val_injective.injOn
  have hCS {k : ℕ} (hk : k ∈ C) : k ∈ S := by
    obtain ⟨n, _, rfl⟩ := hk
    exact n.property
  have hcolor {k : ℕ} (hk : k ∈ C) : p k = v := by
    obtain ⟨n, hn, rfl⟩ := hk
    exact hn
  obtain ⟨n, hn⟩ := hC.nonempty
  let A := (range H).filter fun h => f (a * n + h) = f ((a + d) * n + h)
  have hA : 2 * r < A.card := (hCS hn).2
  obtain ⟨c, _, hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := A) (t := (univ : Finset Bool)) (f := fun h => f (a * n + h))
    (fun _ _ => mem_univ _) Finset.univ_nonempty
    (show (univ : Finset Bool).card * r ≤ A.card by simpa using Nat.le_of_lt hA)
  obtain ⟨B, hB, hBr⟩ := Finset.exists_subset_card_eq hc
  refine ⟨B, C, c, hBr, hC, fun k hk => (hCS hk).1, ?_⟩
  intro h hh k hk
  have hhB := mem_filter.mp (hB hh)
  have hhA := mem_filter.mp hhB.1
  let i : Fin H := ⟨h, mem_range.mp hhA.1⟩
  have he : p k i = p n i := congrFun ((hcolor hk).trans (hcolor hn).symm) i
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  exact ⟨he₁.trans hhB.2, he₂.trans (hhA.2.symm.trans hhB.2)⟩

private lemma ordered_positive_configuration (r a b : ℕ+) (hab : a < b) (χ : ℕ+ → Bool) :
    ∃ (B : Finset ℕ+) (C : Set ℕ+) (c : Bool),
      B.card = (r : ℕ) ∧ C.Infinite ∧
        ∀ x ∈ B, ∀ y ∈ C, χ (x + a * y) = c ∧ χ (x + b * y) = c := by
  classical
  let d := (b : ℕ) - (a : ℕ)
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hab' : (a : ℕ) + d = (b : ℕ) := Nat.add_sub_of_le (Nat.le_of_lt hab)
  obtain ⟨B, C, c, hBr, hC, hpos, hcol⟩ := infinite_many_agreements
    (fun n => χ n.succPNat) a d r a.pos hd
  let j : C → ℕ+ := fun y => ⟨y.val, hpos y.val y.property⟩
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    exact congrArg PNat.val h
  have hCr : (Set.range j).Infinite := by
    let : Infinite C := Set.infinite_coe_iff.mpr hC
    exact Set.infinite_range_of_injective hj
  refine ⟨B.image Nat.succPNat, Set.range j, c, ?_, hCr, ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.succPNat_injective]
    exact hBr
  · intro x hx y hy
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    obtain ⟨k, rfl⟩ := hy
    have he₁ : h.succPNat + a * j k = ((a : ℕ) * k.val + h).succPNat := by
      apply PNat.eq
      change h + 1 + (a : ℕ) * k.val = (a : ℕ) * k.val + h + 1
      omega
    have he₂ : h.succPNat + b * j k = (((a : ℕ) + d) * k.val + h).succPNat := by
      apply PNat.eq
      change h + 1 + (b : ℕ) * k.val = ((a : ℕ) + d) * k.val + h + 1
      rw [hab']
      omega
    rw [he₁, he₂]
    exact hcol h hh k.val k.property

private theorem exists_monochromatic_two_dilates_of_ne (r a b : ℕ+) (hab : a ≠ b)
    (χ : ℕ+ → Bool) :
    ∃ (B : Finset ℕ+) (C : Set ℕ+) (c : Bool),
      B.card = (r : ℕ) ∧ C.Infinite ∧
        ∀ x ∈ B, ∀ y ∈ C, χ (x + a * y) = c ∧ χ (x + b * y) = c := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered_positive_configuration r a b h χ
  · obtain ⟨B, C, c, hB, hC, hc⟩ := ordered_positive_configuration r b a h χ
    exact ⟨B, C, c, hB, hC, fun x hx y hy => (hc x hx y hy).symm⟩

/-- Every two-coloring of the positive integers contains both `B + aC` and `B + bC`
in one common color, with exactly `r` elements of `B` and infinitely many elements of `C`.
Lian and Xiao's Theorem 1.5 states the case `a ≠ b`. When the slopes coincide, the
first color equality for the slopes `a` and `a + 1` gives both required equalities. -/
public theorem exists_monochromatic_two_dilates (r a b : ℕ+) (χ : ℕ+ → Bool) :
    ∃ (B : Finset ℕ+) (C : Set ℕ+) (c : Bool),
      B.card = (r : ℕ) ∧ C.Infinite ∧
        ∀ x ∈ B, ∀ y ∈ C, χ (x + a * y) = c ∧ χ (x + b * y) = c := by
  by_cases hab : a = b
  · subst b
    have hlt : a < a + 1 := by
      change (a : ℕ) < (a : ℕ) + 1
      omega
    obtain ⟨B, C, c, hB, hC, hχ⟩ := exists_monochromatic_two_dilates_of_ne r a (a + 1) hlt.ne χ
    refine ⟨B, C, c, hB, hC, fun x hx y hy => ?_⟩
    exact ⟨(hχ x hx y hy).1, (hχ x hx y hy).1⟩
  · exact exists_monochromatic_two_dilates_of_ne r a b hab χ

end PNat
