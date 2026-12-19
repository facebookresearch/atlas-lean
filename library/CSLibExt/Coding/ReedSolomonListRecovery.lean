/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ListRecovery
public import CSLibExt.Coding.ReedSolomon
import Mathlib.Algebra.Order.Chebyshev

/-!
# List recovery of Reed–Solomon evaluation codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.3, Theorem 12.3.4, p. 261, states efficient list recovery with polynomial list size for
$k\le n\le q$ at the square-root agreement threshold; the explicit combinatorial bound in the
stated parameter range is proved here. -/

public section

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

private lemma count_strict {A B : Type*} [DecidableEq B] (C : Finset A) (U : Finset B)
    (H : A → Finset B)
    {t n g : ℕ} (hin : ∀ c ∈ C, H c ⊆ U) (ht : ∀ c ∈ C, t ≤ (H c).card)
    (hn : ∀ c ∈ C, (H c).card ≤ n)
    (hg : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((H c).filter (· ∈ H d)).card ≤ g)
    (hgap : U.card * g < t ^ 2) : C.card ≤ U.card * n := by
  classical
  let m (b : B) := (C.filter (fun c ↦ b ∈ H c)).card
  have count (c : A) (hc : c ∈ C) : (U.filter (· ∈ H c)).card = (H c).card := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hin c hc)]
  have low : C.card * t ≤ ∑ b ∈ U, m b := by
    simp only [m, card_filter, sum_comm (s := U) (t := C)]
    calc _ ≤ ∑ c ∈ C, (H c).card := by simpa using sum_le_sum ht
         _ = _ := sum_congr rfl fun c hc ↦ by rw [← count c hc, card_filter]
  have pairs : ∑ b ∈ U, m b ^ 2 = ∑ c ∈ C, ∑ d ∈ C, ((H c).filter (· ∈ H d)).card := by
    simp only [m, card_filter, sq, sum_mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro c hc; rw [sum_comm]
    apply sum_congr rfl; intro d _
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hin c hc)]
  have upper : ∑ b ∈ U, m b ^ 2 ≤ C.card * (n + C.card * g) := by
    rw [pairs, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum; intro c hc
    rw [← add_sum_erase C _ hc]
    apply Nat.add_le_add
    · simpa using hn c hc
    · calc
        _ ≤ (C.erase c).card * g := by
          rw [← smul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun d hd ↦
            hg c hc d (mem_of_mem_erase hd) (ne_of_mem_erase hd).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))
  have a := (Nat.pow_le_pow_left low 2).trans ((sq_sum_le_card_mul_sum_sq (s := U) (f := m)).trans
    (Nat.mul_le_mul_left _ upper))
  by_cases h : C.card = 0
  · simp [h]
  have b : C.card * (C.card * t ^ 2) ≤ C.card * (U.card * n + C.card * (U.card * g)) := by
    nlinarith only [a]
  have d := Nat.le_of_mul_le_mul_left b (Nat.pos_of_ne_zero h)
  have e := Nat.mul_le_mul_left C.card (Nat.succ_le_of_lt hgap)
  nlinarith only [d, e]

private lemma count_boundary {A B : Type*} [DecidableEq B] (C : Finset A) (U : Finset B)
    (H : A → Finset B)
    {t n g v : ℕ} (hin : ∀ c ∈ C, H c ⊆ U) (ht : ∀ c ∈ C, t ≤ (H c).card)
    (hn : ∀ c ∈ C, (H c).card ≤ n) (hgt : g < t) (hv : U.card ≤ v)
    (hg : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((H c).filter (· ∈ H d)).card ≤ g)
    (hgap : v * g ≤ t ^ 2) : C.card ≤ max 1 (v * (v * n)) := by
  classical
  by_cases small : C.card ≤ 1
  · exact small.trans (le_max_left ..)
  let omitB b := C.filter fun c ↦ b ∉ H c
  have miss (c) (hc : c ∈ C) : ∃ b ∈ U, b ∉ H c := by
    by_contra! hall
    obtain ⟨d,hd,hne⟩ : ∃ d ∈ C, d ≠ c := by
      by_contra! he; apply small
      exact card_le_one.mpr fun x hx y hy ↦ (he x hx).trans (he y hy).symm
    have sub : H d ⊆ H c := fun b hb ↦ hall b (hin d hd hb)
    have h := hg d hd c hc hne
    rw [filter_mem_eq_inter, inter_eq_left.mpr sub] at h
    exact (Nat.not_le_of_gt hgt) ((ht d hd).trans h)
  have cover : C ⊆ U.biUnion omitB := by
    intro c hc; obtain ⟨b,hb,hh⟩ := miss c hc
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hc,hh⟩⟩
  apply le_trans (card_le_card cover); apply le_trans card_biUnion_le
  apply le_trans _ (le_max_right ..)
  calc ∑ b ∈ U, (omitB b).card ≤ ∑ _b ∈ U, v * n := by
         apply sum_le_sum; intro b hb
         have hh (c) (hc : c ∈ omitB b) := mem_filter.mp hc
         have sub : ∀ c ∈ omitB b, H c ⊆ U.erase b := by
           intro c hc x hx; exact mem_erase.mpr ⟨fun he ↦ (hh c hc).2 (he ▸ hx),
             hin c (hh c hc).1 hx⟩
         have hlt : (U.erase b).card < v := (card_erase_lt_of_mem hb).trans_le hv
         have gap : (U.erase b).card * g < t ^ 2 := by
           by_cases h0 : g = 0
           · subst g; simp only [mul_zero]; positivity
           · exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero h0)).trans_le hgap
         exact (count_strict _ _ H sub (fun c hc ↦ ht c (hh c hc).1)
           (fun c hc ↦ hn c (hh c hc).1) (fun c hc d hd ↦ hg c (hh c hc).1 d (hh d hd).1)
           gap).trans (Nat.mul_le_mul_right _ hlt.le)
       _ ≤ _ := by simpa using Nat.mul_le_mul_right (v * n) hv

open scoped Classical in
/-- **List recovery at the square-root agreement threshold.** Fix $n$ distinct evaluation points
in a finite field with decidable equality. Use all Reed–Solomon words given by polynomials of
degree below $k$, with $2\le k\le n$. Supply a list of at most $\ell$ field symbols at each
coordinate, where $1\le\ell\le n$. For an error fraction $0\le\zeta\le1$, a word qualifies if
its symbol belongs to the supplied list on at least $t=(1-\zeta)n$ coordinates. If
$t^2\ge n\ell\max\{k-1,0\}$, at most $n^5$ words qualify, including at equality.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.3, Theorem 12.3.4, p. 261, states efficient list recovery with polynomial list size for
$k\le n\le q$ at the square-root agreement threshold; the bound $n^5$ for $2\le k\le n$,
$1\le\ell\le n$, including equality at the threshold, is proved here; no runtime bound is
asserted. -/
theorem isListRecoverable_code {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n k ℓ : ℕ} {α : Fin n → F} (hα : Function.Injective α) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1)
    (hscore : (n * ℓ * (k - 1) : ℕ) ≤ ((1 - ζ) * n) ^ 2) :
    IsListRecoverable (univ.filter (fun c : Fin n → F ↦ c ∈ code α k)) ζ ℓ (n ^ 5) := by
  classical
  rw [isListRecoverable_iff_ceil]; intro S hS
  let t := ⌈(1 - ζ) * (Fintype.card (Fin n) : ℝ)⌉₊
  let C := (univ.filter (fun c : Fin n → F ↦ c ∈ code α k)).filter fun c ↦
    t ≤ (univ.filter (fun i ↦ c i ∈ S i)).card
  let U := univ.sigma S
  let H (c : Fin n → F) := (univ.filter fun i ↦ c i ∈ S i).image (fun i ↦ Sigma.mk i (c i))
  have hit (c) : (H c).card = (univ.filter (fun i ↦ c i ∈ S i)).card :=
    card_image_of_injective _ fun _ _ he ↦ congrArg Sigma.fst he
  have hpair (c) (hc : c ∈ C) (d) (hd : d ∈ C) (hne : c ≠ d) :
      ((H c).filter (· ∈ H d)).card ≤ k - 1 := by
    obtain ⟨p, hp, hpc⟩ := mem_code.mp (mem_filter.mp (mem_filter.mp hc).1).2
    obtain ⟨q, hq, hqd⟩ := mem_code.mp (mem_filter.mp (mem_filter.mp hd).1).2
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hpc.symm.trans (h ▸ hqd)))
    have hdeg := (natDegree_lt_iff_degree_lt hpq).mpr ((degree_sub_le p q).trans_lt (max_lt hp hq))
    have hg := card_eval_eq_zero_le hα hpq
    have graph {x : (i : Fin n) × F} {w : Fin n → F} (h : x ∈ H w) : x.2 = w x.1 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp h; rfl
    apply le_trans _ (hg.trans (by omega))
    apply card_le_card_of_injOn Sigma.fst
    · intro x hx
      obtain ⟨hxc,hxd⟩ := mem_filter.mp hx
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      rw [eval_sub, sub_eq_zero]; change encode α p x.1 = encode α q x.1
      rw [hpc,hqd]; exact (graph hxc).symm.trans (graph hxd)
    · intro x hx y hy he
      obtain ⟨i,a⟩ := x; obtain ⟨j,b⟩ := y
      change i = j at he; subst j
      congr 1; exact (graph (mem_filter.mp hx).1).trans (graph (mem_filter.mp hy).1).symm
  have hnat : n * ℓ * (k - 1) ≤ t ^ 2 := by
    have hle : (1 - ζ) * n ≤ (t : ℝ) := by simpa [t] using Nat.le_ceil ((1 - ζ) * n)
    have hpos := mul_nonneg (sub_nonneg.mpr hζ.2) (Nat.cast_nonneg n (α := ℝ))
    exact_mod_cast hscore.trans (pow_le_pow_left₀ hpos hle 2)
  have hgt : k - 1 < t := by
    have hg : k - 1 < n * ℓ := by have := Nat.le_mul_of_pos_right n hℓ; omega
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 2
    have h₂ := Nat.mul_lt_mul_of_pos_right hg (show 0 < k - 1 by omega)
    nlinarith only [h₁, h₂, hnat]
  have h := count_boundary C U H (t := t) (n := n) (g := k - 1) (v := n * ℓ)
    (fun c _ x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    (fun c hc ↦ (hit c).symm ▸ (mem_filter.mp hc).2)
    (fun c _ ↦ by
      rw [hit]; simpa using card_le_card (filter_subset (fun i ↦ c i ∈ S i) univ)) hgt
    (by simpa [U, card_sigma] using sum_le_sum (s := univ) (fun i _ ↦ hS i)) hpair hnat
  apply h.trans (max_le (one_le_pow₀ (by omega : 1 ≤ n)) ?_)
  calc n * ℓ * (n * ℓ * n) ≤ n * n * (n * n * n) := by gcongr
       _ = _ := by ring

end Cslib.CodingTheory.ReedSolomon
