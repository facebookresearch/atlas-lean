/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-commutative Balog–Szemerédi–Gowers

`WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers.noncommutativeBalogSzemerediGowers`
shows that a finite nonempty set of high multiplicative energy has a large intersection with a
left translate of an approximate subgroup. The proof extracts a subset with a small quotient set
and applies Ruzsa covering to powers of its popular quotients.
-/

public section

namespace WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers

open scoped Pointwise

section

open Finset

private def fiberCard {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) (b : β) : ℝ :=
  ((T.filter fun a ↦ f a = b).card : ℝ)

private lemma sum_fiberCard {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) (S : Finset β) :
    ∑ b ∈ S, fiberCard T f b = ((T.filter fun a ↦ f a ∈ S).card : ℝ) := by
  unfold fiberCard
  exact_mod_cast sum_card_fiberwise_eq_card_filter T S f

private lemma card_mul_le_of_fibers {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) (S : Finset β) (t : ℝ)
    (h : ∀ b ∈ S, t ≤ fiberCard T f b) : t * S.card ≤ T.card := by
  calc
    t * S.card = ∑ _b ∈ S, t := by simp [mul_comm]
    _ ≤ ∑ b ∈ S, fiberCard T f b := sum_le_sum h
    _ ≤ T.card := by rw [sum_fiberCard]; exact_mod_cast card_filter_le T _

private lemma popular_fibers {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) (Y : Finset β) {t M : ℝ} (ht : 0 ≤ t)
    (hM : ∀ b ∈ Y, fiberCard T f b ≤ M)
    (henergy : 2 * t * T.card ≤ ∑ b ∈ Y, fiberCard T f b ^ 2) :
    ∃ S : Finset β, (∀ b, b ∈ S ↔ b ∈ Y ∧ t ≤ fiberCard T f b) ∧
      t * T.card ≤ M * ((T.filter fun a ↦ f a ∈ S).card : ℝ) := by
  classical
  let S := Y.filter fun b ↦ t ≤ fiberCard T f b
  refine ⟨S, fun _ ↦ mem_filter, ?_⟩
  have h (b) (hb : b ∈ Y) :
      fiberCard T f b ^ 2 ≤ t * fiberCard T f b +
        if b ∈ S then M * fiberCard T f b else 0 := by
    have hr : 0 ≤ fiberCard T f b := Nat.cast_nonneg _
    by_cases hbS : b ∈ S
    · simp only [hbS, ↓reduceIte, sq]
      exact (mul_le_mul_of_nonneg_right (hM b hb) hr).trans
        (le_add_of_nonneg_left (mul_nonneg ht hr))
    · simp only [hbS, ↓reduceIte, add_zero, sq]
      exact mul_le_mul_of_nonneg_right
        (le_of_not_ge fun h ↦ hbS (mem_filter.mpr ⟨hb, h⟩)) hr
  have hsum := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum] at hsum
  have hfilter : Y.filter (· ∈ S) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  rw [hfilter, sum_fiberCard, sum_fiberCard] at hsum
  have htotal : ((T.filter fun a ↦ f a ∈ Y).card : ℝ) ≤ T.card := by
    exact_mod_cast card_filter_le T _
  linarith only [henergy, hsum, mul_le_mul_of_nonneg_left htotal ht]

-- Average the sizes after deleting vertices incident to too many bad pairs.
private lemma clean_neighborhood {α : Type*} (A : Finset α) (N : α → Finset α) (bad : α → α → Prop)
    [DecidableRel bad] {d k : ℝ} (hA : A.Nonempty) (hk : 0 < k)
    (hsize : 2 * d * A.card ≤ ∑ y ∈ A, ((N y).card : ℝ))
    (hbad : ∑ y ∈ A, ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) ≤ k * (d * A.card)) :
    ∃ y ∈ A, ∃ D ⊆ N y, d ≤ D.card ∧
      ∀ u ∈ D, (((N y).filter (bad u)).card : ℝ) ≤ k := by
  classical
  let degree (y u : α) := (((N y).filter (bad u)).card : ℝ)
  let D (y : α) := (N y).filter fun u ↦ degree y u ≤ k
  have hdelete (y : α) :
      k * ((N y).card : ℝ) ≤ k * ((D y).card : ℝ) + ∑ u ∈ N y, degree y u := by
    simp only [D, natCast_card_filter, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ N y, k := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro u _
        by_cases hu : degree y u ≤ k
        · simpa [hu] using (show 0 ≤ degree y u from Nat.cast_nonneg _)
        · simpa [hu] using (le_of_not_ge hu)
  have hs := sum_le_sum (s := A) fun y _ ↦ hdelete y
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hmean : ∑ _y ∈ A, d ≤ ∑ y ∈ A, ((D y).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hk
    simp only [sum_const, nsmul_eq_mul]
    linarith only [hs, hbad, mul_le_mul_of_nonneg_left hsize hk.le]
  obtain ⟨y, hy, hyD⟩ := exists_le_of_sum_le hA hmean
  exact ⟨y, hy, D y, filter_subset _ _, hyD, fun u hu ↦ (mem_filter.mp hu).2⟩

variable {G : Type*} [Group G] [DecidableEq G]

private lemma product_fiber_bound (A B : Finset G) (z : G) :
    fiberCard (A ×ˢ B) (fun p ↦ p.1 * p.2) z ≤ A.card := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.fst
    (fun _ hp ↦ (mem_product.mp (mem_filter.mp hp).1).1) ?_
  intro p hp q hq he
  have hmul := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  exact Prod.ext he (mul_left_cancel (by simpa only [he] using hmul))

private lemma popular_products (A : Finset G) (L : ℝ) (hL : 0 < L) (hA : A.Nonempty)
    (hE : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A) :
    ∃ P : Finset G, (P.card : ℝ) ≤ L * A.card ∧
      (A.card : ℝ) ^ 2 / L ≤ ∑ y ∈ A, ((A.filter fun x ↦ x * y ∈ P).card : ℝ) := by
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have he : 2 * ((A.card : ℝ) / L) * ((A ×ˢ A).card : ℝ) ≤
      ∑ b ∈ A * A, fiberCard (A ×ˢ A) (fun p ↦ p.1 * p.2) b ^ 2 := by
    have hs : (A.mulEnergy A : ℝ) =
        ∑ b ∈ A * A, fiberCard (A ×ˢ A) (fun p ↦ p.1 * p.2) b ^ 2 := by
      unfold fiberCard
      exact_mod_cast mulEnergy_eq_sum_sq' A A
    rw [← hs, card_product, Nat.cast_mul]
    convert hE using 1
    ring
  obtain ⟨P, hP, hm⟩ := popular_fibers (A ×ˢ A) (fun p ↦ p.1 * p.2) (A * A)
    (div_nonneg hn.le hL.le) (fun b _ ↦ product_fiber_bound A A b) he
  refine ⟨P, ?_, ?_⟩
  · have hh := card_mul_le_of_fibers (A ×ˢ A) (fun p ↦ p.1 * p.2) P _ (fun b hb ↦ ((hP b).mp hb).2)
    rw [card_product, Nat.cast_mul, div_mul_eq_mul_div] at hh
    have hh' := (div_le_iff₀ hL).mp hh
    apply le_of_mul_le_mul_left _ hn
    simpa only [mul_assoc, mul_comm (A.card : ℝ) L] using hh'
  · have hs : (((A ×ˢ A).filter fun p ↦ p.1 * p.2 ∈ P).card : ℝ) =
        ∑ y ∈ A, ((A.filter fun x ↦ x * y ∈ P).card : ℝ) := by
      simp only [natCast_card_filter, sum_product]
      exact sum_comm
    rw [hs, card_product, Nat.cast_mul] at hm
    apply le_of_mul_le_mul_left _ hn
    convert hm using 1
    ring

private lemma extraction (A : Finset G) (L : ℝ) (hL : 0 < L) (hA : A.Nonempty)
    (hE : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A) :
    ∃ D ⊆ A, (A.card : ℝ) / (2 * L) ≤ D.card ∧
      ((D / D).card : ℝ) ≤ 1024 * L ^ 9 * A.card := by
  classical
  obtain ⟨P, hP, he⟩ := popular_products A L hL hA hE
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  let N (y : G) := A.filter fun x ↦ x * y ∈ P
  let t := (A.card : ℝ) / (16 * L ^ 2)
  let k := (A.card : ℝ) / (8 * L)
  let Q := (P / P).filter fun q ↦ t ≤ fiberCard (P ×ˢ P) (fun p ↦ p.1 / p.2) q
  let bad (u v : G) := u / v ∉ Q
  have ht : 0 < t := by dsimp [t]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hcount (u v : G) (hb : bad u v) :
      (((A.filter fun y ↦ u ∈ N y ∧ v ∈ N y).card : ℕ) : ℝ) ≤ t := by
    by_cases hq : u / v ∈ P / P
    · have hf : fiberCard (P ×ˢ P) (fun p ↦ p.1 / p.2) (u / v) ≤ t :=
        le_of_not_ge fun hh ↦ hb (mem_filter.mpr ⟨hq, hh⟩)
      refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
        (fun y ↦ (u * y, v * y)) ?_ ?_)) hf
      · intro y hy
        obtain ⟨hu, hv⟩ := (mem_filter.mp hy).2
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩,
          by simp [div_eq_mul_inv, mul_assoc]⟩
      · intro y _ z _ heq
        exact mul_left_cancel (congrArg Prod.fst heq)
    · rw [filter_eq_empty_iff.mpr]
      · simpa using ht.le
      · intro y _
        rintro ⟨hu, hv⟩
        apply hq
        exact mem_div.mpr ⟨u * y, (mem_filter.mp hu).2, v * y, (mem_filter.mp hv).2,
          by simp [div_eq_mul_inv, mul_assoc]⟩
  have hbtotal : ∑ y ∈ A, ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) ≤
      k * ((A.card : ℝ) / (2 * L) * A.card) := by
    let w (y u v : G) : ℝ := if u ∈ N y ∧ v ∈ N y ∧ bad u v then 1 else 0
    have hw (y : G) : ∑ u ∈ N y, (((N y).filter (bad u)).card : ℝ) =
        ∑ u ∈ A, ∑ v ∈ A, w y u v := by
      change ∑ u ∈ A.filter (fun u ↦ u * y ∈ P),
        (((N y).filter (bad u)).card : ℝ) = _
      rw [sum_filter]
      apply sum_congr rfl
      intro u hu
      by_cases hup : u * y ∈ P
      · simp only [hup, ↓reduceIte, natCast_card_filter]
        change (∑ v ∈ A.filter (fun v ↦ v * y ∈ P), if bad u v then (1 : ℝ) else 0) = _
        rw [sum_filter]
        exact sum_congr rfl fun v hv ↦ by simp [w, N, hu, hv, hup, ite_and]
      · have huN : u ∉ N y := by simp [N, hup]
        simp [w, huN, hup]
    calc
      _ = ∑ u ∈ A, ∑ v ∈ A, ∑ y ∈ A, w y u v := by
        simp_rw [hw]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ ∑ _u ∈ A, ∑ _v ∈ A, t := by
        refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
        by_cases hb : bad u v
        · simpa only [w, hb, and_true, ← natCast_card_filter] using hcount u v hb
        · simpa [w, hb] using ht.le
      _ = _ := by simp [t, k]; ring
  have he' : 2 * ((A.card : ℝ) / (2 * L)) * A.card ≤ ∑ y ∈ A, ((N y).card : ℝ) := by
    convert he using 1
    field_simp
  obtain ⟨y, _, D, hDN, hsize, hgood⟩ := clean_neighborhood A N bad hA hk he' hbtotal
  have hN : 4 * k ≤ (N y).card := by
    calc
      4 * k = (A.card : ℝ) / (2 * L) := by dsimp [k]; ring
      _ ≤ D.card := hsize
      _ ≤ (N y).card := Nat.cast_le.mpr (card_le_card hDN)
  have hquot (q : G) (hq : q ∈ D / D) :
      2 * k ≤ fiberCard (Q ×ˢ Q) (fun p ↦ p.1 / p.2) q := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_div.mp hq
    let J := (N y).filter fun z ↦ ¬bad u z ∧ ¬bad v z
    have hcover : N y ⊆ (N y).filter (bad u) ∪ (N y).filter (bad v) ∪ J := by
      intro z hz
      by_cases hu' : bad u z <;> by_cases hv' : bad v z <;> simp [J, hz, hu', hv']
    have hcard : ((N y).card : ℝ) ≤
        (((N y).filter (bad u)).card : ℝ) + (((N y).filter (bad v)).card : ℝ) + J.card := by
      exact_mod_cast (card_le_card hcover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    refine (show 2 * k ≤ (J.card : ℝ) by linarith [hgood u hu, hgood v hv]).trans ?_
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun z ↦ (u / z, v / z)) ?_ ?_
    · intro z hz
      obtain ⟨hu', hv'⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨of_not_not hu', of_not_not hv'⟩,
        by simp [div_eq_mul_inv, mul_assoc]⟩
    · intro a _ b _ hab
      exact div_right_injective (congrArg Prod.fst hab)
  have hQ := card_mul_le_of_fibers (P ×ˢ P) (fun p ↦ p.1 / p.2) Q t
    (fun _ h ↦ (mem_filter.mp h).2)
  have hQ' : (Q.card : ℝ) ≤ 16 * L ^ 4 * A.card := by
    apply le_of_mul_le_mul_left _ ht
    calc
      _ ≤ ((P ×ˢ P).card : ℝ) := hQ
      _ = (P.card : ℝ) ^ 2 := by simp [sq]
      _ ≤ (L * A.card) ^ 2 := by gcongr
      _ = _ := by dsimp [t]; field_simp
  refine ⟨D, hDN.trans (filter_subset _ _), hsize, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2 * k by positivity)
  calc
    _ ≤ ((Q ×ˢ Q).card : ℝ) := card_mul_le_of_fibers _ _ _ _ hquot
    _ = (Q.card : ℝ) ^ 2 := by simp [sq]
    _ ≤ (16 * L ^ 4 * A.card) ^ 2 := by gcongr
    _ = _ := by dsimp [k]; field_simp; ring

-- The equality of left quotients in a rectangle is equivalent to that of its right quotients.
private lemma quotient_energy (D : Finset G) : D.mulEnergy D⁻¹ = D⁻¹.mulEnergy D := by
  rw [mulEnergy_eq_card_filter, mulEnergy_eq_card_filter]
  let e : ((G × G) × G × G) ≃ ((G × G) × G × G) :=
    { toFun := fun p ↦ ((p.2.1⁻¹, p.1.1), (p.2.2, p.1.2⁻¹))
      invFun := fun p ↦ ((p.1.2, p.2.2⁻¹), (p.1.1⁻¹, p.2.1))
      left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp
      right_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp }
  apply card_equiv e
  rintro ⟨⟨a, b⟩, c, d⟩
  have he : a * b = c * d ↔ c⁻¹ * a = d * b⁻¹ := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (fun z ↦ c⁻¹ * z * b⁻¹) h
    · intro h
      simpa [mul_assoc] using congrArg (fun z ↦ c * z * b) h
  simp only [e, Equiv.coe_fn_mk, mem_filter, mem_product, mem_inv', inv_inv, he]
  tauto

private lemma inverse_fiber (D : Finset G) (r : G) :
    fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) r⁻¹ =
      fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) r := by
  unfold fiberCard
  congr 1
  let e : G × G ≃ G × G :=
    { toFun := fun p ↦ (p.2⁻¹, p.1⁻¹)
      invFun := fun p ↦ (p.2⁻¹, p.1⁻¹)
      left_inv := by rintro ⟨a, b⟩; simp
      right_inv := by rintro ⟨a, b⟩; simp }
  apply card_equiv e
  rintro ⟨a, b⟩
  simp only [e, Equiv.coe_fn_mk, mem_filter, mem_product, mem_inv', inv_inv, ← mul_inv_rev]
  rw [inv_eq_iff_eq_inv]
  tauto

private lemma popular_right_quotients (D : Finset G) (M : ℝ) (hM : 0 < M)
    (hD : D.Nonempty) (hquot : ((D / D).card : ℝ) ≤ M * D.card) :
    ∃ R : Finset G, 1 ∈ R ∧ R⁻¹ = R ∧
      (∀ r ∈ R, (D.card : ℝ) / (2 * M) ≤ fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) r) ∧
      ∃ g : G, (D.card : ℝ) / (2 * M) ≤ (((g • R) ∩ D).card : ℝ) := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have ht : 0 < (D.card : ℝ) / (2 * M) := by positivity
  have hc : (D.card : ℝ) ^ 4 ≤ ((D / D).card : ℝ) * D⁻¹.mulEnergy D := by
    have h : D.card ^ 4 ≤ (D / D).card * D.mulEnergy D⁻¹ := by
      simpa only [div_eq_mul_inv, card_inv, ← pow_add] using le_card_mul_mul_mulEnergy D D⁻¹
    rw [quotient_energy] at h
    exact_mod_cast h
  have he : (D.card : ℝ) ^ 3 ≤ M * D⁻¹.mulEnergy D := by
    have hh := hc.trans (mul_le_mul_of_nonneg_right hquot (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ hn
    convert hh using 1 <;> ring
  have hs : (D⁻¹.mulEnergy D : ℝ) =
      ∑ b ∈ D⁻¹ * D, fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) b ^ 2 := by
    unfold fiberCard
    exact_mod_cast mulEnergy_eq_sum_sq' D⁻¹ D
  have he' : 2 * ((D.card : ℝ) / (2 * M)) * ((D⁻¹ ×ˢ D).card : ℝ) ≤
      ∑ b ∈ D⁻¹ * D, fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) b ^ 2 := by
    rw [← hs, card_product, card_inv, Nat.cast_mul]
    have hd : (D.card : ℝ) ^ 3 / M ≤ D⁻¹.mulEnergy D :=
      (div_le_iff₀ hM).mpr (by simpa only [mul_comm M] using he)
    convert hd using 1
    field_simp
  have hm (b : G) (_ : b ∈ D⁻¹ * D) :
      fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) b ≤ D.card := by
    simpa only [card_inv] using product_fiber_bound D⁻¹ D b
  have hp := @popular_fibers (G × G) G _ (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) (D⁻¹ * D)
    ((D.card : ℝ) / (2 * M)) (D.card : ℝ) ht.le hm he'
  obtain ⟨R, hR, hmass⟩ := hp
  have hnbr : ∑ _a ∈ D⁻¹, ((D.card : ℝ) / (2 * M)) ≤
      ∑ a ∈ D⁻¹, (((D.filter fun b ↦ a * b ∈ R).card : ℕ) : ℝ) := by
    have hfilter : (((D⁻¹ ×ˢ D).filter fun p ↦ p.1 * p.2 ∈ R).card : ℝ) =
        ∑ a ∈ D⁻¹, (((D.filter fun b ↦ a * b ∈ R).card : ℕ) : ℝ) := by
      simp only [natCast_card_filter, sum_product]
    rw [hfilter, card_product, card_inv, Nat.cast_mul] at hmass
    apply le_of_mul_le_mul_left _ hn
    simp only [sum_const, card_inv, nsmul_eq_mul]
    convert hmass using 1
    ring
  obtain ⟨a, ha, hdeg⟩ := exists_le_of_sum_le hD.inv hnbr
  have hone : 1 ∈ R := by
    refine (hR 1).mpr ⟨?_, hdeg.trans ?_⟩
    · exact mem_mul.mpr ⟨a, ha, a⁻¹, mem_inv'.mp ha, mul_inv_cancel a⟩
    · apply Nat.cast_le.mpr
      refine card_le_card_of_injOn (fun b ↦ (b⁻¹, b)) ?_ (fun _ _ _ _ e ↦ congrArg Prod.snd e)
      intro b hb
      have hbD := (mem_filter.mp hb).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inv.mpr ⟨b, hbD, rfl⟩, hbD⟩,
        inv_mul_cancel b⟩
  have hsymm : R⁻¹ = R := by
    ext r
    rw [mem_inv', hR, hR, inverse_fiber]
    have hm : r⁻¹ ∈ D⁻¹ * D ↔ r ∈ D⁻¹ * D := by
      rw [← mem_inv', mul_inv_rev, inv_inv]
    rw [hm]
  refine ⟨R, hone, hsymm, fun r hr ↦ ((hR r).mp hr).2, a⁻¹, hdeg.trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hbD, hab⟩ := mem_filter.mp hb
  exact mem_inter.mpr ⟨mem_smul_finset.mpr ⟨a * b, hab,
    by simp [smul_eq_mul, ← mul_assoc]⟩, hbD⟩

-- A popular factor supplies many pairs in the two smaller product sets for each output.
private lemma popular_quotient_growth (D R T : Finset G) (t : ℝ)
    (hR : ∀ r ∈ R, t ≤ fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) r) :
    t * ((T * R * D⁻¹).card : ℝ) ≤ ((T * D⁻¹).card : ℝ) * (D / D).card := by
  rw [div_eq_mul_inv, ← Nat.cast_mul, ← card_product]
  apply card_mul_le_of_fibers _ (fun p ↦ p.1 * p.2)
  intro z hz
  obtain ⟨ar, har, c, hc, rfl⟩ := mem_mul.mp hz
  obtain ⟨a, ha, r, hr, rfl⟩ := mem_mul.mp har
  refine (hR r hr).trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun p : G × G ↦ (a * p.1, p.2 * c)) ?_ ?_))
  · intro p hp
    obtain ⟨hpD, hpr⟩ := mem_filter.mp hp
    obtain ⟨hpu, hpv⟩ := mem_product.mp hpD
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul ha hpu, mul_mem_mul hpv hc⟩,
      by simp only [mul_assoc, ← mul_assoc p.1, hpr]⟩
  · intro p _ q _ h
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_right_cancel (congrArg Prod.snd h))

private lemma popular_quotient_powers (D R : Finset G) (M : ℝ) (hM : 0 < M)
    (hD : D.Nonempty) (hquot : ((D / D).card : ℝ) ≤ M * D.card)
    (hR : ∀ r ∈ R, (D.card : ℝ) / (2 * M) ≤ fiberCard (D⁻¹ ×ˢ D) (fun p ↦ p.1 * p.2) r) :
    ∀ j : ℕ, ((R ^ j).card : ℝ) ≤ (2 * M ^ 2) ^ j * D.card := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hstep (T : Finset G) :
      ((T * R * D⁻¹).card : ℝ) ≤ (2 * M ^ 2) * (T * D⁻¹).card := by
    have hh := (popular_quotient_growth D R T _ hR).trans
      (mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div] at hh
    have hh' := (div_le_iff₀ (by positivity : 0 < 2 * M)).mp hh
    apply le_of_mul_le_mul_left _ hn
    convert hh' using 1
    ring
  have hpower (j : ℕ) : ((R ^ j * D⁻¹).card : ℝ) ≤ (2 * M ^ 2) ^ j * D.card := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ R, pow_succ' (2 * M ^ 2), mul_assoc (2 * M ^ 2)]
        exact (hstep (R ^ j)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  intro j
  exact (Nat.cast_le.mpr (card_le_card_mul_right hD.inv)).trans (hpower j)

private lemma approximate_cover (A : Finset G) (L : ℝ) (hL : 2 ≤ L) (hA : A.Nonempty)
    (hE : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A) :
    ∃ H : Finset G, H⁻¹ = H ∧
      (∃ X : Finset G, X⁻¹ = X ∧ X ⊆ H * H ∧ (X.card : ℝ) ≤ L ^ 238 ∧ H * H ⊆ X * H) ∧
      (H.card : ℝ) ≤ L ^ 86 * A.card ∧
      ∃ g : G, (A.card : ℝ) / L ^ 24 ≤ (((g • H) ∩ A).card : ℝ) := by
  have hL₀ : 0 < L := by linarith
  obtain ⟨D, hDA, hDcard, hquot⟩ := extraction A L hL₀ hA hE
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hD : D.Nonempty := by
    have hp := (div_pos hn (by positivity : 0 < 2 * L)).trans_le hDcard
    exact card_pos.mp (by exact_mod_cast hp)
  have hAD : (A.card : ℝ) ≤ 2 * L * D.card := by
    simpa only [mul_comm (2 * L)] using (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hDcard
  have hlocal : ((D / D).card : ℝ) ≤ L ^ 21 * D.card := by
    calc
      _ ≤ 1024 * L ^ 9 * A.card := hquot
      _ ≤ 1024 * L ^ 9 * (2 * L * D.card) := by gcongr
      _ = (2048 * L ^ 10) * D.card := by ring
      _ ≤ (L ^ 11 * L ^ 10) * D.card := by
        gcongr
        exact (by norm_num : (2048 : ℝ) = 2 ^ 11).le.trans (pow_le_pow_left₀ (by norm_num) hL _)
      _ = _ := by rw [← pow_add]
  obtain ⟨R, hRone, hRs, hRpop, g, hg⟩ :=
    popular_right_quotients D (L ^ 21) (by positivity) hD hlocal
  have hpow (j : ℕ) : ((R ^ j).card : ℝ) ≤ L ^ (43 * j) * D.card := by
    have hbase : 2 * (L ^ 21) ^ 2 ≤ L ^ 43 := by
      calc
        _ ≤ L * (L ^ 21) ^ 2 := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (2 * (L ^ 21) ^ 2) ^ j * D.card :=
        popular_quotient_powers D R _ (by positivity) hD hlocal hRpop j
      _ ≤ (L ^ 43) ^ j * D.card := by gcongr
      _ = _ := by rw [pow_mul]
  have hRcard : (D.card : ℝ) ≤ L ^ 22 * R.card := by
    have hi : ((((g • R) ∩ D).card : ℕ) : ℝ) ≤ R.card := by
      exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
        (card_smul_finset_le (a := g) (s := R)))
    have h := (div_le_iff₀ (by positivity : 0 < 2 * L ^ 21)).mp (hg.trans hi)
    calc
      _ ≤ (R.card : ℝ) * (2 * L ^ 21) := h
      _ ≤ (R.card : ℝ) * (L * L ^ 21) := by gcongr
      _ = _ := by ring
  have hfive : (((R ^ 4 * R).card : ℕ) : ℝ) ≤ L ^ 237 * R.card := by
    rw [← pow_succ]
    calc
      _ ≤ L ^ 215 * D.card := hpow 5
      _ ≤ L ^ 215 * (L ^ 22 * R.card) := by gcongr
      _ = _ := by ring
  obtain ⟨F, hF, hFcard, hcov⟩ := ruzsa_covering_mul ⟨1, hRone⟩ hfive
  let H := R ^ 2
  have hHs : H⁻¹ = H := by simp [H, ← inv_pow, hRs]
  have hHH : H * H = R ^ 4 := by
    change R ^ 2 * R ^ 2 = R ^ 4
    rw [← pow_add]
  let X := F ∪ F⁻¹
  have hXs : X⁻¹ = X := by
    ext a
    simp [X, mem_inv', or_comm]
  have hXcard : (X.card : ℝ) ≤ L ^ 238 := by
    calc
      _ ≤ (F.card : ℝ) + F⁻¹.card := by exact_mod_cast card_union_le F F⁻¹
      _ = 2 * F.card := by rw [card_inv]; ring
      _ ≤ 2 * L ^ 237 := by gcongr
      _ ≤ L * L ^ 237 := by gcongr
      _ = _ := by ring
  have hX : X ⊆ H * H := by
    change F ∪ F⁻¹ ⊆ H * H
    rw [hHH]
    refine union_subset hF ?_
    simpa [← inv_pow, hRs] using inv_subset_inv hF
  refine ⟨H, hHs, ⟨X, hXs, hX, hXcard, ?_⟩, ?_, g, ?_⟩
  · rw [hHH]
    have hh : R / R = H := by
      change R / R = R ^ 2
      rw [div_eq_mul_inv, hRs, sq]
    rw [hh] at hcov
    exact hcov.trans (mul_subset_mul subset_union_left (Subset.rfl))
  · exact (hpow 2).trans (by gcongr)
  · have hrH : R ⊆ H := by
      simpa only [pow_one] using pow_subset_pow_right hRone (by decide : 1 ≤ (2 : ℕ))
    have hmeet : (D.card : ℝ) / (2 * L ^ 21) ≤ (((g • H) ∩ A).card : ℝ) :=
      hg.trans (Nat.cast_le.mpr (card_le_card (inter_subset_inter
        (smul_finset_subset_smul_finset hrH) hDA)))
    refine le_trans ?_ hmeet
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (A.card : ℝ) * (2 * L ^ 21) := rfl
      _ ≤ (2 * L * D.card) * (2 * L ^ 21) := by gcongr
      _ = (D.card : ℝ) * (4 * L ^ 22) := by ring
      _ ≤ (D.card : ℝ) * (L ^ 2 * L ^ 22) := by
        gcongr
        exact (by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_left₀ (by norm_num) hL _)
      _ = _ := by rw [← pow_add]

end

/-- **Non-commutative Balog–Szemerédi–Gowers theorem.** There exist absolute constants
$C_1, C_2 > 0$ such that the following holds. Let $G$ be a group, $A \subseteq G$ a finite
nonempty set, and $K \ge 1$ a real number whose multiplicative energy satisfies
$E_\times(A) \ge |A|^3 / K$, where $E_\times(A)$ is the number of quadruples
$(a_1, a_2, a_3, a_4) \in A^4$ with $a_1 a_2 = a_3 a_4$. Then there is a finite symmetric
set $H \subseteq G$ with $H^{-1} = H$ and a finite symmetric set $X \subseteq H \cdot H$
such that $X^{-1} = X$, $|X| \le C_1 K^{C_1}$, and $H \cdot H \subseteq X \cdot H$.
Moreover, $|H| \le C_2 K^{C_2} |A|$ and some left translate $gH$ meets $A$ in at least
$|A| / (C_2 K^{C_2})$ elements.

The constants are taken in `ℕ`. The energy is `Finset.mulEnergy`, which counts
$a_1 a_3 = a_2 a_4$; this equals the displayed count by swapping the middle coordinates.

Source: T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5)
(2008), 547–594, Theorem 5.4(iv) and Definition 3.8,
https://doi.org/10.1007/s00493-008-2271-7. -/
public theorem noncommutativeBalogSzemerediGowers :
    ∃ C1 C2 : ℕ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ) →
        ∃ H : Finset G,
          H⁻¹ = H ∧
          (∃ X : Finset G,
            X⁻¹ = X ∧
            X ⊆ H * H ∧
            (X.card : ℝ) ≤ (C1 : ℝ) * K ^ C1 ∧
            H * H ⊆ X * H) ∧
          (H.card : ℝ) ≤ (C2 : ℝ) * K ^ C2 * (A.card : ℝ) ∧
          (∃ g : G, (A.card : ℝ) / ((C2 : ℝ) * K ^ C2) ≤ (((g • H) ∩ A).card : ℝ))
    := by
  let C : ℕ := 2 ^ 238
  have hC : 0 < C := by positivity
  refine ⟨C, C, hC, hC, ?_⟩
  intro G _ _ A K hA hK hE
  let L := 2 * K
  have hL : 2 ≤ L := by dsimp [L]; linarith
  have hL₁ : 1 ≤ L := by linarith
  have he : 2 * (A.card : ℝ) ^ 3 / L ≤ A.mulEnergy A := by
    convert hE using 1
    dsimp [L]
    ring
  have hbound : L ^ 238 ≤ (C : ℝ) * K ^ C := by
    have hlarge : 238 ≤ C := by norm_num [C]
    calc
      _ = (C : ℝ) * K ^ 238 := by simp only [L, C, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hlarge) (Nat.cast_nonneg _)
  obtain ⟨H, hH, ⟨X, hX, hsub, hcard, hcov⟩, hsize, g, hg⟩ :=
    approximate_cover A L hL hA he
  refine ⟨H, hH, ⟨X, hX, hsub, hcard.trans hbound, hcov⟩, ?_, g, ?_⟩
  · exact hsize.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hL₁ (by decide : 86 ≤ 238)).trans hbound) (Nat.cast_nonneg _))
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity : 0 < L ^ 24)
      ((pow_le_pow_right₀ hL₁ (by decide : 24 ≤ 238)).trans hbound)).trans hg

end WantedExt.GraphTheory.NoncommutativeBalogSzemerediGowers
