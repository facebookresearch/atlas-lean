/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Increasing chains of products of two large factors
-/

@[expose] public section

open Finset

namespace MathlibExt.NumberTheory.TotientChains

private def closeProducts (D T : ℕ) : Finset ℕ :=
  (((Icc 1 T) ×ˢ (Icc 1 (5 * T / D))).image fun x => x.1 * (x.1 + x.2)) ∪
  (((Icc 1 T) ×ˢ (Icc 1 (D ^ 2)) ×ˢ (Icc 1 (2 * D ^ 2)) ×ˢ (range (2 * D + 1))).image
    fun ⟨q,b,c,r⟩ => q * ((c * (q + b) + r - D) / b))

private theorem card_closeProducts {D T : ℕ} (hD : 2 ≤ D) (hT : D ^ 14 ≤ T) :
    D * (closeProducts D T).card ≤ 11 * (T * T) := by
  have ht : D ^ 6 ≤ T := (pow_le_pow_right₀ (by omega : 1 ≤ D) (by decide : 6 ≤ 14)).trans hT
  unfold closeProducts
  refine (Nat.mul_le_mul_left D ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))).trans ?_
  simp only [card_product, Nat.card_Icc, add_tsub_cancel_right, card_range]
  rw [mul_add]
  have h1 := Nat.div_mul_le_self (5 * T) D
  have h2 : D * (T * (5 * T / D)) ≤ 5 * (T * T) := by
    linarith [Nat.mul_le_mul_left T h1]
  have h3 : D * (T * (D ^ 2 * (2 * D ^ 2 * (2 * D + 1)))) ≤ 6 * (T * T) := by
    calc _ ≤ D * (T * (D ^ 2 * (2 * D ^ 2 * (3 * D)))) := by gcongr; omega
      _ = 6 * (T * D ^ 6) := by ring
      _ ≤ 6 * (T * T) := by gcongr
  linarith

private theorem close_mem {D T q p q' p' : ℕ} (hD : 2 ≤ D) (hq : D ≤ q)
    (hqqD : D ^ 2 ≤ q) (hT : q ≤ T)
    (hqq : q < q') (hqp : q' ≤ p') (h1 : q' * p' < q * p + D)
    (h2 : q * p < q' * p' + D) (h3 : q + p ≤ q' + p' + D) :
    q * p ∈ closeProducts D T := by
  have hpp : p' < p := by
    by_contra! h
    have := Nat.mul_le_mul (show q + 1 ≤ q' by omega) h
    nlinarith
  obtain ⟨b, hb, hq'⟩ : ∃ b : ℕ, 1 ≤ b ∧ q' = q + b := ⟨q' - q, by omega, by omega⟩
  obtain ⟨c, hc, hp'⟩ : ∃ c : ℕ, 1 ≤ c ∧ p = p' + c := ⟨p - p', by omega, by omega⟩
  subst q'
  subst p
  have hcb : c ≤ b + D := by omega
  rw [closeProducts, mem_union]
  by_cases hbD : b ≤ D ^ 2
  · right
    have hr1 : c * (q + b) ≤ (p' + c) * b + D := by nlinarith
    have hr2 : (p' + c) * b + D ≤ c * (q + b) + 2 * D := by nlinarith
    let r := (p' + c) * b + D - c * (q + b)
    have hr : r < 2 * D + 1 := by unfold r; omega
    have he : c * (q + b) + r - D = (p' + c) * b := by unfold r; omega
    apply mem_image.mpr
    refine ⟨(q,b,c,r), ?_, ?_⟩
    · simp only [mem_product, mem_Icc, mem_range]
      exact ⟨⟨by omega, hT⟩, ⟨hb, hbD⟩, ⟨hc, by nlinarith⟩, hr⟩
    · change q * ((c * (q + b) + r - D) / b) = _
      rw [he, Nat.mul_div_cancel _ (by omega : 0 < b)]
  · left
    have h4 : b * (p' - q) ≤ D * (q + 1) := by
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left q hcb
      apply Nat.sub_le_of_le_add
      nlinarith
    have h5 : D * (p' - q) ≤ 2 * q := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < D by omega)
      calc D * (D * (p' - q)) = D ^ 2 * (p' - q) := by ring
        _ ≤ b * (p' - q) := by gcongr; omega
        _ ≤ D * (q + 1) := h4
        _ ≤ D * (2 * q) := by gcongr; omega
    have h6 : D ^ 2 ≤ q := by omega
    have h7 : D * (p' + c - q) ≤ 5 * T := by
      have h8 : p' + c - q ≤ 2 * (p' - q) + D := by omega
      nlinarith [Nat.mul_le_mul_left D h8]
    apply mem_image.mpr
    refine ⟨(q, p' + c - q), ?_, ?_⟩
    · rw [mem_product, mem_Icc, mem_Icc]
      exact ⟨⟨by omega, hT⟩, by omega, (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr
        (by rw [mul_comm]; exact h7)⟩
    · simp only; congr 1; omega

private theorem close_or_eq {D T q p q' p' : ℕ} (hD : 2 ≤ D)
    (hq : D ≤ q) (hqqD : D ^ 2 ≤ q) (hqp : q ≤ p) (hT : q ≤ T) (hqq : q ≤ q') (hqp' : q' ≤ p')
    (h1 : q' * p' < q * p + D) (h2 : q * p < q' * p' + D)
    (h3 : (q - 1) * (p - 1) < (q' - 1) * (p' - 1) + D)
    (h4 : (q' - 1) * (p' - 1) < (q - 1) * (p - 1) + D)
    (ho : (q * p ≤ q' * p' ∧ (q - 1) * (p - 1) ≤ (q' - 1) * (p' - 1)) ∨
      (q' * p' ≤ q * p ∧ (q' - 1) * (p' - 1) ≤ (q - 1) * (p - 1)))
    (hx : q * p ∉ closeProducts D T) : q * p = q' * p' := by
  rcases hqq.eq_or_lt with rfl | hlt
  · rcases lt_trichotomy p p' with h | h | h
    · nlinarith [Nat.mul_le_mul_left q (show p + 1 ≤ p' by omega)]
    · rw [h]
    · nlinarith [Nat.mul_le_mul_left q (show p' + 1 ≤ p by omega)]
  exfalso
  apply hx
  apply close_mem hD hq hqqD hT hlt hqp' h1 h2
  have eqn (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) : (x-1)*(y-1)+x+y = x*y+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  have := eqn q p (by omega) (by omega)
  have he := eqn q' p' (by omega) (by omega)
  omega

private theorem bin_gap {s t D : ℕ} (hD : 0 < D) (he : s / D = t / D) : s < t + D := by
  have h := Nat.lt_div_mul_add (a := s) hD
  rw [he] at h
  exact lt_of_lt_of_le h (Nat.add_le_add_right (Nat.div_mul_le_self t D) _)

/-- For `D ≥ 2`, suppose `φ` is strictly increasing on `A` and every `n ∈ A` has
`n = a q p` for the same `a`, with `D^14 ≤ q ≤ p`, `q p ≤ X`, and
`φ(n) = φ(a)(q - 1)(p - 1)`. Then `D |A| ≤ 14 X`. -/
theorem card_product_chain {D X a : ℕ} (hD : 2 ≤ D) {A : Finset ℕ}
    (h : ∀ n ∈ A, ∃ q p : ℕ, D ^ 14 ≤ q ∧ q ≤ p ∧ q * p ≤ X ∧
      n = a * (q * p) ∧ n.totient = a.totient * ((q - 1) * (p - 1)))
    (hmono : StrictMonoOn Nat.totient (A : Set ℕ)) : D * A.card ≤ 14 * X := by
  classical
  choose! q p hp using h
  let x := fun n => q n * p n
  let y := fun n => (q n - 1) * (p n - 1)
  let T := X.sqrt
  have hq (n) (hn : n ∈ A) : D ≤ q n ∧ D ^ 2 ≤ q n ∧ q n ≤ T := by
    obtain ⟨h1,h2,h3,-⟩ := hp n hn
    have h4 := (pow_le_pow_right₀ (by omega : 1 ≤ D) (by decide : 2 ≤ 14)).trans h1
    exact ⟨by nlinarith, h4, Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ h2).trans h3)⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · simp
  have hT := (hp v hv).1.trans (hq v hv).2.2
  have hDX : D ≤ X := (hq v hv).1.trans ((hq v hv).2.2.trans (Nat.sqrt_le_self _))
  have hinj : Set.InjOn x A := fun n hn m hm he => by
    calc n = a * x n := (hp n hn).2.2.2.1
      _ = a * x m := by rw [he]
      _ = m := (hp m hm).2.2.2.1.symm
  have horder (n) (hn : n ∈ A) (m) (hm : m ∈ A) (hnm : n < m) :
      x n ≤ x m ∧ y n ≤ y m := by
    have h1 := hmono hn hm hnm
    rw [(hp n hn).2.2.2.1, (hp m hm).2.2.2.1] at hnm
    rw [(hp n hn).2.2.2.2, (hp m hm).2.2.2.2] at h1
    exact ⟨(Nat.lt_of_mul_lt_mul_left hnm).le, (Nat.lt_of_mul_lt_mul_left h1).le⟩
  let P := fun n => x n ∈ closeProducts D T
  have hbad : (A.filter P).card ≤ (closeProducts D T).card := by
    exact card_le_card_of_injOn x (fun _ hn => (mem_filter.mp hn).2)
      (hinj.mono (coe_subset.mpr (filter_subset _ _)))
  let f := fun n => (x n + y n) / D
  have heq (n) (hn : n ∈ A) (m) (hm : m ∈ A) (hQ : q n ≤ q m)
      (hP : ¬P n) (he : f n = f m) : n = m := by
    have h1 := bin_gap (by omega : 0 < D) (show (x n + y n)/D = (x m + y m)/D from he)
    have h2 := bin_gap (by omega : 0 < D) (show (x m + y m)/D = (x n + y n)/D from he.symm)
    have ho : (x n ≤ x m ∧ y n ≤ y m) ∨ (x m ≤ x n ∧ y m ≤ y n) := by
      rcases lt_trichotomy n m with h | rfl | h
      · exact Or.inl (horder n hn m hm h)
      · exact Or.inl ⟨le_rfl,le_rfl⟩
      · exact Or.inr (horder m hm n hn h)
    apply hinj hn hm
    exact close_or_eq hD (hq n hn).1 (hq n hn).2.1 (hp n hn).2.1 (hq n hn).2.2 hQ
      (hp m hm).2.1 (show x m < x n + D by omega) (show x n < x m + D by omega)
      (show y n < y m + D by omega) (show y m < y n + D by omega) ho hP
  have hgood : (A.filter (fun n => ¬P n)).card ≤ 2 * X / D + 1 := by
    rw [← card_range (2 * X / D + 1)]
    apply card_le_card_of_injOn f
    · intro n hn
      have hx : x n ≤ X := (hp n (mem_filter.mp hn).1).2.2.1
      have hy : y n ≤ x n := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x n + y n ≤ 2*X)))
    · intro n hn m hm he
      obtain ⟨hn,hpn⟩ := mem_filter.mp hn
      obtain ⟨hm,hpm⟩ := mem_filter.mp hm
      rcases le_total (q n) (q m) with h | h
      · exact heq n hn m hm h hpn he
      · exact (heq m hm n hn h hpm he.symm).symm
  have hbad' := (Nat.mul_le_mul_left D hbad).trans ((card_closeProducts hD hT).trans
    (Nat.mul_le_mul_left _ (Nat.sqrt_le X)))
  have hgood' := Nat.mul_le_mul_left D hgood
  rw [← card_filter_add_card_filter_not P, mul_add]
  linarith [Nat.div_mul_le_self (2*X) D]

end MathlibExt.NumberTheory.TotientChains
