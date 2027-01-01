/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Dual

/-!
# Bounds on the number of forms with prescribed values at two points
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

open Classical in
private lemma cnt_eq_zero_of_not_mem {A : ℝ} {x y : Fin (n + 1) → ℤ} {s t : ℤ}
    (h : (s, t) ∉ valLat (d := d) x y) : cnt (forms d n A) x y s t = 0 := by
  unfold cnt
  rw [Finset.filter_false_of_mem]
  · simp
  · intro a _ ha
    exact h (mem_valLat.mpr ⟨a, ha.1, ha.2⟩)

open Classical in
private lemma cnt_eq_zero_of_norm {A : ℝ} {x y : Fin (n + 1) → ℤ} (s t : ℤ)
    (hG : G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) ≠ 0)
    (h : A < ‖(s : ℝ) • dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y)) +
      (t : ℝ) • dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖) :
    cnt (forms d n A) x y s t = 0 := by
  unfold cnt
  rw [Finset.filter_false_of_mem]
  · simp
  · intro a ha hst
    have hA : lengthVec d n a ≤ A := by
      simpa [forms] using ha
    have hv : vals (d := d) x y (toE a) = ![(s : ℝ), (t : ℝ)] := by
      rw [vals_toE, hst.1, hst.2]
    have := norm_comb_le_of_vals x y hG (s : ℝ) (t : ℝ) (toE a) hv
    rw [norm_toE] at this
    linarith

open Classical in
/-- The fibres over distinct value pairs are disjoint, so their counts add up to at most the
number of forms. -/
private lemma sum_cnt_le (F : Finset (Vec d n)) (x y : Fin (n + 1) → ℤ) (P : Finset (ℤ × ℤ)) :
    ∑ p ∈ P, cnt F x y p.1 p.2 ≤ F.card := by
  unfold cnt
  have : ∑ p ∈ P, ((F.filter fun a => ev d n a x = p.1 ∧ ev d n a y = p.2).card : ℝ) =
      ((P.biUnion fun p => F.filter fun a => ev d n a x = p.1 ∧ ev d n a y = p.2).card : ℝ) := by
    rw [Finset.card_biUnion]
    · push_cast; rfl
    · intro p _ q _ hpq
      refine Finset.disjoint_left.mpr fun a ha hb => hpq ?_
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext (ha'.1.symm.trans hb'.1) (ha'.2.symm.trans hb'.2)
  rw [this]
  exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ => Finset.filter_subset _ _)

private lemma avg_bound (F : Finset (Vec d n)) (x y : Fin (n + 1) → ℤ) (Δ : ℤ) (hΔ : Δ ≠ 0)
    (m₁ m₂ : ℕ) (L : ℝ)
    (hL : ∀ i ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∀ j ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
      L ≤ cnt F x y (Δ * i) (Δ * j)) :
    L * ((2 * m₁ + 1) * (2 * m₂ + 1)) ≤ F.card := by
  set P := (Finset.Icc (-(m₁ : ℤ)) m₁ ×ˢ Finset.Icc (-(m₂ : ℤ)) m₂).image
    fun p : ℤ × ℤ => (Δ * p.1, Δ * p.2)
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (Δ * p.1, Δ * p.2))
      ↑(Finset.Icc (-(m₁ : ℤ)) m₁ ×ˢ Finset.Icc (-(m₂ : ℤ)) m₂) := by
    intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hΔ h.1) (mul_left_cancel₀ hΔ h.2)
  have hcard : (P.card : ℝ) = (2 * m₁ + 1) * (2 * m₂ + 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Int.card_Icc, Int.card_Icc]
    have e1 : ((m₁ : ℤ) + 1 - -(m₁ : ℤ)).toNat = 2 * m₁ + 1 := by omega
    have e2 : ((m₂ : ℤ) + 1 - -(m₂ : ℤ)).toNat = 2 * m₂ + 1 := by omega
    rw [e1, e2]; push_cast; ring
  rw [← hcard]
  calc L * P.card = ∑ _p ∈ P, L := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, cnt F x y p.1 p.2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_product] at hij
        exact hL i hij.1 j hij.2
    _ ≤ F.card := sum_cnt_le F x y P

/-- For `d ≥ 2` and two nonzero, non-proportional `K`-balanced points with `K ≥ 0`, there is a
uniform fibre bound for `A > 0`, a fluctuation bound when both values are divisible by `vgcd` and
the dual displacement plus `ρ` is strictly below `A`, and a bound on the common constant when
`2ρ < A`. -/
theorem pair_bound (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : gram x y ≠ 0) {K : ℝ} (hK : 0 ≤ K) (hbx : Bal n K x) (hby : Bal n K y) :
    let a := toE (nu (d := d) x)
    let b := toE (nu (d := d) y)
    let r := Fintype.card (Mon d n) - 2
    let ρ : ℝ := (r : ℝ) * ((n + 1) ^ 2 * (K * K))
    ∃ κ : ℝ, 0 ≤ κ ∧
      (∀ A : ℝ, 0 < A → ∀ s t : ℤ, cnt (forms d n A) x y s t ≤ κ * (2 * A + ρ) ^ r) ∧
      (∀ A : ℝ, 0 < A → ∀ s t : ℤ, vgcd (d := d) x y ∣ s → vgcd (d := d) x y ∣ t →
        ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖ + ρ < A →
        |cnt (forms d n A) x y s t - cnt (forms d n A) x y 0 0| ≤
          κ * ((A + ρ + ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖) ^ r -
            (A - ρ - ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖) ^ r)) ∧
      (∀ A : ℝ, 0 < A → 2 * ρ < A →
        κ * (A / 2 - ρ) ^ r * ((A / (4 * ‖dual1 a b‖ * |(vgcd (d := d) x y : ℝ)|)) *
          (A / (4 * ‖dual2 a b‖ * |(vgcd (d := d) x y : ℝ)|))) ≤ (forms d n A).card) := by
  intro a b r ρ
  obtain ⟨κ, hκ, hfib⟩ := pair_fibre hd hx hy hg hK hbx hby
  rw [show ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)) = ρ from rfl,
    show Fintype.card (Mon d n) - 2 = r from rfl] at hfib
  have hv := vgcd_ne_zero (d := d) (by omega) hy hg
  have hG : G2 a b ≠ 0 := G2_ne_zero_of_surjective (vals_surjective hv)
  have hρ : 0 ≤ ρ := by positivity
  refine ⟨κ, hκ, fun A hA s t => ?_, fun A hA s t hs ht hu => ?_, fun A hA hA2 => ?_⟩
  · by_cases hmem : (s, t) ∈ valLat (d := d) x y
    · obtain ⟨g, hgx, hgy⟩ := mem_valLat.mp hmem
      set u := (s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b
      by_cases hnorm : A < ‖u‖
      · rw [cnt_eq_zero_of_norm s t hG hnorm]; positivity
      · push Not at hnorm
        have hvu : vals (d := d) x y u = vals (d := d) x y (toE g) := by
          rw [vals_comb x y hG, vals_toE, hgx, hgy]
        have := (hfib A g u hvu hA).1
        rw [hgx, hgy] at this
        refine this.trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) r) hκ
    · rw [cnt_eq_zero_of_not_mem hmem]; positivity
  · obtain ⟨g, hgx, hgy⟩ := exists_preimage (d := d) hs ht
    set u := (s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b
    have hvu : vals (d := d) x y u = vals (d := d) x y (toE g) := by
      rw [vals_comb x y hG, vals_toE, hgx, hgy]
    have h1 := hfib A g u hvu hA
    rw [hgx, hgy] at h1
    have hz : toE (0 : Vec d n) = (0 : Sp d n) := by ext m; simp [toE]
    have h0 := hfib A 0 0 (by rw [hz]) hA
    have hev0 : ∀ z : Fin (n + 1) → ℤ, ev d n 0 z = 0 := fun z => by simp [ev]
    rw [hev0, hev0, norm_zero, add_zero, sub_zero] at h0
    have hlo := h1.2 (by linarith)
    have hlo0 := h0.2 (by linarith [norm_nonneg u])
    rw [abs_le]
    have m1 : (A - ρ - ‖u‖) ^ r ≤ (A - ρ) ^ r :=
      pow_le_pow_left₀ (by linarith) (by linarith [norm_nonneg u]) r
    have m2 : (A + ρ) ^ r ≤ (A + ρ + ‖u‖) ^ r :=
      pow_le_pow_left₀ (by linarith) (by linarith [norm_nonneg u]) r
    constructor
    · nlinarith [h0.1, mul_le_mul_of_nonneg_left m2 hκ]
    · nlinarith [h1.1, mul_le_mul_of_nonneg_left m1 hκ]
  · set Δ := vgcd (d := d) x y
    have hΔ : (0 : ℝ) < |(Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hv)
    have hw1 : 0 < ‖dual1 a b‖ := norm_pos_iff.mpr fun h => by
      have := inner_dual1_a hG; rw [h, inner_zero_left] at this; exact zero_ne_one this
    have hw2 : 0 < ‖dual2 a b‖ := norm_pos_iff.mpr fun h => by
      have := inner_dual2_b hG; rw [h, inner_zero_left] at this; exact zero_ne_one this
    set z₁ := A / (4 * ‖dual1 a b‖ * |(Δ : ℝ)|)
    set z₂ := A / (4 * ‖dual2 a b‖ * |(Δ : ℝ)|)
    have hz₁ : 0 ≤ z₁ := by positivity
    have hz₂ : 0 ≤ z₂ := by positivity
    set m₁ := ⌊z₁⌋₊
    set m₂ := ⌊z₂⌋₊
    have hL : ∀ i ∈ Finset.Icc (-(m₁ : ℤ)) m₁, ∀ j ∈ Finset.Icc (-(m₂ : ℤ)) m₂,
        κ * (A / 2 - ρ) ^ r ≤ cnt (forms d n A) x y (Δ * i) (Δ * j) := by
      intro i hi j hj
      obtain ⟨g, hgx, hgy⟩ := exists_preimage (d := d) (x := x) (y := y)
        (s := Δ * i) (t := Δ * j) (dvd_mul_right _ _) (dvd_mul_right _ _)
      set u := ((Δ * i : ℤ) : ℝ) • dual1 a b + ((Δ * j : ℤ) : ℝ) • dual2 a b
      have hvu : vals (d := d) x y u = vals (d := d) x y (toE g) := by
        rw [vals_comb x y hG, vals_toE, hgx, hgy]
      have hi' : |(i : ℝ)| ≤ m₁ := by
        rw [Finset.mem_Icc] at hi; rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      have hj' : |(j : ℝ)| ≤ m₂ := by
        rw [Finset.mem_Icc] at hj; rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      have hm₁ : (m₁ : ℝ) ≤ z₁ := Nat.floor_le hz₁
      have hm₂ : (m₂ : ℝ) ≤ z₂ := Nat.floor_le hz₂
      have hun : ‖u‖ ≤ A / 2 := by
        calc ‖u‖ ≤ ‖((Δ * i : ℤ) : ℝ) • dual1 a b‖ + ‖((Δ * j : ℤ) : ℝ) • dual2 a b‖ :=
              norm_add_le _ _
          _ = |(Δ : ℝ)| * |(i : ℝ)| * ‖dual1 a b‖ + |(Δ : ℝ)| * |(j : ℝ)| * ‖dual2 a b‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; push_cast
              rw [abs_mul, abs_mul]
          _ ≤ |(Δ : ℝ)| * z₁ * ‖dual1 a b‖ + |(Δ : ℝ)| * z₂ * ‖dual2 a b‖ := by
              gcongr
              · exact hi'.trans hm₁
              · exact hj'.trans hm₂
          _ = A / 2 := by
              simp only [z₁, z₂]; field_simp; ring
      have h1 := (hfib A g u hvu hA).2 (by linarith)
      rw [hgx, hgy] at h1
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) r) hκ
    have havg := avg_bound (forms d n A) x y Δ hv m₁ m₂ _ hL
    have e₁ : z₁ ≤ 2 * m₁ + 1 := by
      have := Nat.lt_floor_add_one z₁; linarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)]
    have e₂ : z₂ ≤ 2 * m₂ + 1 := by
      have := Nat.lt_floor_add_one z₂; linarith [(Nat.cast_nonneg m₂ : (0 : ℝ) ≤ m₂)]
    have hL0 : 0 ≤ κ * (A / 2 - ρ) ^ r := mul_nonneg hκ (pow_nonneg (by linarith) r)
    calc κ * (A / 2 - ρ) ^ r * (z₁ * z₂) ≤
        κ * (A / 2 - ρ) ^ r * ((2 * m₁ + 1) * (2 * m₂ + 1)) := by
          gcongr
      _ ≤ _ := havg


end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
