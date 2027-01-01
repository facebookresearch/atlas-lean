/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Single

/-!
# Auxiliary bounds for squared discrepancies of zero counts
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

private lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (r : ℕ) :
    a ^ r - b ^ r ≤ r * (a - b) * a ^ (r - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h := (Commute.all a b).geom_sum₂_mul r
  rw [← h]
  have hsum : ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i) ≤ r * a ^ (r - 1) := by
    calc ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i) ≤ ∑ i ∈ Finset.range r, a ^ (r - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ r - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          calc a ^ i * b ^ (r - 1 - i) ≤ a ^ i * a ^ (r - 1 - i) := by
                have : 0 ≤ a := hb.trans hab
                gcongr
            _ = a ^ (r - 1) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      _ = r * a ^ (r - 1) := by simp
  nlinarith [sub_nonneg.mpr hab]

/-- The Gram determinant of two integer points is nonnegative. -/
lemma gram_nonneg (x y : Fin (n + 1) → ℤ) : 0 ≤ gram x y := by
  exact sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (x i : ℝ)) (fun i => (y i : ℝ)))

/-- The Gram determinant of two integer points is at most the product of their squared lengths. -/
lemma gram_le (x y : Fin (n + 1) → ℤ) :
    gram x y ≤ (∑ i, (x i : ℝ) ^ 2) * (∑ i, (y i : ℝ) ^ 2) := by
  unfold gram; nlinarith [sq_nonneg (∑ i, (x i : ℝ) * y i)]

private lemma minors_zero_of_gram {x y : Fin (n + 1) → ℤ} (h : gram x y = 0) (i j : Fin (n + 1)) :
    x i * y j - x j * y i = 0 := by
  have hl := lagrange (fun _ : Fin (n + 1) => (1 : ℝ)) (fun i => (x i : ℝ)) (fun i => (y i : ℝ))
  simp only [one_mul] at hl
  have hg : gram x y = (∑ i, ∑ j, ((x i : ℝ) * y j - x j * y i) ^ 2) / 2 := by
    rw [← hl]; rfl
  rw [h] at hg
  have hsum : ∑ i, ∑ j, ((x i : ℝ) * y j - x j * y i) ^ 2 = 0 := by linarith
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, ((x i : ℝ) * y j - x j * y i) ^ 2 :=
    fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h1 j (Finset.mem_univ j)
  have : ((x i : ℝ) * y j - x j * y i) = 0 := by nlinarith [sq_nonneg ((x i : ℝ) * y j - x j * y i)]
  exact_mod_cast this

/-- Primitive points with vanishing Gram determinant are equal up to sign. -/
lemma eq_or_eq_neg_of_gram {x y : Fin (n + 1) → ℤ} (hx : IsPrim n x) (hy : IsPrim n y)
    (h : gram x y = 0) : y = x ∨ y = -x := by
  have hy0 := prim_ne n hy
  have hx0 := prim_ne n hx
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by by_contra h'; push Not at h'; exact hy0 (funext h')
  have hm := minors_zero_of_gram h
  have hxy : ∀ i, (x i : ℝ) = (x k / y k : ℝ) * y i := by
    intro i
    have := hm k i
    have hk' : (y k : ℝ) ≠ 0 := by exact_mod_cast hk
    have e : (x k : ℝ) * y i = x i * y k := by exact_mod_cast (sub_eq_zero.mp this)
    field_simp; linarith
  obtain ⟨c, hc⟩ := int_multiple hy hxy
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by by_contra h'; push Not at h'; exact hx0 (funext h')
  have hyx : ∀ i, (y i : ℝ) = (y l / x l : ℝ) * x i := by
    intro i
    have := hm l i
    have hl' : (x l : ℝ) ≠ 0 := by exact_mod_cast hl
    have e : (x l : ℝ) * y i = x i * y l := by exact_mod_cast (sub_eq_zero.mp this)
    field_simp; linarith
  obtain ⟨c', hc'⟩ := int_multiple hx hyx
  have hcc : c * c' = 1 := by
    have h1 : x l = c * (c' * x l) := by rw [← hc' l, ← hc l]
    have : x l * (c * c' - 1) = 0 := by linarith [h1]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hl
    · linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hcc with h1 | h1
  · left; funext i; rw [hc' i]; have : c' = 1 := by rw [h1] at hcc; linarith
    rw [this, one_mul]
  · right; funext i; rw [hc' i]; have : c' = -1 := by rw [h1] at hcc; linarith
    rw [this]; simp

private lemma norm_nu_sq_le (x : Fin (n + 1) → ℤ) :
    ‖toE (nu (d := d) x)‖ ^ 2 ≤ (∑ i, (x i : ℝ) ^ 2) ^ d := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← sum_mult]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [toE_apply, Real.norm_eq_abs, sq_abs, nu]
  push_cast
  rw [← Finset.prod_pow]
  have : (1 : ℝ) ≤ mult m := by exact_mod_cast mult_pos m
  calc ∏ i, ((x i : ℝ) ^ (m.1 i)) ^ 2 = 1 * ∏ i, ((x i : ℝ) ^ 2) ^ (m.1 i) := by
        rw [one_mul]; refine Finset.prod_congr rfl fun i _ => by ring
    _ ≤ (mult m : ℝ) * ∏ i, ((x i : ℝ) ^ 2) ^ (m.1 i) := by
        gcongr

/-- The `2d`th power of the length of an integer point is at most `d!` times the squared norm of its
degree-`d` monomial vector. -/
lemma norm_nu_sq_ge (x : Fin (n + 1) → ℤ) :
    (∑ i, (x i : ℝ) ^ 2) ^ d ≤ (Nat.factorial d : ℝ) * ‖toE (nu (d := d) x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← sum_mult, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [toE_apply, Real.norm_eq_abs, sq_abs, nu]
  push_cast
  rw [← Finset.prod_pow]
  have : (mult m : ℝ) ≤ Nat.factorial d := by exact_mod_cast mult_le m
  calc (mult m : ℝ) * ∏ i, ((x i : ℝ) ^ 2) ^ (m.1 i) ≤
      (Nat.factorial d : ℝ) * ∏ i, ((x i : ℝ) ^ 2) ^ (m.1 i) := by
        gcongr
    _ = _ := by congr 1; refine Finset.prod_congr rfl fun i _ => by ring

private lemma mem_win {M : ℕ} {T : ℝ} {t : ℤ} (h : t ∈ win M T) : (M : ℤ) ∣ t ∧ |(t : ℝ)| ≤ T := by
  simp only [win, Finset.mem_filter, Finset.mem_Icc] at h
  refine ⟨h.2, ?_⟩
  rw [abs_le]
  constructor
  · have := h.1.1; have : (-(⌊T⌋ : ℝ)) ≤ t := by exact_mod_cast this
    linarith [Int.floor_le T]
  · have := h.1.2; have : (t : ℝ) ≤ ⌊T⌋ := by exact_mod_cast this
    linarith [Int.floor_le T]

/-- For `T ≥ 0`, the window `win M T` contains zero for every natural `M`. -/
lemma zero_mem_win (M : ℕ) {T : ℝ} (hT : 0 ≤ T) : (0 : ℤ) ∈ win M T := by
  simp only [win, Finset.mem_filter, Finset.mem_Icc, dvd_zero, and_true]
  have := Int.floor_nonneg.mpr hT
  omega

/-- For `d ≥ 2`, `K ≥ 0` and two nonzero `K`-balanced points with positive Gram determinant, bound
the pair term for `A > 0`, `T ≥ 0` and `4ρ ≤ A`. A second bound applies when `vgcd ∣ M` and
`4(ρ + T(‖dual1‖ + ‖dual2‖)) ≤ A`. -/
theorem pair_term_bound (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : 0 < gram x y) {K : ℝ} (hK : 0 ≤ K) (hbx : Bal n K x) (hby : Bal n K y) :
    let a := toE (nu (d := d) x)
    let b := toE (nu (d := d) y)
    let r := Fintype.card (Mon d n) - 2
    let ρ : ℝ := (r : ℝ) * ((n + 1) ^ 2 * (K * K))
    let Δ : ℝ := |(vgcd (d := d) x y : ℝ)|
    (∀ (A : ℝ) (M : ℕ) (T : ℝ), 0 < A → 0 ≤ T → 4 * ρ ≤ A →
      pairTerm (forms d n A) (win M T) x y ≤
        64 * 9 ^ r * (forms d n A).card * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 / A ^ 2) ∧
    (∀ (A : ℝ) (M : ℕ) (T : ℝ), 0 < A → 0 ≤ T → vgcd (d := d) x y ∣ M →
      4 * (ρ + T * (‖dual1 a b‖ + ‖dual2 a b‖)) ≤ A →
      pairTerm (forms d n A) (win M T) x y ≤
        512 * r * 5 ^ (r - 1) * (forms d n A).card * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 *
          (ρ + T * (‖dual1 a b‖ + ‖dual2 a b‖)) / A ^ 3) := by
  intro a b r ρ Δ
  have hgram : gram x y ≠ 0 := hg.ne'
  obtain ⟨κ, hκ, hmax, hfl, havg⟩ := pair_bound hd hx hy hgram hK hbx hby
  have hv := vgcd_ne_zero (d := d) (by omega) hy hgram
  have hG : G2 a b ≠ 0 := G2_ne_zero_of_surjective (vals_surjective hv)
  have hΔ : 0 < Δ := abs_pos.mpr (by exact_mod_cast hv)
  have hw1 : 0 < ‖dual1 a b‖ := norm_pos_iff.mpr fun h => by
    have := inner_dual1_a hG; rw [h, inner_zero_left] at this; exact zero_ne_one this
  have hw2 : 0 < ‖dual2 a b‖ := norm_pos_iff.mpr fun h => by
    have := inner_dual2_b hG; rw [h, inner_zero_left] at this; exact zero_ne_one this
  have hρ0 : 0 ≤ ρ := by positivity
  -- the bound on `κ`
  have hκle : ∀ A : ℝ, 0 < A → 4 * ρ ≤ A →
      κ ≤ (forms d n A).card * 16 * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 /
        (A ^ 2 * (A / 4) ^ r) := by
    intro A hA hA4
    have h := havg A hA (by linarith)
    have hpos : 0 < (A / 2 - ρ) ^ r *
        ((A / (4 * ‖dual1 a b‖ * Δ)) * (A / (4 * ‖dual2 a b‖ * Δ))) := by
      have : 0 < A / 2 - ρ := by linarith
      positivity
    have h2 : κ ≤ (forms d n A).card /
        ((A / 2 - ρ) ^ r * ((A / (4 * ‖dual1 a b‖ * Δ)) * (A / (4 * ‖dual2 a b‖ * Δ)))) := by
      rw [le_div_iff₀ hpos, ← mul_assoc]; exact h
    have h3 : A / 4 ≤ A / 2 - ρ := by linarith
    calc κ ≤ (forms d n A).card /
          ((A / 2 - ρ) ^ r * ((A / (4 * ‖dual1 a b‖ * Δ)) * (A / (4 * ‖dual2 a b‖ * Δ)))) := h2
      _ = (forms d n A).card * 16 * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 /
          (A ^ 2 * (A / 2 - ρ) ^ r) := by field_simp; ring
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          gcongr
  refine ⟨fun A M T hA hT hA4 => ?_, fun A M T hA hT hdiv hA4 => ?_⟩
  · have h0 := zero_mem_win M hT
    have hc : ∀ s ∈ win M T, ∀ t ∈ win M T, cnt (forms d n A) x y s t ≤ κ * (2 * A + ρ) ^ r :=
      fun s _ t _ => hmax A hA s t
    have h1 := pairTerm_le (forms d n A) h0 x y hc
    have hk := hκle A hA hA4
    calc pairTerm (forms d n A) (win M T) x y ≤ 4 * (κ * (2 * A + ρ) ^ r) := h1
      _ ≤ 4 * ((forms d n A).card * 16 * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 /
            (A ^ 2 * (A / 4) ^ r) * (9 * A / 4) ^ r) := by
          gcongr
          linarith
      _ = 64 * 9 ^ r * (forms d n A).card * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 / A ^ 2 := by
          rw [div_pow, div_pow, mul_pow]; field_simp; ring
  · have h0 := zero_mem_win M hT
    set δu := T * (‖dual1 a b‖ + ‖dual2 a b‖)
    have hδ0 : 0 ≤ δu := by positivity
    have hc : ∀ s ∈ win M T, ∀ t ∈ win M T, |cnt (forms d n A) x y s t - cnt (forms d n A) x y 0 0|
        ≤ κ * ((A + ρ + δu) ^ r - (A - ρ - δu) ^ r) := by
      intro s hs t ht
      obtain ⟨hMs, hsT⟩ := mem_win hs
      obtain ⟨hMt, htT⟩ := mem_win ht
      have hu : ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖ ≤ δu := by
        calc ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖ ≤
            |(s : ℝ)| * ‖dual1 a b‖ + |(t : ℝ)| * ‖dual2 a b‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ T * ‖dual1 a b‖ + T * ‖dual2 a b‖ := by gcongr
          _ = δu := by ring
      have hfl' := hfl A hA s t (hdiv.trans hMs) (hdiv.trans hMt) (by linarith)
      refine hfl'.trans (mul_le_mul_of_nonneg_left ?_ hκ)
      have hu0 := norm_nonneg ((s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b)
      have e1 : (A + ρ + ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖) ^ r ≤ (A + ρ + δu) ^ r :=
        pow_le_pow_left₀ (by positivity) (by linarith) r
      have e2 : (A - ρ - δu) ^ r ≤ (A - ρ - ‖(s : ℝ) • dual1 a b + (t : ℝ) • dual2 a b‖) ^ r :=
        pow_le_pow_left₀ (by linarith) (by linarith) r
      linarith
    have h1 := pairTerm_le_of_full (forms d n A) h0 x y hc
    have hk := hκle A hA (by linarith)
    have hmv := pow_sub_pow_le_mul (a := A + ρ + δu) (b := A - ρ - δu) (by linarith) (by linarith) r
    have hb : (A + ρ + δu) ^ (r - 1) ≤ (5 * A / 4) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc pairTerm (forms d n A) (win M T) x y
        ≤ 4 * (κ * ((A + ρ + δu) ^ r - (A - ρ - δu) ^ r)) := h1
      _ ≤ 4 * (κ * (r * (2 * (ρ + δu)) * (5 * A / 4) ^ (r - 1))) := by
          gcongr
          calc (A + ρ + δu) ^ r - (A - ρ - δu) ^ r ≤
              r * ((A + ρ + δu) - (A - ρ - δu)) * (A + ρ + δu) ^ (r - 1) := hmv
            _ = r * (2 * (ρ + δu)) * (A + ρ + δu) ^ (r - 1) := by ring
            _ ≤ r * (2 * (ρ + δu)) * (5 * A / 4) ^ (r - 1) := by gcongr
      _ ≤ 4 * ((forms d n A).card * 16 * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 /
            (A ^ 2 * (A / 4) ^ r) * (r * (2 * (ρ + δu)) * (5 * A / 4) ^ (r - 1))) := by
          gcongr
      _ ≤ 512 * r * 5 ^ (r - 1) * (forms d n A).card * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 *
            (ρ + δu) / A ^ 3 := by
          rcases Nat.eq_zero_or_pos r with hr | hr
          · rw [hr]; simp
          · have e : (A / 4) ^ r = (A / 4) * (A / 4) ^ (r - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hr]
            rw [e, div_pow, div_pow]
            field_simp
            ring_nf
            nlinarith [show (0 : ℝ) ≤ (forms d n A).card * (‖dual1 a b‖ * ‖dual2 a b‖) * Δ ^ 2 *
              (ρ + δu) * A ^ (r - 1) * 5 ^ (r - 1) * r by positivity]

/-- For `d ≥ 2`, `B > 0`, `|x|, |y| ≥ B/2` and `gram x y > 0`, an upper bound on the product of the
two dual norms. -/
theorem dual_prod_le (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} {B : ℝ} (hB : 0 < B)
    (hP : B ^ 2 / 4 ≤ ∑ i, (x i : ℝ) ^ 2) (hQ : B ^ 2 / 4 ≤ ∑ i, (y i : ℝ) ^ 2)
    (hg : 0 < gram x y) :
    ‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ *
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤
        (Nat.factorial d : ℝ) ^ 2 / ((B ^ 2 / 4) ^ (d - 2) * gram x y) := by
  set a := toE (nu (d := d) x)
  set b := toE (nu (d := d) y)
  set P := ∑ i, (x i : ℝ) ^ 2
  set Q := ∑ i, (y i : ℝ) ^ 2
  set f := (Nat.factorial d : ℝ)
  have hf : 0 < f := by positivity
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hGge := G2_nu_ge (d := d) (by omega) x y
  have hG0 : 0 < G2 a b := by
    have : 0 < P ^ (d - 1) * Q ^ (d - 1) * gram x y := by positivity
    have := this.trans_le hGge
    exact pos_of_mul_pos_right this (by positivity)
  have hG : G2 a b ≠ 0 := hG0.ne'
  have ha := norm_nu_sq_le (d := d) x
  have hb := norm_nu_sq_le (d := d) y
  have h1 := norm_dual1_sq hG
  have h2 := norm_dual2_sq hG
  -- square both sides
  have hsq : (‖dual1 a b‖ * ‖dual2 a b‖) ^ 2 ≤
      (f ^ 2 / ((B ^ 2 / 4) ^ (d - 2) * gram x y)) ^ 2 := by
    rw [mul_pow, h1, h2]
    have hGge' : P ^ (d - 1) * Q ^ (d - 1) * gram x y / f ^ 2 ≤ G2 a b := by
      rw [div_le_iff₀ (by positivity)]; linarith
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show e + 2 - 1 = e + 1 by omega] at hGge' ⊢
    have hPB : (B ^ 2 / 4) ^ e ≤ P ^ e := pow_le_pow_left₀ (by positivity) hP e
    have hQB : (B ^ 2 / 4) ^ e ≤ Q ^ e := pow_le_pow_left₀ (by positivity) hQ e
    calc ‖b‖ ^ 2 / G2 a b * (‖a‖ ^ 2 / G2 a b) = ‖a‖ ^ 2 * ‖b‖ ^ 2 / G2 a b ^ 2 := by ring
      _ ≤ P ^ (e + 2) * Q ^ (e + 2) / (P ^ (e + 1) * Q ^ (e + 1) * gram x y / f ^ 2) ^ 2 := by
          gcongr
      _ = f ^ 4 / (P ^ e * Q ^ e * gram x y ^ 2) := by
          field_simp; ring
      _ ≤ f ^ 4 / ((B ^ 2 / 4) ^ e * (B ^ 2 / 4) ^ e * gram x y ^ 2) := by
          gcongr
      _ = (f ^ 2 / ((B ^ 2 / 4) ^ e * gram x y)) ^ 2 := by
          field_simp
  have hR : 0 ≤ f ^ 2 / ((B ^ 2 / 4) ^ (d - 2) * gram x y) := by positivity
  exact (pow_le_pow_iff_left₀ (by positivity) hR (by norm_num : 2 ≠ 0)).mp hsq

/-- For `d ≥ 2`, `B,θ > 0`, `|x|, |y| ≥ B/2` and `gram x y ≥ θ²|x|²|y|²`, each dual norm is at most
`d! / ((B/2)^d θ)`. -/
theorem dual_le_of_angle (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hP : B ^ 2 / 4 ≤ ∑ i, (x i : ℝ) ^ 2) (hQ : B ^ 2 / 4 ≤ ∑ i, (y i : ℝ) ^ 2)
    (hang : θ ^ 2 * ((∑ i, (x i : ℝ) ^ 2) * (∑ i, (y i : ℝ) ^ 2)) ≤ gram x y) :
    ‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤
        (Nat.factorial d : ℝ) / ((B / 2) ^ d * θ) ∧
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤
        (Nat.factorial d : ℝ) / ((B / 2) ^ d * θ) := by
  set a := toE (nu (d := d) x)
  set b := toE (nu (d := d) y)
  set P := ∑ i, (x i : ℝ) ^ 2
  set Q := ∑ i, (y i : ℝ) ^ 2
  set f := (Nat.factorial d : ℝ)
  have hf : 0 < f := by positivity
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hg : 0 < gram x y := lt_of_lt_of_le (by positivity) hang
  have hGge := G2_nu_ge (d := d) (by omega) x y
  have hG0 : 0 < G2 a b := by
    have : 0 < P ^ (d - 1) * Q ^ (d - 1) * gram x y := by positivity
    exact pos_of_mul_pos_right (this.trans_le hGge) (by positivity)
  have hG : G2 a b ≠ 0 := hG0.ne'
  have hGl : P ^ (d - 1) * Q ^ (d - 1) * (θ ^ 2 * (P * Q)) / f ^ 2 ≤ G2 a b := by
    rw [div_le_iff₀ (by positivity)]
    calc P ^ (d - 1) * Q ^ (d - 1) * (θ ^ 2 * (P * Q)) ≤ P ^ (d - 1) * Q ^ (d - 1) * gram x y := by
          gcongr
      _ ≤ _ := by linarith
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hGl
  have hR : 0 ≤ f / ((B / 2) ^ (e + 1) * θ) := by positivity
  have hBP : ((B / 2) ^ (e + 1)) ^ 2 ≤ P ^ (e + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hP]) _
  have hBQ : ((B / 2) ^ (e + 1)) ^ 2 ≤ Q ^ (e + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hQ]) _
  have hGl' : θ ^ 2 * P ^ (e + 1) * Q ^ (e + 1) / f ^ 2 ≤ G2 a b := by
    refine le_trans (le_of_eq ?_) hGl; ring
  constructor
  · have hsq : ‖dual1 a b‖ ^ 2 ≤ (f / ((B / 2) ^ (e + 1) * θ)) ^ 2 := by
      rw [norm_dual1_sq hG]
      calc ‖b‖ ^ 2 / G2 a b ≤ Q ^ (e + 1) / (θ ^ 2 * P ^ (e + 1) * Q ^ (e + 1) / f ^ 2) := by
            gcongr
            exact norm_nu_sq_le y
        _ = f ^ 2 / (θ ^ 2 * P ^ (e + 1)) := by field_simp
        _ ≤ f ^ 2 / (θ ^ 2 * ((B / 2) ^ (e + 1)) ^ 2) := by gcongr
        _ = (f / ((B / 2) ^ (e + 1) * θ)) ^ 2 := by field_simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR (by norm_num : 2 ≠ 0)).mp hsq
  · have hsq : ‖dual2 a b‖ ^ 2 ≤ (f / ((B / 2) ^ (e + 1) * θ)) ^ 2 := by
      rw [norm_dual2_sq hG]
      calc ‖a‖ ^ 2 / G2 a b ≤ P ^ (e + 1) / (θ ^ 2 * P ^ (e + 1) * Q ^ (e + 1) / f ^ 2) := by
            gcongr
            exact norm_nu_sq_le x
        _ = f ^ 2 / (θ ^ 2 * Q ^ (e + 1)) := by field_simp
        _ ≤ f ^ 2 / (θ ^ 2 * ((B / 2) ^ (e + 1)) ^ 2) := by gcongr
        _ = (f / ((B / 2) ^ (e + 1) * θ)) ^ 2 := by field_simp
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR (by norm_num : 2 ≠ 0)).mp hsq

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
