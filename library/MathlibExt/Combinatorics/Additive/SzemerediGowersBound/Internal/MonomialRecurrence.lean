/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit

/-!
# Simultaneous recurrence of monomial phases

For integers `L ≥ 2` and `1 ≤ s ≤ L` and complex numbers `z i` of modulus `1`, with `i` in a finite
set `A`, some integer `q` with `1 ≤ q ≤ L ^ (2 ^ (16 s)) ^ |A|` brings every `z i ^ (q ^ s)` to
within `1 / L` of `1`. This is an auxiliary result for
`MathlibExt.Combinatorics.Additive.SzemerediGowersBound`.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

private noncomputable def Δ (h : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (n + h) * conj (f n)

-- After `d` finite differences with steps `h₁, …, h_d` the sequence is constant, with value
-- `z ^ (d! h₁ ⋯ h_d)`.
private def Leading : ℕ → (ℕ → ℂ) → ℂ → Prop
  | 0, f, z => ∀ n, f n = z
  | d + 1, f, z => ∀ h, Leading d (Δ h f) (z ^ ((d + 1) * h))

private def UnitSeq (f : ℕ → ℂ) : Prop := ∀ n, ‖f n‖ = 1

private lemma UnitSeq.diff {f : ℕ → ℂ} (hf : UnitSeq f) (h : ℕ) : UnitSeq (Δ h f) := by
  intro n
  simp [Δ, hf n, hf (n + h)]

private lemma unit_self {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]; norm_num

private lemma leading_mul {d : ℕ} {f g : ℕ → ℂ} {z w : ℂ} (hf : Leading d f z)
    (hg : Leading d g w) :
    Leading d (fun n => f n * g n) (z * w) := by
  induction d generalizing f g z w with
  | zero =>
    rw [Leading] at *
    intro n
    simp [hf n, hg n]
  | succ d ih =>
    rw [Leading] at *
    intro h
    have he : Δ h (fun n => f n * g n) = fun n => Δ h f n * Δ h g n := by
      funext n
      unfold Δ
      rw [map_mul]; ring
    rw [he, mul_pow]
    exact ih (hf _) (hg _)

private lemma leading_raise {d : ℕ} {f : ℕ → ℂ} {z : ℂ} (hf : Leading d f z) (hz : ‖z‖ = 1) :
    Leading (d + 1) f 1 := by
  induction d generalizing f z with
  | zero =>
    change ∀ n, f n = z at hf
    change ∀ h : ℕ, ∀ n, Δ h f n = (1 : ℂ) ^ (1 * h)
    intro h n
    simpa [Δ, hf] using unit_self hz
  | succ d ih =>
    rw [Leading] at hf ⊢
    intro h
    rw [one_pow]
    exact ih (hf h) (by simp [norm_pow, hz])

private lemma leading_one (d : ℕ) : Leading d (fun _ => 1) 1 := by
  induction d with
  | zero => exact fun n => rfl
  | succ d ih => exact leading_raise ih norm_one

private lemma leading_lower {i d : ℕ} (hid : i < d) {f : ℕ → ℂ} {z : ℂ} (hf : Leading i f z)
    (hz : ‖z‖ = 1) :
    Leading d f 1 := by
  induction d, hid using Nat.le_induction with
  | base => exact leading_raise hf hz
  | succ d _ ih => exact leading_raise ih norm_one

private lemma leading_monomial (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    Leading d (fun n => z ^ (n ^ d)) z := by
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    cases d with
    | zero => intro n; simp
    | succ d =>
      rw [Leading]
      intro h
      let c (i : ℕ) := h ^ (d + 1 - i) * (d + 1).choose i
      have hp (s : Finset ℕ) (hs : s ⊆ range d) :
        Leading d (fun n => ∏ i ∈ s, (z ^ c i) ^ (n ^ i)) 1 := by
        induction s using Finset.induction_on with
        | empty => simpa using leading_one d
        | @insert i s hi is =>
          have hi' := mem_range.mp (hs (mem_insert_self i s))
          have hw : ‖z ^ c i‖ = 1 := by simp [norm_pow, hz]
          have he := leading_mul (leading_lower hi' (ih i (by omega) hw) hw)
            (is ((subset_insert _ _).trans hs))
          simpa only [one_mul, prod_insert hi] using he
      have hw : ‖z ^ ((d + 1) * h)‖ = 1 := by simp [norm_pow, hz]
      have he := leading_mul (ih d (by omega) hw) (hp (range d) (Subset.refl _))
      rw [mul_one] at he
      refine (show Δ h (fun n => z ^ (n ^ (d + 1))) = _ from ?_) ▸ he
      funext n
      have hex : (n + h) ^ (d + 1) = (d + 1) * h * n ^ d + (∑ i ∈ range d, c i * n ^ i) +
        n ^ (d + 1) := by
        rw [add_pow, sum_range_succ, sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, mul_one, Nat.add_sub_cancel_left,
          pow_one, Nat.choose_succ_self_right]
        have hs : (∑ i ∈ range d, n ^ i * h ^ (d + 1 - i) * (d + 1).choose i) =
          (∑ i ∈ range d, c i * n ^ i) := by
          refine sum_congr rfl fun i _ => ?_
          unfold c; ring
        simp only [Nat.cast_id, hs]; ring
      simp only [Δ, hex, pow_add, Finset.prod_pow_eq_pow_sum, ← pow_mul]
      rw [mul_assoc _ _ (conj _), unit_self (by simp [norm_pow, hz]), mul_one]

private lemma shifted_sum {f : ℕ → ℂ} (hf : UnitSeq f) (h M : ℕ) :
    ‖(∑ n ∈ range M, f (n + h)) - ∑ n ∈ range M, f n‖ ≤ 2 * h := by
  have he : (∑ n ∈ range M, f (n + h)) - ∑ n ∈ range M, f n =
      (∑ n ∈ range h, f (M + n)) - ∑ n ∈ range h, f n := by
    have hs := sum_range_add f h M
    rw [Nat.add_comm h M, sum_range_add] at hs
    simp_rw [Nat.add_comm _ h]
    linear_combination -hs
  rw [he]
  apply (norm_sub_le _ _).trans
  have hh (g : ℕ → ℂ) (hg : UnitSeq g) : ‖∑ n ∈ range h, g n‖ ≤ (h : ℝ) := by
    apply (norm_sum_le _ _).trans
    unfold UnitSeq at hg
    simp [hg]
  rw [two_mul]
  exact add_le_add (hh _ (fun n => hf _)) (hh _ hf)

private lemma inner_swap (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp [Complex.mul_re, mul_comm]

private lemma shift_cross {f : ℕ → ℂ} (hf : UnitSeq f) {M H : ℕ} {R : ℝ}
    (hn : ∀ h : ℕ, 0 < h → h ≤ H → ‖∑ n ∈ range M, Δ h f n‖ ≤ R)
    (i j : ℕ) (hi : i ≤ H) (hj : j ≤ H) (he : i ≠ j) :
    (∑ n ∈ range M, (f (n + i) * conj (f (n + j))).re) ≤ R + 2 * H := by
  wlog hij : j < i generalizing i j
  · simp_rw [inner_swap (f (_ + i)) (f (_ + j))]
    exact this j i hj hi (by omega) (by omega)
  have hh := shifted_sum (hf.diff (i - j)) j M
  have hr : ‖∑ n ∈ range M, Δ (i - j) f (n + j)‖ ≤ R + 2 * H := by
    have hp := norm_le_insert' (∑ n ∈ range M, Δ (i - j) f (n + j)) (∑ n ∈ range M, Δ (i - j) f n)
    linarith [hn (i - j) (by omega) (by omega), show (j : ℝ) ≤ H by exact_mod_cast hj]
  apply le_trans _ ((Complex.re_le_norm _).trans hr)
  rw [Complex.re_sum]
  simp [Δ, add_assoc, Nat.add_sub_of_le hij.le]

private lemma norm_sum_sq_expand (f : ℕ → ℂ) (H : ℕ) :
    ‖∑ i ∈ range H, f i‖ ^ 2 = ∑ i ∈ range H, ∑ j ∈ range H, (f i * conj (f j)).re := by
  have hh := congrArg Complex.re (Complex.mul_conj' (∑ i ∈ range H, f i))
  rw [← Complex.ofReal_pow, Complex.ofReal_re, map_sum, sum_mul] at hh
  simpa only [mul_sum, Complex.re_sum] using hh.symm

private lemma vdc_bound {f : ℕ → ℂ} (hf : UnitSeq f) {M H : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hn : ∀ h : ℕ, 0 < h → h ≤ H → ‖∑ n ∈ range M, Δ h f n‖ ≤ R) :
    ‖∑ n ∈ range M, ∑ i ∈ range H, f (n + i)‖ ^ 2 ≤
      M * (H * ((M : ℝ) + H * (R + 2 * H))) := by
  let g (n : ℕ) := ∑ i ∈ range H, f (n + i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1 : ℝ)) (fun n => ‖g n‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hcs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold g
  simp_rw [norm_sum_sq_expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range H, ((M : ℝ) + H * (R + 2 * H)) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ range H, ((if i = j then (M : ℝ) else 0) + (R + 2 * H)) := by
          apply sum_le_sum
          intro j hj
          split
          next he =>
            subst j
            have h1 (n : ℕ) : (f (n + i) * conj (f (n + i))).re = 1 := by rw [unit_self (hf _)]; rfl
            simp only [h1, sum_const, card_range, nsmul_eq_mul, mul_one]
            exact le_add_of_nonneg_right (by positivity)
          next he =>
            rw [zero_add]
            exact shift_cross hf hn i j (mem_range.mp hi).le (mem_range.mp hj).le he
        _ = _ := by simp [sum_add_distrib, hi, mul_add]
    _ = _ := by simp [mul_add]

private lemma weyl_diff {f : ℕ → ℂ} (hf : UnitSeq f) {M H : ℕ} {B : ℝ}
    (hb : 1 ≤ B) (hh : 16 * B ^ 2 ≤ H) (hm : 64 * B ^ 2 * H ≤ M)
    (hc : (M : ℝ) / B ≤ ‖∑ n ∈ range M, f n‖) :
    ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ (M : ℝ) / (16 * B ^ 2) ≤ ‖∑ n ∈ range M, Δ h f n‖ := by
  have hb0 : 0 < B := by linarith
  have hh0 : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hh
  have hm0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hm
  have h1 : (H : ℝ) * ‖∑ n ∈ range M, f n‖ ≤
      ‖∑ n ∈ range M, ∑ i ∈ range H, f (n + i)‖ + H * (2 * (H : ℝ)) := by
    rw [sum_comm (s := range M) (t := range H)]
    have hd : ‖(∑ i ∈ range H, ∑ n ∈ range M, f (n + i)) - ∑ _i ∈ range H, ∑ n ∈ range M, f n‖ ≤
      H * (2 * (H : ℝ)) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range H, 2 * (H : ℝ) := sum_le_sum fun i hi => (shifted_sum hf i M).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hi).le) (by norm_num))
        _ = _ := by simp
    have h2 := (norm_le_insert _ _).trans (add_le_add le_rfl hd)
    simpa only [sum_const, card_range, nsmul_eq_mul, norm_mul, Complex.norm_natCast] using h2
  have h2 : (H : ℝ) * (M / (2 * B)) ≤ ‖∑ n ∈ range M, ∑ i ∈ range H, f (n + i)‖ := by
    have hd : 2 * (H : ℝ) ≤ M / (2 * B) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * B)]
      nlinarith [mul_le_mul_of_nonneg_right (show 4 * B ≤ 64 * B ^ 2 by nlinarith) hh0.le]
    have he : (M : ℝ) / B = M / (2 * B) + M / (2 * B) := by field_simp; ring
    rw [he] at hc
    linarith [mul_le_mul_of_nonneg_left hc hh0.le, mul_le_mul_of_nonneg_left hd hh0.le]
  by_contra! hn
  have h3 := vdc_bound hf (M := M) (H := H) (R := (M : ℝ) / (16 * B ^ 2)) (by positivity)
    (fun i hi hj => (hn i hi hj).le)
  have hbad := (pow_le_pow_left₀ (by positivity) h2 2).trans h3
  have h4 : (M : ℝ) + H * (M / (16 * B ^ 2) + 2 * H) < H * (M / (4 * B ^ 2)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh hm0.le, mul_le_mul_of_nonneg_right hm hh0.le,
      mul_pos hm0 hh0]
  have h5 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h4 hh0) hm0
  apply (not_lt_of_ge hbad)
  refine lt_of_lt_of_eq h5 ?_
  field_simp
  norm_num

private lemma leading_linear {z : ℂ} {f : ℕ → ℂ} (hf : UnitSeq f) (hl : Leading 1 f z)
    (M : ℕ) : ‖z - 1‖ * ‖∑ n ∈ range M, f n‖ ≤ 2 := by
  have he (n : ℕ) : z * f n = f (n + 1) := by
    have h1 := hl 1 n
    change f (n + 1) * conj (f n) = z ^ (1 * 1 : ℕ) at h1
    rw [one_mul, pow_one] at h1
    rw [← h1, mul_assoc, mul_comm (conj _), unit_self (hf _), mul_one]
  rw [← norm_mul, sub_mul, one_mul, mul_sum]
  simp_rw [he]
  simpa using shifted_sum hf 1 M

private lemma weyl_inverse {d B M : ℕ} (hd : 1 ≤ d) (hb : 16 ≤ B) (hdb : d ≤ B)
    (hm : B ^ (16 ^ d : ℕ) ≤ M) {f : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (hf : UnitSeq f) (hl : Leading d f z) (hc : (M : ℝ) / B ≤ ‖∑ n ∈ range M, f n‖) :
    ∃ l : ℕ, 0 < l ∧ l ≤ B ^ (16 ^ d : ℕ) ∧ ‖z ^ l - 1‖ * M ≤ (B : ℝ) ^ (16 ^ d : ℕ) := by
  induction d, hd using Nat.le_induction generalizing B f z with
  | base =>
    have hb0 : 0 < B := by omega
    have hx : B ^ 2 ≤ B ^ (16 ^ 1 : ℕ) := Nat.pow_le_pow_right hb0 (by decide)
    refine ⟨1, by omega, by exact Nat.one_le_pow _ _ hb0, ?_⟩
    rw [pow_one]
    have hh := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (leading_linear hf hl M)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < B)] at hh
    apply hh.trans
    exact_mod_cast (show 2 * B ≤ B ^ (16 ^ 1 : ℕ) from le_trans (by nlinarith : 2 * B ≤ B ^ 2) hx)
  | succ d hd ih =>
    let C := 16 * B ^ 2
    have hb0 : 0 < B := by omega
    have hc1 : B ≤ C := by unfold C; nlinarith
    have hc2 : C ≤ B ^ 3 := by unfold C; nlinarith [Nat.mul_le_mul_right (B ^ 2) hb]
    have hpow : 16 ^ (d + 1) = (16 : ℕ) ^ d * 16 := pow_succ _ _
    have hd1 : 1 ≤ (16 : ℕ) ^ d := Nat.one_le_pow _ _ (by decide)
    have hbig : B ^ 8 ≤ M := (Nat.pow_le_pow_right hb0 (by omega : 8 ≤ (16 : ℕ) ^ (d + 1))).trans hm
    have hsize : 64 * B ^ 2 * C ≤ M := by
      calc
        _ = 1024 * B ^ 4 := by unfold C; ring
        _ ≤ B ^ 4 * B ^ 4 :=
          Nat.mul_le_mul_right _ ((by decide : 1024 ≤ 16 ^ 4).trans (Nat.pow_le_pow_left hb _))
        _ = B ^ 8 := by ring
        _ ≤ _ := hbig
    obtain ⟨h, hh, hh', hs⟩ :=
      weyl_diff (H := C) (B := B) hf (by exact_mod_cast (show 1 ≤ B by omega))
      (by unfold C; push_cast; exact le_rfl) (by exact_mod_cast hsize) hc
    have hsmall : C ^ (16 ^ d : ℕ) * B ^ 4 ≤ B ^ (16 ^ (d + 1) : ℕ) := by
      calc
        _ ≤ (B ^ 3) ^ (16 ^ d : ℕ) * B ^ 4 := by gcongr
        _ = B ^ (3 * 16 ^ d + 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right hb0 (by omega)
    have hs' : C ^ (16 ^ d : ℕ) ≤ B ^ (16 ^ (d + 1) : ℕ) :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans hsmall
    rw [Leading] at hl
    obtain ⟨l, hl0, hl', hest⟩ := ih (B := C) (by omega) (by omega) (hs'.trans hm)
      (by simp [norm_pow, hz]) (hf.diff h) (hl h)
        (by simpa only [C, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hs)
    refine ⟨(d + 1) * h * l, by positivity, ?_, ?_⟩
    · rw [mul_comm]
      refine le_trans (Nat.mul_le_mul hl' ?_) hsmall
      exact (Nat.mul_le_mul hdb (hh'.trans hc2)).trans_eq (by ring)
    · rw [pow_mul]
      exact hest.trans (by exact_mod_cast hs')

private lemma norm_pow_sub_one_le {x : ℂ} (hx : ‖x‖ = 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ n * ‖x - 1‖ := by
  simpa [hx] using NormedSpace.norm_pow_sub_pow_le x 1 n

private lemma kernel_le {x : ℂ} (hx : ‖x‖ = 1) {L : ℕ} (hl : 0 < L) (hd : (L : ℝ)⁻¹ < ‖x - 1‖)
    (H : ℕ) :
    ‖∑ j ∈ range H, x ^ j‖ ≤ 2 * L := by
  have h1 : ‖∑ j ∈ range H, x ^ j‖ * ‖x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    simpa [norm_pow, hx, one_add_one_eq_two] using norm_sub_le (x ^ H) 1
  have h2 := (mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)).trans h1
  rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < L)] at h2

private lemma fejer {f : ℕ → ℂ} (hf : UnitSeq f) {H L M : ℕ} (hl : 0 < L) (hh : 16 * L ^ 2 ≤ H)
    (hm : 8 * H ≤ M) (hn : ∀ i : ℕ, 0 < i → i < M → (L : ℝ)⁻¹ < ‖f i - 1‖) :
    ∃ j : ℕ, 0 < j ∧ j ≤ H ∧ (M : ℝ) / (4 * H) ≤ ‖∑ n ∈ range M, f n ^ j‖ := by
  have hh0 : 0 < H := by nlinarith
  have hm0 : 0 < M := by omega
  have hhR : 16 * (L : ℝ) ^ 2 ≤ H := by exact_mod_cast hh
  have hmR : 8 * (H : ℝ) ≤ M := by exact_mod_cast hm
  let T := ∑ n ∈ range M, ‖∑ j ∈ range H, f n ^ j‖ ^ 2
  have hu : T ≤ (H : ℝ) ^ 2 + M * (2 * (L : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ n ∈ range M, ((if n = 0 then (H : ℝ) ^ 2 else 0) + (2 * (L : ℝ)) ^ 2) := by
        apply sum_le_sum
        intro n hnm
        split
        next h0 =>
          apply le_add_of_le_of_nonneg _ (sq_nonneg _)
          refine pow_le_pow_left₀ (by positivity) ((norm_sum_le _ _).trans ?_) 2
          simp [norm_pow, hf n]
        next hn' =>
          rw [zero_add]
          exact pow_le_pow_left₀ (by positivity)
            (kernel_le (hf n) hl (hn n (Nat.pos_of_ne_zero hn') (mem_range.mp hnm)) H) _
      _ = _ := by simp [sum_add_distrib, hm0]
  by_contra! hc
  let S (i j : ℕ) := ∑ n ∈ range M, (f n ^ i * conj (f n ^ j)).re
  have he (i j : ℕ) (hi : i < H) (hj : j < H) : (if i = j then (M : ℝ) else 0) - M / (4 * (H : ℝ)) ≤
    S i j := by
    wlog hji : j ≤ i generalizing i j
    · have hsym : S i j = S j i := sum_congr rfl fun n _ => inner_swap _ _
      rw [hsym]
      simpa only [ite_eq_right_iff, show j ≠ i by omega, show i ≠ j by omega, ite_false] using
        this j i hj hi (by omega)
    split
    next eq =>
      subst j
      have haux (n : ℕ) : f n ^ i * conj (f n ^ i) = 1 := unit_self (by simp [norm_pow, hf n])
      unfold S
      simp only [haux, Complex.one_re, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact sub_le_self _ (by positivity)
    next ne =>
      have h1 (n : ℕ) : f n ^ i * conj (f n ^ j) = f n ^ (i - j) := by
        have he : f n ^ i = f n ^ (i - j) * f n ^ j := by rw [← pow_add, Nat.sub_add_cancel hji]
        rw [he, mul_assoc, unit_self (by simp [norm_pow, hf n]), mul_one]
      unfold S
      simp only [h1, ← Complex.re_sum]
      have ha := (Complex.abs_re_le_norm _).trans (hc (i - j) (by omega) (by omega)).le
      rw [zero_sub]
      exact (abs_le.mp ha).1
  have heT : T = ∑ i ∈ range H, ∑ j ∈ range H, S i j := by
    unfold T
    simp_rw [norm_sum_sq_expand]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hlo : (H : ℝ) * ((M : ℝ) - H * (M / (4 * (H : ℝ)))) ≤ T := by
    rw [heT]
    calc
      _ = ∑ i ∈ range H, ∑ j ∈ range H, ((if i = j then (M : ℝ) else 0) - M / (4 * (H : ℝ))) := by
        conv_lhs => rw [← nsmul_eq_mul, ← card_range H, ← sum_const]
        simp only [card_range]
        refine sum_congr rfl fun i hi => ?_
        simp [sum_sub_distrib, hi]
      _ ≤ _ :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => he i j (mem_range.mp hi) (mem_range.mp hj)
  have h0 : (H : ℝ) * (M / (4 * (H : ℝ))) = M / 4 := by field_simp
  rw [h0] at hlo
  nlinarith [mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_left hhR (Nat.cast_nonneg M), show 0 < (M : ℝ) * H by positivity]

-- For `1 ≤ d ≤ L`, a monomial phase of degree `d` returns to within `1 / L` of `1` at some
-- positive argument of polynomial size in `L`.
private lemma monomial_recurrence {d L : ℕ} (hd : 1 ≤ d) (hdL : d ≤ L) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (64 * L ^ 2) ^ ((16 : ℕ) ^ d * (2 * d + 4)) ∧
      ‖z ^ (n ^ d) - 1‖ ≤ (L : ℝ)⁻¹ := by
  let H := 16 * L ^ 2
  let B := 4 * H
  let R := B ^ (16 ^ d : ℕ)
  let M := R ^ (2 * d + 4)
  have hL : 0 < L := by omega
  have hH : L ≤ H := by unfold H; nlinarith
  have hb : 16 ≤ B := by unfold B H; nlinarith
  have hB : H ≤ B := by unfold B; omega
  have hR : B ≤ R := Nat.le_self_pow (by positivity) _
  have hm := (Nat.le_self_pow (by omega : 2 * d + 4 ≠ 0) R)
  have hM : 8 * H ≤ M := by
    have hs : R ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have he : (64 * L ^ 2) ^ ((16 : ℕ) ^ d * (2 * d + 4)) = M := by
    rw [pow_mul, show 64 * L ^ 2 = B from by unfold B H; ring]
  rw [he]
  let f (n : ℕ) := z ^ (n ^ d)
  have hf : UnitSeq f := by intro n; simp [f, norm_pow, hz]
  by_contra! hn
  obtain ⟨j, hj, hj', hc⟩ := fejer hf hL (le_refl H) hM (fun i hi hi' => hn i hi hi'.le)
  let g (n : ℕ) := (z ^ j) ^ (n ^ d)
  have hg : UnitSeq g := by intro n; simp [g, norm_pow, hz]
  have he' (n : ℕ) : f n ^ j = g n := by unfold f g; rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [he'] at hc
  have hz' : ‖z ^ j‖ = 1 := by simp [norm_pow, hz]
  obtain ⟨l, hl, hl', helt⟩ := weyl_inverse hd hb (hdL.trans (hH.trans hB)) hm hz' hg
    (leading_monomial d hz') (by simpa only [B, Nat.cast_mul, Nat.cast_ofNat] using hc)
  let n := j * l
  have hn0 : 0 < n := by unfold n; positivity
  have hn2 : n ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : j ≤ R) hl'
  have hnM : n ≤ M := hn2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hbound := hn n hn0 hnM
  have hLr : (0 : ℝ) < L := by positivity
  have hMr : (0 : ℝ) < M := by positivity
  have hh : ‖z ^ (n ^ d) - 1‖ * (M : ℝ) * L ≤ M := by
    have hnd : n ^ d = n * n ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hnd, pow_mul]
    have hp := norm_pow_sub_one_le (show ‖z ^ n‖ = 1 by simp [norm_pow, hz]) (n ^ (d - 1))
    have hnr : ‖z ^ n - 1‖ * M ≤ (R : ℝ) := by
      simpa only [n, M, R, Nat.cast_pow, pow_mul z j] using helt
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hMr.le) hLr.le).trans
    rw [mul_assoc _ _ (M : ℝ)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg _))
      hLr.le).trans
    have hnle : n ^ (d - 1) * R * L ≤ M := by
      calc
        _ ≤ (R ^ 2) ^ (d - 1) * R * R := by gcongr; omega
        _ = R ^ (2 * (d - 1) + 1 + 1) := by rw [← pow_mul, pow_succ, pow_succ]
        _ ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hnle
  rw [← one_div, div_lt_iff₀ hLr] at hbound
  nlinarith [mul_lt_mul_of_pos_left hbound hMr]

-- For `2 ≤ L`, `1 ≤ s ≤ L`, finitely many unit phases recur together within `1 / L`.
public theorem exists_norm_pow_pow_sub_one_le {ι : Type*} (A : Finset ι) {s L : ℕ} (hs : 1 ≤ s)
    (hL : 2 ≤ L) (hsL : s ≤ L) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ L ^ (2 ^ (16 * s)) ^ A.card ∧
      ∀ i ∈ A, ‖z i ^ (q ^ s) - 1‖ ≤ (L : ℝ)⁻¹ := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty => exact ⟨1, by decide, Nat.one_le_pow _ _ (by omega), by simp⟩
  | @insert i A hi ih =>
    let e := (2 ^ (16 * s)) ^ A.card
    have he : 1 ≤ e := Nat.one_le_pow _ _ (by positivity)
    let R := L ^ (e * s + 1)
    have hR : L ≤ R := Nat.le_self_pow (by omega) _
    have hR2 : 64 * R ^ 2 ≤ R ^ 8 := by
      rw [show (8 : ℕ) = 6 + 2 by decide, pow_add R]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hL.trans hR) 6)
    obtain ⟨v, hv, hv', ha⟩ := monomial_recurrence hs (hsL.trans hR) (hz i)
    obtain ⟨w, hw, hw', hb⟩ := ih (fun j => z j ^ (v ^ s)) (fun j => by simp [norm_pow, hz])
    refine ⟨w * v, by positivity, ?_, ?_⟩
    · have h1 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
      have h2 : 2 * s + 4 ≤ 4 * 2 ^ s := by omega
      have h3 : e * s + 1 ≤ e * 2 ^ s := by nlinarith [Nat.mul_le_mul_left e h1]
      have h4 : e + (e * s + 1) * (8 * (16 ^ s * (2 * s + 4))) ≤ e * 2 ^ (16 * s) := by
        calc
          _ ≤ e + (e * 2 ^ s) * (8 * (16 ^ s * (4 * 2 ^ s))) := by gcongr
          _ = e + 32 * e * 2 ^ (6 * s) := by
            have hr : (16 : ℕ) ^ s = (2 ^ s) ^ 4 := by rw [pow_right_comm]; rfl
            rw [hr, pow_mul' 2 6 s]; ring
          _ ≤ e * 2 ^ (6 * s + 6) := by
            have h5 : 1 ≤ (2 : ℕ) ^ (6 * s) := Nat.one_le_pow _ _ (by decide)
            rw [pow_add _ (6 * s)]
            nlinarith [Nat.mul_le_mul_left e h5]
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [card_insert_of_notMem hi, pow_succ _ A.card]
      refine (Nat.mul_le_mul hw' (hv'.trans (Nat.pow_le_pow_left hR2 _))).trans ?_
      unfold R
      rw [← pow_mul L, ← pow_mul L, ← pow_add, mul_assoc]
      exact Nat.pow_le_pow_right (by omega) h4
    · intro j hj
      rw [mul_pow, mul_comm, pow_mul]
      rcases mem_insert.mp hj with rfl | h
      · refine (norm_pow_sub_one_le (by simp [norm_pow, hz]) _).trans ?_
        calc
          _ ≤ ((L ^ (e * s) : ℕ) : ℝ) * (R : ℝ)⁻¹ := by
            refine mul_le_mul ?_ ha (norm_nonneg _) (by positivity)
            rw [Nat.cast_le, pow_mul]
            exact Nat.pow_le_pow_left hw' _
          _ = _ := by
            have hl : 0 < L := by omega
            unfold R
            rw [pow_succ L (e * s), Nat.cast_mul]
            field_simp
      · exact hb j h

end MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal
