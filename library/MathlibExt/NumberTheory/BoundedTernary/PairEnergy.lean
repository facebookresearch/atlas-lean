/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.ClosePairs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting all nearby pairs at reciprocal square root scale

The off-diagonal estimate is applied with a rounded trace cutoff. The diagonal
terms are counted by the distinct moduli. Assigning roots to nearby centers
then bounds the square of the number of roots by Cauchy–Schwarz.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.RootDatum

open Finset

variable {n : ℕ} {t R : ℝ}

private lemma collisions (s : Finset (RootDatum n)) (S : Finset ℝ) (t : ℝ)
    (h : ∀ p ∈ s, ∃ y ∈ S, |p.root t - y| ≤ 1 / t)
    (U : Finset (RootDatum n × RootDatum n))
    (hu : ∀ p ∈ s, ∀ q ∈ s, |p.root t - q.root t| ≤ 2 / t → (p, q) ∈ U) :
    s.card ^ 2 ≤ S.card * U.card := by
  choose! f hf he using h
  let F (y : ℝ) := {p ∈ s | f p = y}
  have hm : Set.MapsTo f s S := fun p hp => hf p hp
  have hc (y : ℝ) : (F y).card ^ 2 ≤ #{z ∈ U | f z.1 = y} := by
    rw [sq, ← card_product]
    apply card_le_card
    rintro ⟨p,q⟩ h
    obtain ⟨hp, hq⟩ := mem_product.mp h
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hu p hp q hq ?_, hp'⟩
    have h₁ := he p hp
    have h₂ := he q hq
    rw [hp'] at h₁
    rw [hq', abs_sub_comm] at h₂
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ S.card * ∑ y ∈ S, (F y).card ^ 2 := by
      simpa [F] using sum_mul_sq_le_sq_mul_sq (R := ℕ) S 1 (fun y => (F y).card)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine (sum_le_sum fun y _ => hc y).trans ?_
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

private lemma trace_cutoff (ht : t ^ 2 = n) (hr : 100000000000000000000 ≤ R)
    (hl : R ^ 60 < t) :
    ∃ D : ℕ, D < 4 * n ∧ 4 * n * R ^ 3 * (2 / t) ≤ D ∧ (D : ℝ) ≤ 9 * t * R ^ 3 := by
  have hr₁ : 1 ≤ R := by linarith
  have ht₁ := (one_le_pow₀ hr₁).trans hl.le
  have hr₃ := one_le_pow₀ hr₁ (n := 3)
  have hl' : 9 * R ^ 3 < t := by
    have h : 9 * R ^ 3 ≤ R ^ 4 := by
      rw [pow_succ' R 3]
      gcongr
      linarith
    exact (h.trans (pow_le_pow_right₀ hr₁ (by decide))).trans_lt hl
  have ht' : 0 < t := by linarith
  let D := ⌈8 * t * R ^ 3⌉₊
  have hu : (D : ℝ) ≤ 9 * t * R ^ 3 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * t * R ^ 3)
    unfold D
    nlinarith
  refine ⟨D, ?_, ?_, hu⟩
  · apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    rw [← ht]
    nlinarith [mul_lt_mul_of_pos_left hl' ht']
  · rw [← ht, show 4 * t ^ 2 * R ^ 3 * (2 / t) = 8 * t * R ^ 3 by field_simp; ring]
    exact Nat.le_ceil _

private lemma box_bound (hr : 100000000000000000000 ≤ R) :
    (2 * (⌊(2 * R) ^ 11⌋₊ : ℝ) + 1) ^ 4 ≤ (6144 * R ^ 11) ^ 4 := by
  have hr' : 1 ≤ R := by linarith
  apply pow_le_pow_left₀ (by positivity)
  have hf := Nat.floor_le (by positivity : 0 ≤ (2 * R) ^ 11)
  linarith [one_le_pow₀ hr' (n := 11)]

/-- Let `t` be the positive irrational square root of a positive integer `n`. Suppose
`R ≥ 10²⁰`, `R⁶⁰ < t`, and all divisor counts through `40n²` are bounded by `R`.
For a finite family with distinct moduli in the band, any cover by balls of
radius `1/t` has size at least the squared family size divided by `2 t R⁵²`. -/
public theorem card_sq_le_cover (s : Finset (RootDatum n)) (S : Finset ℝ)
    (ht : t ^ 2 = n) (ht' : 0 < t) (hi : Irrational t) (hn : 0 < n)
    (hr : 100000000000000000000 ≤ R) (hl : R ^ 60 < t)
    (hT : ∀ d : ℕ, d ≤ 40 * n ^ 2 → (d.divisors.card : ℝ) ≤ R)
    (ha : Set.InjOn (fun p : RootDatum n => p.a) s) (hs : ∀ p ∈ s, p.InBand t R)
    (hS : ∀ p ∈ s, ∃ y ∈ S, |p.root t - y| ≤ 1 / t) :
    (s.card : ℝ) ^ 2 ≤ (S.card : ℝ) * (2 * t * R ^ 52) := by
  classical
  have hr₁ : 1 ≤ R := by linarith
  have h₁ : 2 * R ≤ t :=
    calc
      _ ≤ R ^ 2 := by nlinarith
      _ ≤ R ^ 60 := pow_le_pow_right₀ hr₁ (by decide)
      _ ≤ _ := hl.le
  obtain ⟨D, hd, hc, hD⟩ := trace_cutoff ht hr hl
  have hlog : ((Nat.log 2 D : ℝ) + 1) ≤ R := by
    by_cases he : D = 0
    · simpa [he] using hr₁
    have h := (Nat.pow_log_le_self 2 he).trans hd.le
    simpa [Nat.divisors_prime_pow Nat.prime_two] using
      hT _ (h.trans (by nlinarith))
  have hdiv := hT (2 * n) (by nlinarith)
  let U := {z ∈ s ×ˢ s | z.1.a ≠ z.2.a ∧ |z.1.root t - z.2.root t| ≤ 2 / t}
  have hu : (U.card : ℝ) ≤ t * R ^ 52 := by
    have hρ : R * (2 / t) ≤ 1 := by rw [← mul_div_assoc, div_le_iff₀ ht']; linarith
    have h := card_close_pairs U Prod.fst Prod.snd (fun _ _ _ _ he => he)
      ht' ht hi hr₁ hn hρ hc hd (fun d h => Nat.le_floor (hT d h))
      (fun z hz => by
        obtain ⟨h, h'⟩ := mem_filter.mp hz
        obtain ⟨ha, hb⟩ := mem_product.mp h
        exact ⟨hs _ ha, hs _ hb, h'⟩)
    refine ((Nat.cast_le (α := ℝ)).mpr h).trans ?_
    push_cast
    have hf := Nat.floor_le (by linarith : 0 ≤ R)
    calc
      _ ≤ 4 * R ^ 2 * (6144 * R ^ 11) ^ 4 * R * R * (9 * t * R ^ 3) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul
          (mul_le_mul (by gcongr) (box_bound hr) (by positivity) (by positivity))
          hlog (by positivity) (by positivity)) hdiv (by positivity) (by positivity))
          hD (by positivity) (by positivity)
      _ = t * R ^ 51 * (4 * 6144 ^ 4 * 9) := by ring
      _ ≤ _ := by rw [pow_succ R 51, ← mul_assoc t (R ^ 51)]; gcongr; linarith
  have hs' : (s.card : ℝ) ≤ t * R ^ 52 := by
    have hmap : Set.MapsTo (a (n := n)) s (↑(Icc 1 ⌊t * R⌋₊) : Set ℕ) := fun p hp =>
      mem_Icc.mpr ⟨by have := p.lt; omega, Nat.le_floor (hs _ hp).2⟩
    have h := card_le_card_of_injOn (a (n := n)) hmap ha
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hr₁ (by decide)) ht'.le)
  let V := s.image fun p => (p,p)
  have h := collisions s S t hS (U ∪ V) (fun p hp q hq h => by
    by_cases he : p = q
    · subst q
      exact mem_union_right _ (mem_image_of_mem _ hp)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, ha.ne hp hq he, h⟩))
  have h' := h.trans (Nat.mul_le_mul_left _
    ((card_union_le U V).trans (Nat.add_le_add_left card_image_le _)))
  have h'' : (s.card : ℝ) ^ 2 ≤ S.card * ((U.card : ℝ) + s.card) := by exact_mod_cast h'
  exact h''.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end MathlibExt.NumberTheory.BoundedTernary.RootDatum
