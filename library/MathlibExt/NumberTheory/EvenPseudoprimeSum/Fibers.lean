/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Cofactors
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Progressions
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Smooth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Contribution of one largest prime

For an even pseudoprime `2m` fix the largest prime `p ≥ 1024` of
`m`. Use the short progression estimate if `m / p` is less than eight
times the order of two at `p`. Otherwise factor `m / p`.
Group by the first factor and apply
the long progression estimate to twice the second factor, then use
the reciprocal bound for the possible first factors.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

variable {p l : ℕ}

private theorem scaled (s : Finset ℕ) (n : ℕ) (v : ℕ → ℕ)
    (he : ∀ m ∈ s, 2 * m = n * v m) :
    (∑ m ∈ s, 1 / (2 * (m : ℝ))) = (∑ x ∈ s.image v, 1 / (x : ℝ)) / n := by
  have hi : Set.InjOn v ↑s := by
    intro x hx y hy e
    have h := he x hx
    rw [e, ← he y hy] at h
    omega
  rw [sum_image hi, sum_div]
  apply sum_congr rfl
  intro m h
  have h' : 2 * (m : ℝ) = n * (v m : ℝ) := by exact_mod_cast he m h
  rw [h', div_mul_eq_div_div_swap]

private theorem long_fiber (hp : 1024 ≤ p) (hl : Odd l) (s : Finset ℕ)
    (hs : ∀ m ∈ s, ∃ a v : ℕ, 2 * m = p * a * v ∧
      (0 < a ∧ ∀ q ∈ a.primeFactors, Allowed q ∧ q ≤ p) ∧
      (16 * l ≤ v ∧ v ≤ 16 * l * p ∧ a * v ≡ 1 [MOD l] ∧
        (v % 16 = 2 ∨ v % 16 = 14))) :
    (∑ m ∈ s, 1 / (2 * (m : ℝ))) ≤
      (1 + log p) / 8 * smoothCap p / ((p : ℝ) * l) := by
  choose! a v he ha hv using hs
  have hp' : 0 < p := by omega
  have hl' := hl.pos
  have hu := smooth_bound hp (s.image a) (by
    rintro _ h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    exact ha m hm)
  let c := (1 + log p) / (8 * l : ℝ) / p
  have hc : 0 ≤ c := by
    have := log_natCast_nonneg p
    unfold c
    positivity
  rw [← sum_fiberwise_of_maps_to (g := a) (t := s.image a)
    (fun x hx => mem_image_of_mem a hx)]
  calc
    _ ≤ ∑ k ∈ s.image a, c * (1 / (k : ℝ)) := by
      apply sum_le_sum
      intro k _
      let t := s.filter fun m => a m = k
      have ht (m) (h : m ∈ t) : 2 * m = p * k * v m := by
        rw [← (mem_filter.mp h).2]
        exact he m (mem_filter.mp h).1
      rw [scaled t (p * k) v ht, Nat.cast_mul]
      have hb := long_sum (a := k) hl hp' (t.image v) (by
        intro x h
        obtain ⟨m, hm, rfl⟩ := mem_image.mp h
        rw [← (mem_filter.mp hm).2]
        exact hv m (mem_filter.mp hm).1)
      refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (p : ℝ) * k)).trans_eq ?_
      rw [div_mul_eq_div_div, mul_one_div]
    _ ≤ c * smoothCap p := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hu hc
    _ = _ := by unfold c; field_simp

private theorem split_long {m : ℕ} (hm : m = p * (m / p)) (hu : 0 < m / p)
    (hs : ∀ q ∈ (m / p).primeFactors, Allowed q ∧ q ≤ p)
    (he : 2 * (m / p) ≡ 1 [MOD l]) (hl : Odd l) (hle : 8 * l ≤ m / p) :
    ∃ a v : ℕ, 2 * m = p * a * v ∧
      (0 < a ∧ ∀ q ∈ a.primeFactors, Allowed q ∧ q ≤ p) ∧
      (16 * l ≤ v ∧ v ≤ 16 * l * p ∧ a * v ≡ 1 [MOD l] ∧
        (v % 16 = 2 ∨ v % 16 = 14)) := by
  obtain ⟨a, b, e, h₁, h₂⟩ := splitSmooth hle (by have := hl.pos; omega)
    (fun q h => (hs q h).2)
  have hab : 0 < a * b := e ▸ hu
  refine ⟨a, 2 * b, ?_, ⟨Nat.pos_of_mul_pos_right hab, ?_⟩, by omega, ?_, ?_, ?_⟩
  · rw [hm, e]
    ring
  · exact fun q h => hs q (Nat.primeFactors_mono (Dvd.intro b e.symm) hu.ne' h)
  · rw [show 16 * l * p = 2 * (p * (8 * l)) by ring]
    omega
  · rw [mul_left_comm, ← e]
    exact he
  · have := residue (Nat.pos_of_mul_pos_left hab) fun q h =>
      (hs q (Nat.primeFactors_mono (Dvd.intro_left a e.symm) hu.ne' h)).1
    omega

/-- Numerator of the reciprocal estimate for one largest prime. -/
def coefficient (p : ℕ) : ℝ := 4 / 3 + (1 + log p) / 8 * smoothCap p

/-- Fix an allowed prime `p ≥ 1024`. For finitely many even pseudoprimes
`2m` with largest prime factor of `m` equal to `p`, their reciprocal sum
is at most `coefficient p / (p * l)` for `l` the order of two at `p`. -/
theorem fiber_bound (hp : 1024 ≤ p) (ha : Allowed p) (s : Finset ℕ)
    (hs : ∀ m ∈ s, IsEvenPseudoprime (2 * m) ∧ p ∈ m.primeFactors ∧
      ∀ q ∈ m.primeFactors, q ≤ p) :
    (∑ m ∈ s, 1 / (2 * (m : ℝ))) ≤ coefficient p / ((p : ℝ) * orderOf (2 : ZMod p)) := by
  let l := orderOf (2 : ZMod p)
  have hl : Odd l := ha.odd
  have hc (m) (h : m ∈ s) := cofactor (hs m h).1 (hs m h).2.1 (hs m h).2.2
  let t := s.filter fun m => m / p < 8 * l
  let v := fun m => 2 * (m / p)
  have he (m) (h : m ∈ t) : 2 * m = p * v m := by
    have := (hc m (mem_filter.mp h).1).1
    unfold v
    rw [mul_left_comm p, ← this]
  have ht := short_sum hl (t.image v) (by
    intro x h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    obtain ⟨h, hlt⟩ := mem_filter.mp hm
    obtain ⟨_, hu, hq, hmod⟩ := hc m h
    have hr := residue hu (fun q h => (hq q h).1)
    unfold v
    exact ⟨by omega, hmod, by omega⟩)
  have h₁ : (∑ m ∈ t, 1 / (2 * (m : ℝ))) ≤ (4 / 3) / ((p : ℝ) * l) := by
    rw [scaled t p v he, div_mul_eq_div_div_swap (4 / 3)]
    exact div_le_div_of_nonneg_right ht (by positivity)
  have h₂ := long_fiber hp hl (s.filter fun m => ¬m / p < 8 * l) (by
    intro m h
    obtain ⟨hm, hn⟩ := mem_filter.mp h
    obtain ⟨h₁, hu, hq, hmod⟩ := hc m hm
    exact split_long h₁ hu hq hmod hl (le_of_not_gt hn))
  rw [← sum_filter_add_sum_filter_not s (fun m => m / p < 8 * l), coefficient, add_div]
  exact add_le_add h₁ h₂

end MathlibExt.NumberTheory.EvenPseudoprimeSum
