/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.GridKernel

/-!
# Counting a variable arc from bounded character sums

For a sample in the closed unit interval count the points at or above
a threshold. Sample the squared character sum on a uniform grid.
The nodes close to the arc include a short initial interval to allow
wraparound. Reflecting the sample gives the lower bound, even when
some points equal the threshold.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

variable {J : ℕ} {B δ c : ℝ} {s : Finset ℕ} {x : ℕ → ℝ}

private lemma grid_cover (hJ : 0 < (J : ℝ)) (hδ : 0 < δ) (hc : c ≤ 1) :
    ∃ g : Finset ℕ, (g.card : ℝ) ≤ (1 - c + 2 * δ) * J + 1 ∧
      ∀ j ∈ range J, j ∉ g → δ ≤ j / (J : ℝ) ∧ j / (J : ℝ) < c - δ := by
  let a := ⌈δ * J⌉₊
  let b := ⌈(c - δ) * J⌉₊
  have hb : b ≤ J := Nat.ceil_le.mpr (mul_le_of_le_one_left hJ.le (by linarith))
  refine ⟨range a ∪ Ico b J, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add, card_range, Nat.card_Ico, Nat.cast_sub hb]
    have ha : (a : ℝ) < δ * J + 1 := Nat.ceil_lt_add_one (by positivity)
    have h : (c - δ) * J ≤ (b : ℝ) := Nat.le_ceil _
    linarith
  intro j hj h
  rw [mem_union, mem_range, mem_Ico] at h
  rw [le_div_iff₀ hJ, div_lt_iff₀ hJ, ← Nat.ceil_le, ← Nat.lt_ceil]
  rw [mem_range] at hj
  omega

private lemma node_bound (hx : SmallSums s x J B) (hb : 0 ≤ B)
    (hu : ∀ p ∈ s, x p ≤ 1) (hδ : 0 < δ) {a : Finset ℕ} (ha : a ⊆ s)
    (hl : ∀ p ∈ a, c ≤ x p) (j : ℕ) (g : Finset ℕ)
    (hg : j ∉ g → δ ≤ j / (J : ℝ) ∧ j / (J : ℝ) < c - δ) :
    ∑ p ∈ a, energy J (x p - j / (J : ℝ)) ≤
      (if j ∈ g then (J : ℝ) * s.card else 0) +
        ((J : ℝ) ^ 2 * B + s.card * (1 / δ) ^ 2) := by
  split
  · have e := (((hx.reflect 0).reflect (-(j / (J : ℝ)))).energy_sum hb)
    simp only [zero_sub, sub_neg_eq_add, neg_add_eq_sub] at e
    unfold energy at e
    refine (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans ?_
    linarith [(abs_le.mp e).2, show 0 ≤ (s.card : ℝ) * (1 / δ) ^ 2 by positivity]
  next h =>
    obtain ⟨h₁, h₂⟩ := hg h
    calc
      _ ≤ ∑ _p ∈ a, (1 / δ) ^ 2 := sum_le_sum fun p hp =>
        energy_le _ hδ (by linarith [hl p hp]) (by linarith [hu p (ha hp)])
      _ = (a.card : ℝ) * (1 / δ) ^ 2 := by simp
      _ ≤ (s.card : ℝ) * (1 / δ) ^ 2 := by gcongr
      _ ≤ _ := by rw [zero_add]; exact le_add_of_nonneg_left (by positivity)

/-- Let `J > 0`, `δ > 0` and `c ≤ 1`. Suppose the sample `x` on `s` is bounded above by one
and its Fourier sums at positive integer frequencies below `J` have norm at most `B ≥ 0`.
If `a ⊆ s` and `x p ≥ c` on `a`, then `a.card` is at most `(1-c) * s.card` plus
`(2 * δ + 1 / J + (1 / δ)^2 / J) * s.card + J * B`. -/
theorem SmallSums.upper (hx : SmallSums s x J B) (hb : 0 ≤ B)
    (hu : ∀ p ∈ s, x p ≤ 1) (hJ : 0 < (J : ℝ)) (hδ : 0 < δ) (hc : c ≤ 1)
    {a : Finset ℕ} (ha : a ⊆ s) (hl : ∀ p ∈ a, c ≤ x p) :
    (a.card : ℝ) ≤ (1 - c) * s.card +
      ((2 * δ + 1 / J + (1 / δ) ^ 2 / J) * s.card + J * B) := by
  obtain ⟨g, hg, hm⟩ := grid_cover hJ hδ hc
  have hg' : (((range J).filter (· ∈ g)).card : ℝ) ≤ (1 - c + 2 * δ) * J + 1 :=
    (Nat.cast_le.mpr (card_le_card (fun _ hj => (mem_filter.mp hj).2))).trans hg
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (J : ℝ) ^ 2)
  calc
    _ = ∑ p ∈ a, ∑ j ∈ range J, energy J (x p - j / (J : ℝ)) := by simp [grid_mass]
    _ ≤ ∑ j ∈ range J, ((if j ∈ g then (J : ℝ) * s.card else 0) +
        ((J : ℝ) ^ 2 * B + s.card * (1 / δ) ^ 2)) := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => node_bound hx hb hu hδ ha hl j g (hm j hj)
    _ = (((range J).filter (· ∈ g)).card : ℝ) * (J * (s.card : ℝ)) +
        J * ((J : ℝ) ^ 2 * B + s.card * (1 / δ) ^ 2) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [mul_add]
    _ ≤ ((1 - c + 2 * δ) * J + 1) * (J * (s.card : ℝ)) +
        J * ((J : ℝ) ^ 2 * B + s.card * (1 / δ) ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- Suppose the sample `x` on `s` and the threshold `c` lie in `[0,1]`, `J > 0`, `δ > 0`, and
the Fourier sums at positive integer frequencies below `J` have norm at most `B ≥ 0`. Then
the number of samples in `[c,1]` differs from `(1-c) * s.card` by at most
`(2 * δ + 1 / J + (1 / δ)^2 / J) * s.card + J * B`, by `SmallSums.upper` and reflection. -/
theorem SmallSums.discrepancy (hx : SmallSums s x J B) (hb : 0 ≤ B)
    (hu : ∀ p ∈ s, x p ∈ Set.Icc 0 1) (hJ : 0 < (J : ℝ)) (hδ : 0 < δ)
    (hc : c ∈ Set.Icc 0 1) :
    |((s.filter fun p => c ≤ x p).card : ℝ) - (1 - c) * s.card| ≤
      (2 * δ + 1 / J + (1 / δ) ^ 2 / J) * s.card + J * B := by
  rw [abs_le]
  constructor
  · let P (p : ℕ) := c ≤ x p
    have ha := (hx.reflect 1).upper hb (fun p hp => sub_le_self _ (hu p hp).1)
      hJ hδ (sub_le_self _ hc.1) (filter_subset (fun p => ¬ P p) s)
      (fun p hp => sub_le_sub_left (le_of_not_ge (mem_filter.mp hp).2) _)
    have ht := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := s) P)
    rw [Nat.cast_add] at ht
    unfold P at ha ht
    linarith
  · exact sub_le_iff_le_add'.mpr (hx.upper hb (fun p hp => (hu p hp).2)
      hJ hδ hc.2 (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2))

end MathlibExt.NumberTheory.QuotientPrimeStrip
