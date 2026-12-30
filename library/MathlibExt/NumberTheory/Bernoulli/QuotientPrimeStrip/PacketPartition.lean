/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ShortPackets
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Summing the short packets

Group the first factors above `R` by their location in consecutive
intervals of length `R`. Intersecting each interval with the original
range takes care of an incomplete last packet. The reciprocal weights
of the packets sum to a harmonic number.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

private lemma packet_partition (R N : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Icc 1 N, ∑ d ∈ Ioc (k * R) ((k + 1) * R), f d =
      ∑ d ∈ Ioc R ((N + 1) * R), f d := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    exact sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))

/-- If the sum on the part of `(k R,(k+1) R]` inside `[1,N]` has norm
at most `C/k` for `1 ≤ k ≤ N`, and the terms up to `R` vanish, then
the sum on `[1,N]` has norm at most `C (1 + log N)` by
`harmonic_le_one_add_log`. Both `R ≥ 1` and `C ≥ 0` are required. -/
theorem sum_packets {R N : ℕ} (hr : 1 ≤ R) {C : ℝ} (hc : 0 ≤ C)
    (f : ℕ → ℂ) (hz : ∀ d ≤ R, f d = 0)
    (hb : ∀ k ∈ Icc 1 N, ‖∑ d ∈ Ioc (k * R) ((k + 1) * R) ∩ Icc 1 N, f d‖ ≤ C / k) :
    ‖∑ d ∈ Icc 1 N, f d‖ ≤ C * (1 + log N) := by
  let g (d : ℕ) := if d ∈ Icc 1 N then f d else 0
  have h : ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Ioc R ((N + 1) * R), g d := by
    have hn : N ≤ (N + 1) * R := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hr)
    unfold g
    rw [← sum_filter]
    symm
    refine sum_subset (fun x h => (mem_filter.mp h).2) ?_
    intro d hd he
    exact hz d (le_of_not_gt fun h => he (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨h, (mem_Icc.mp hd).2.trans hn⟩, hd⟩))
  rw [h, ← packet_partition]
  calc
    _ ≤ ∑ k ∈ Icc 1 N, C / k := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      unfold g
      rw [← sum_filter, filter_mem_eq_inter]
      exact hb k hk
    _ = C * (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        mul_sum, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hc

variable {X L h : ℝ} {s : Finset ℕ} {N R : ℕ}

private lemma packet_rows (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 34 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R) (i : ℕ)
    {A B : ℕ → ℂ} (ha : ∀ t ∈ Icc 1 N, ‖A t‖ ≤ L) (hb : ∀ d ∈ Icc 1 N, ‖B d‖ ≤ L)
    {D : ℕ} (hd : R ≤ D) :
    ‖∑ d ∈ Ioc D (D + R) ∩ Icc 1 N, ∑ t ∈ Icc 1 N,
      A t * (B d * entry s X h i d t)‖ ≤ X / D * L ^ 5 * √R := by
  have hl₀ : 0 < L := by linarith
  have hr₀ : 0 < (R : ℝ) := by linarith
  have hd' : (R : ℝ) ≤ D := by exact_mod_cast hd
  have hd₀ := hr₀.trans_le hd'
  have hx₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < R ^ 34) hx
  let v := Ioc D (D + R) ∩ Icc 1 N
  let u := Icc 1 (min N ⌊X / D * L ^ 2⌋₊)
  have hv (d : ℕ) (hmem : d ∈ v) : (D : ℝ) ≤ d ∧ (d : ℝ) ≤ D + (R : ℝ) := by
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp (mem_inter.mp hmem).1
    exact_mod_cast And.intro h₁.le h₂
  have row (d : ℕ) (hdm : d ∈ v) (t : ℕ) (ht : t ∈ Icc 1 N)
      (hdt : d * t ∈ s) (hord : d + i ≤ t) :
      t ∈ u ∧ (D : ℝ) ≤ R * √X := by
    have h := (hs.bounds _ hdt).2
    rw [Nat.cast_mul] at h
    have hb₁ := (hv d hdm).1
    have hb₂ : (d : ℝ) ≤ t := by exact_mod_cast (show d ≤ t by omega)
    have aux : (D : ℝ) * t ≤ X * L ^ 2 := (by gcongr : (D : ℝ) * t ≤ (d : ℝ) * t).trans h
    constructor
    · refine mem_Icc.mpr ⟨(mem_Icc.mp ht).1, le_min (mem_Icc.mp ht).2 (Nat.le_floor ?_)⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hd₀, mul_comm]
      exact aux
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx₀.le, mul_comm _ X, sq (D : ℝ)]
    exact (mul_le_mul_of_nonneg_left (hb₁.trans hb₂) hd₀.le).trans (aux.trans (by gcongr))
  change ‖∑ d ∈ v, ∑ t ∈ Icc 1 N, A t * (B d * entry s X h i d t)‖ ≤ _
  by_cases hD : (D : ℝ) ≤ R * √X
  · have hu : u ⊆ Icc 1 N := Icc_subset_Icc le_rfl (min_le_left _ _)
    have he : ∑ d ∈ v, ∑ t ∈ Icc 1 N, A t * (B d * entry s X h i d t) =
        ∑ t ∈ u, A t * ∑ d ∈ v, B d * entry s X h i d t := by
      simp_rw [mul_sum]
      rw [sum_comm (s := u)]
      refine sum_congr rfl fun d hd => (sum_subset hu ?_).symm
      intro t ht hnot
      have hn : ¬ (d * t ∈ s ∧ d + i ≤ t) := fun p => hnot (row d hd t ht p.1 p.2).1
      simp [entry, hn]
    rw [he]
    have hv' : v.card ≤ R :=
      (card_le_card inter_subset_left).trans (by simp [Nat.card_Ioc])
    have hu' : (u.card : ℝ) ≤ X / D * L ^ 2 := by
      simp only [u, Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    exact short_packet hs (by unfold u; rw [coe_Icc]; infer_instance) i hl hlr hr hx hd'
      hD hh hh' hv (by exact_mod_cast hv') hu' (fun _ ht => ha _ (hu ht))
      (fun _ hd => hb _ (mem_inter.mp hd).2)
  have he (d : ℕ) (hd : d ∈ v) (t : ℕ) (ht : t ∈ Icc 1 N) : entry s X h i d t = 0 :=
    ite_eq_right fun p => hD (row d hd t ht p.1 p.2).2
  rw [sum_eq_zero (fun d hd => sum_eq_zero fun t ht => by rw [he d hd t ht, mul_zero, mul_zero]),
    norm_zero]
  positivity


/-- Assume a strip `s ⊆ (X, X L²]`, `2 ≤ L ≤ R`, `42 ≤ R`, `R^34 ≤ X` and `1 ≤ h ≤ R`.
If the complex weights `A, B` have norm at most `L` on `[1,N]` and `B d = 0` for all `d ≤ R`,
then for every natural shift `i` the sum of `A t * B d * entry s X h i d t` over `d,t ∈ [1,N]`
has norm at most `(X / R) L^5 √R (1 + log N)`. -/
theorem oriented_sum (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 34 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R) (i : ℕ)
    {A B : ℕ → ℂ} (ha : ∀ t ∈ Icc 1 N, ‖A t‖ ≤ L) (hb : ∀ d ∈ Icc 1 N, ‖B d‖ ≤ L)
    (hz : ∀ d ≤ R, B d = 0) :
    ‖∑ d ∈ Icc 1 N, ∑ t ∈ Icc 1 N, A t * (B d * entry s X h i d t)‖ ≤
      X / R * L ^ 5 * √R * (1 + log N) := by
  have hr₀ : 1 ≤ R := by exact_mod_cast (show 1 ≤ (R : ℝ) by linarith)
  have hl₀ : 0 ≤ L := by linarith
  have hx₀ := le_trans (by positivity : (0 : ℝ) ≤ R ^ 34) hx
  refine sum_packets hr₀ (by positivity) _ (fun d hd => by simp [hz d hd]) ?_
  intro k hk
  have hk₁ := (mem_Icc.mp hk).1
  rw [Nat.add_mul, one_mul]
  refine (packet_rows hs hl hlr hr hx hh hh' i ha hb (Nat.le_mul_of_pos_left R hk₁)).trans ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end MathlibExt.NumberTheory.QuotientPrimeStrip
