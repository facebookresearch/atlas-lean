/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ShortIntervals
public import MathlibExt.NumberTheory.PrimeClosure.PhaseDenominators
import MathlibExt.NumberTheory.PrimeClosure.TruncatedExpansion
import MathlibExt.NumberTheory.PrimeClosure.BlockMass
import MathlibExt.NumberTheory.RamanujanSum.Identities
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Real Fourier sums on rough numbers

Write `q` for the denominator of a rational `r`. For `Y ≥ 1`, `|θ-r| q² ≤ 1` and
`q ≥ 2 Y^(2k+4)`, apply geometric sum bounds to the truncated sieve. For `q ≤ Y` and
`|θ-r| ≤ 1/2`, sum over unit classes and retain the Ramanujan sum. In each case there exist
absolute constants `a > 1` and `L > 0` in the estimate for all lengths `N` and orders `k`.
-/

open Finset MetaMathlibExt
open scoped FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

/-- The positive integers through `N` with no prime divisor at most `Y`. -/
@[expose] public noncomputable def rough (N : ℕ) (Y : ℝ) : Finset ℕ :=
  sift (Ico 1 (N + 1)) ⌊Y⌋₊.primesLE

private theorem multiples (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    let d := ∏ p ∈ t, p
    hits (Ico 1 (N + 1)) t = (Ico 1 (N / d + 1)).image (d * ·) := by
  let d := ∏ p ∈ t, p
  have hd : 0 < d := prod_pos fun p hp => (ht p hp).pos
  have he : d.primeFactors = t := Nat.primeFactors_prod ht
  have hf {x : ℕ} (hx : 0 < x) : d ∣ x ↔ t ⊆ x.primeFactors := by
    have := Nat.prod_primeFactors_dvd_iff (n := d) hx.ne'
    rw [he] at this
    exact this
  ext x
  simp only [hits, mem_filter, mem_Ico, Nat.lt_succ_iff, mem_image]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ht'⟩
    obtain ⟨j, rfl⟩ := (hf hx).mpr ht'
    exact ⟨j, ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at hx),
      (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
    have hx := Nat.mul_pos hd hj
    exact ⟨⟨hx, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hj'⟩,
      (hf hx).mp (dvd_mul_right ..)⟩

/-- There exist absolute constants `a > 1` and `L > 0` such that for `Y ≥ 1`, rational `r` of
denominator `q ≥ 2 Y^(2k+4)` and `|θ-r| q² ≤ 1`, the Fourier sum over positive `Y`-rough
numbers through `N` has norm at most `(L/a^k) V N + Y^(2k+4) q`, where
`V` is the product of `1 - 1/p` over primes `p ≤ Y`. -/
public theorem rough_large :
    ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ (N k : ℕ) (Y θ : ℝ) (r : ℚ), 1 ≤ Y →
    |θ - r| * (r.den : ℝ) ^ 2 ≤ 1 → 2 * Y ^ (2 * k + 4) ≤ r.den →
    ‖∑ n ∈ rough N Y, (𝐞 (θ * n) : ℂ)‖ ≤
      L / a ^ k * (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) * N + Y ^ (2 * k + 4) * r.den := by
  obtain ⟨a, L, ha, hl, h⟩ := weighted_sieve
  refine ⟨a, L, ha, hl, ?_⟩
  intro N k Y θ r hy hr hq
  have hs (p : ℕ) (hp : p ∈ ⌊Y⌋₊.primesLE) : p.Prime ∧ (p : ℝ) ≤ Y := by
    obtain ⟨h₁, h₂⟩ := Nat.mem_primesLE.mp hp
    exact ⟨h₂, (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by linarith))⟩
  have h₀ : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hh := h (Ico 1 (N + 1)) _ (fun n => (𝐞 (θ * n) : ℂ)) 0 k hy hs h₀.le
    (by simp : ‖(0 : ℂ)‖ ≤ (N : ℝ)) (by simp)
  simp only [mul_zero, sub_zero] at hh
  apply hh
  intro t ht ht'
  have hp (p) (hpt : p ∈ t) := (hs p (ht hpt)).1
  let d := ∏ p ∈ t, p
  have hd : 0 < d := prod_pos fun p hpt => (hp p hpt).pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : 2 * d ≤ r.den := by
    rw [← Nat.cast_prod] at ht'
    exact_mod_cast le_trans (mul_le_mul_of_nonneg_left ht' (by norm_num : (0 : ℝ) ≤ 2)) hq
  have hi := (mul_right_injective₀ hd.ne').injOn (s := (Ico 1 (N / d + 1) : Set ℕ))
  rw [multiples N t hp, sum_image hi, card_image_of_injOn hi, Nat.card_Ico, Nat.add_sub_cancel]
  constructor
  · simp only [Nat.cast_mul, ← mul_assoc]
    have hs' := phase_separation hr hd hu
    have hb := geometric_bound (θ * d) (show 1 ≤ N / d + 1 from Nat.le_add_left ..)
    have he := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs'
      (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg _)).trans hb
    rw [show 2 * (1 / (2 * (r.den : ℝ))) = (r.den : ℝ)⁻¹ by field_simp,
      inv_mul_le_iff₀ h₀, mul_one] at he
    exact he
  · have hw : weight t = (d : ℝ)⁻¹ := by simp [weight, d]
    rw [hw, inv_mul_eq_div, abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
    have h₁ : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
    have h₂ : (N : ℝ) / d < ↑(N / d) + (1 : ℝ) := by
      rw [div_lt_iff₀ hd', mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N hd
    linarith

/-- A positive integer with no prime divisor through `Y` gives a unit
modulo each positive integer `q ≤ Y`. -/
public theorem sift_unit {q : ℕ} [NeZero q] {Y : ℝ} (hq : (q : ℝ) ≤ Y)
    {x : ℕ} (hx : 0 < x) (hs : ⌊Y⌋₊.primesLE ∩ x.primeFactors = ∅) :
    IsUnit (x : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime, ← Nat.disjoint_primeFactors hx.ne' (NeZero.ne q)]
  refine (disjoint_iff_inter_eq_empty.mpr hs).symm.mono_right ?_
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
    (Nat.le_floor hq), (Nat.mem_primeFactors.mp hp).1⟩

private theorem drift_sum (N : ℕ) {β : ℝ} (hb : |β| ≤ 1 / 2) :
    ‖∑ x ∈ Ico 1 (N + 1), (𝐞 (β * x) : ℂ)‖ ≤ 2 * N / (1 + |β| * N) := by
  have he := geometric_bound β (show 1 ≤ N + 1 by omega)
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rwa [abs_one])] at he
  have hf : ‖∑ x ∈ Ico 1 (N + 1), (𝐞 (β * x) : ℂ)‖ ≤ N := by
    simpa [Nat.card_Ico] using norm_sum_le (Ico 1 (N + 1)) (fun x => (𝐞 (β * x) : ℂ))
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) N)]

private theorem combine (N : ℕ) (Y θ : ℝ) (r : ℚ) [NeZero r.den]
    (hq : (r.den : ℝ) ≤ Y) (hb : |θ - r| ≤ 1 / 2)
    (V E : ℝ) (hv : 0 ≤ V)
    (h : ∀ u : ZMod r.den, IsUnit u →
      ‖(∑ x ∈ rough N Y with ((x : ℕ) : ZMod r.den) = u, (𝐞 ((θ - r) * x) : ℂ)) -
        (V : ℂ) * ∑ x ∈ Ico 1 (N + 1), (𝐞 ((θ - r) * x) : ℂ)‖ ≤ E) :
    ‖∑ n ∈ rough N Y, (𝐞 (θ * n) : ℂ)‖ ≤
      V * (2 * N / (1 + |θ - r| * N)) + r.den.totient * E := by
  let Z := (V : ℂ) * ∑ x ∈ Ico 1 (N + 1), (𝐞 ((θ - r) * x) : ℂ)
  let ψ := fun u : ZMod r.den => ZMod.stdAddChar (u * (r.num : ZMod r.den))
  let F := fun u : ZMod r.den =>
    ∑ x ∈ rough N Y with ((x : ℕ) : ZMod r.den) = u, (𝐞 ((θ - r) * x) : ℂ)
  have he : (∑ n ∈ rough N Y, (𝐞 (θ * n) : ℂ)) =
      ∑ u : (ZMod r.den)ˣ, ψ u * F u := by
    have hm (n : ℕ) (hn : n ∈ rough N Y) :
        (n : ZMod r.den) ∈ univ.image (Units.val : (ZMod r.den)ˣ → _) := by
      obtain ⟨hn', hs⟩ := mem_filter.mp hn
      obtain ⟨u, hu⟩ := sift_unit hq (mem_Ico.mp hn').1 hs
      exact mem_image.mpr ⟨u, mem_univ _, hu⟩
    rw [← sum_fiberwise_of_maps_to hm, sum_image Units.val_injective.injOn]
    refine sum_congr rfl fun u _ => ?_
    unfold F ψ
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [split_phase θ r x, (mem_filter.mp hx).2, mul_comm (r.num : ZMod r.den)]
  have ht : ‖∑ u : (ZMod r.den)ˣ, ψ u‖ ≤ 1 := by
    have he := norm_ramanujanSum_le_gcd (n := r.den) r.num
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, r.reduced.gcd_eq_one, Nat.cast_one] at he
    exact he
  rw [he]
  refine (norm_le_norm_sub_add _ ((∑ u : (ZMod r.den)ˣ, ψ u) * Z)).trans ?_
  rw [add_comm, norm_mul]
  refine add_le_add (by
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
    unfold Z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (drift_sum N hb) hv) ?_
  rw [sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun u _ => ?_)).trans
    (show ∑ _ : (ZMod r.den)ˣ, E ≤ (r.den.totient : ℝ) * E from
      by simp [ZMod.card_units_eq_totient]))
  rw [← mul_sub, norm_mul, show ‖ψ u‖ = 1 from AddChar.norm_apply .., one_mul]
  exact h u u.isUnit

/-- There exist absolute constants `a > 1` and `L > 0` for the bound below on the Fourier sum
over positive `Y`-rough numbers through `N` at every natural order `k`. Assume `r` is rational
with `r.den ≤ Y` and `|θ-r| ≤ 1/2`. The leading term contains the factors `1/φ(r.den)` from
the Ramanujan sum and `1/(1 + |θ-r| N)` from the drift. -/
public theorem rough_small :
    ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ (N k : ℕ) (Y θ : ℝ) (r : ℚ),
    (r.den : ℝ) ≤ Y → |θ - r| ≤ 1 / 2 →
    ‖∑ n ∈ rough N Y, (𝐞 (θ * n) : ℂ)‖ ≤
      (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) / r.den.totient *
        (2 * N / (1 + |θ - r| * N)) +
      L / a ^ k * (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) * N +
      (r.den : ℝ) ^ 2 * (Y ^ (2 * k + 4)) ^ 2 * (2 + 2 * Real.pi * |θ - r| * N) := by
  obtain ⟨a, L, ha, hl, h⟩ := sifted_progression
  refine ⟨a, L, ha, hl, ?_⟩
  intro N k Y θ r hq hb
  let : NeZero r.den := ⟨r.den_ne_zero⟩
  have hs : 0 ≤ (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) := (Real.exp_pos _).le.trans
    (survival_bounds _ (fun _ hp => (Nat.mem_primesLE.mp hp).2)).1
  have ht : (0 : ℝ) < r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
  have hf (u : ZMod r.den) (hu : IsUnit u) :=
    h 1 (N + 1) (by decide) (Nat.le_add_left ..) u hu (θ - r) Y hq k
  simp only [Nat.add_sub_cancel] at hf
  refine (combine N Y θ r hq hb _ _ (by positivity) hf).trans ?_
  rw [add_assoc, mul_add]
  refine add_le_add le_rfl (add_le_add (by field_simp; exact le_rfl) ?_)
  have hu : (r.den.totient : ℝ) ≤ r.den := by exact_mod_cast Nat.totient_le r.den
  refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) (le_of_eq ?_)
  ring

end MathlibExt.NumberTheory.PrimeClosure
