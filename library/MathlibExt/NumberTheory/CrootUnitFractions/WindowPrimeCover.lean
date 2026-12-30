/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.FiberConcentration
public import MathlibExt.NumberTheory.CrootUnitFractions.TwoWindowValues
public import MathlibExt.NumberTheory.CrootUnitFractions.WindowFiberMass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.InvLog

/-!
# Covering the prime factors by at most two window integers

Regularity and a small number of missed denominators give a large reciprocal fiber for
each prime. Every corresponding window integer is heavy, so at most two are needed.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem eventually_heavy_threshold : ∀ᶠ L : ℝ in atTop,
    7 ≤ ⌊L⌋₊ ∧ exp 1 * (0.365 * L) ≤ ((⌊L⌋₊ - 7 : ℕ) : ℝ) + log ((200 * exp 9 * L)⁻¹) := by
  filter_upwards [eventually_ge_atTop (100000 : ℝ),
    isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 0.001)] with L hL hsmall
  have hpos : 0 < L := by linarith
  have hf : 7 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
  refine ⟨hf, ?_⟩
  have hlog : log L ≤ 0.001 * L := by
    simp only [id_eq, norm_eq_abs, abs_of_pos hpos] at hsmall
    exact (le_abs_self _).trans hsmall
  have hlog200 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)
  have he : exp 1 * 0.365 ≤ 0.993 := by linarith [exp_one_lt_d9]
  rw [Nat.cast_sub hf, log_inv, log_mul (by positivity) hpos.ne',
    log_mul (by norm_num : (200 : ℝ) ≠ 0) (exp_pos 9).ne', log_exp, ← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right he hpos.le, Nat.lt_floor_add_one L]

private theorem eventually_window_scale : ∀ᶠ B : ℕ in atTop,
    1 < B ∧ 0 < log (log B) ∧ 400 * log (log B) ≤ B := by
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, hg.eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually
      (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 400))] with B hB hL hsmall
  have hpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hB)
  have hl : 0 < log (B : ℝ) := log_pos (by exact_mod_cast hB)
  simp only [id_eq, norm_eq_abs, abs_of_pos hpos, abs_of_pos hl] at hsmall
  exact ⟨hB, hL, by linarith [log_le_sub_one_of_pos hl]⟩

/-- At all sufficiently large `B`, if at most `B^111` members of a regular admissible family
miss an integer window of diameter at most `B^105`, each prime in the family divides some
window integer carrying prime mass at least `0.365 * log log B` from that family. -/
public theorem eventually_heavy_multiple_per_prime : ∀ᶠ B : ℕ in atTop,
    ∀ (E : Finset ℕ) (W : Finset ℤ), (∀ n ∈ E, AdmissibleDenominator B n) → HasRegularFibers B E →
      (missed E W).card ≤ B ^ 111 → (∀ w ∈ W, ∀ x ∈ W, (w-x).natAbs ≤ B ^ 105) →
      ∀ q ∈ familyPrimes E, ∃ w ∈ W, (q : ℤ) ∣ w ∧
        0.365 * log (log B) ≤ ∑ p ∈ primeSupportAt (familyPrimes E) w, (p : ℝ)⁻¹ := by
  have hg : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_window_scale, hg.eventually eventually_heavy_threshold]
    with B ⟨hB, hL, hscale⟩ ⟨hfl, hweight⟩
  intro E W hE hreg hmiss hdiam q hq
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (familyPrimes_subset hE hq)
  let L := log (log (B : ℝ))
  let μ := (200 * exp 9 * L)⁻¹
  let A := μ / q
  let H := (E.filter (q ∣ ·)).filter (fun n : ℕ ↦ ∃ w ∈ W, (n : ℤ) ∣ w)
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hμ : 0 < μ := inv_pos.mpr (mul_pos (by positivity) hL)
  have hA : 0 < A := div_pos hμ hq₀
  have hqA : (q : ℝ) * A = μ := by dsimp only [A]; field_simp
  have hm : A * exp 9 < ∑ n ∈ H, (n : ℝ)⁻¹ := by
    apply lt_of_eq_of_lt _ (retained_fiber_mass_gt (Nat.zero_lt_one.trans hB) hL hscale hE hreg
      hmiss hq)
    dsimp only [A, μ, L]
    field_simp
  have hsub : H ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
  have hcard : ⌊L⌋₊ - 7 + 7 ≤ ⌊log (log ((B ^ 140 : ℕ) : ℝ))⌋₊ := by
    rw [Nat.sub_add_cancel hfl]
    exact Nat.floor_mono (log_le_log (log_pos (by exact_mod_cast hB))
      (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_self_pow (by decide) B))))
  obtain ⟨w, hw, hqw, hmass⟩ := exists_window_multiple_with_prime_mass (k := ⌊L⌋₊ - 7)
    hB hpr hle hA Finset.Subset.rfl (fun n hn ↦ (hE n (hsub hn)).1)
    (fun n hn p hp ↦ mem_biUnion.mpr ⟨n, hsub hn, hp⟩)
    (fun n hn ↦ ⟨(mem_filter.mp (mem_filter.mp hn).1).2, (hE n (hsub hn)).2.2.2.2.2,
      (hcard.trans_eq (hE n (hsub hn)).2.2.2.2.1.symm)⟩) hm (fun _ hn ↦ (mem_filter.mp hn).2) hdiam
  rw [hqA] at hmass
  exact ⟨w, hw, hqw, le_of_mul_le_mul_left (hweight.trans hmass) (exp_pos 1)⟩

/-- Let `W` be a window of diameter at most `B^105`. If at most `B^111` denominators of a
regular admissible family miss `W`, at most two heavy integers in `W` cover every prime in
the family for all sufficiently large `B`. Each selected integer carries at least
`0.365 * log log B` of reciprocal mass on its divisors in the family's prime support. -/
public theorem eventually_two_integer_prime_cover : ∀ᶠ B : ℕ in atTop,
    ∀ (E : Finset ℕ) (W : Finset ℤ), (∀ n ∈ E, AdmissibleDenominator B n) → HasRegularFibers B E →
      (missed E W).card ≤ B ^ 111 → (∀ w ∈ W, ∀ x ∈ W, (w-x).natAbs ≤ B ^ 105) →
      ∃ V ⊆ W, V.card ≤ 2 ∧ (∀ q ∈ familyPrimes E, ∃ w ∈ V, (q : ℤ) ∣ w) ∧
        ∀ w ∈ V, 0.365 * log (log B) ≤ ∑ p ∈ primeSupportAt (familyPrimes E) w, (p : ℝ)⁻¹ := by
  classical
  filter_upwards [eventually_heavy_multiple_per_prime, eventually_at_most_two_heavy_integers]
    with B hcover htwo
  intro E W hE hr hm hd
  let V := W.filter fun w ↦ 0.365 * log (log B) ≤ ∑ p ∈ primeSupportAt (familyPrimes E) w, (p : ℝ)⁻¹
  have hsub : V ⊆ W := filter_subset _ _
  have hv (w) (hw : w ∈ V) := (mem_filter.mp hw).2
  refine ⟨V, hsub, htwo _ _ (familyPrimes_subset hE)
    (fun w hw x hx ↦ hd w (hsub hw) x (hsub hx)) hv, ?_, hv⟩
  intro q hq
  obtain ⟨w, hw, hqw, hbig⟩ := hcover E W hE hr hm hd q hq
  exact ⟨w, mem_filter.mpr ⟨hw, hbig⟩, hqw⟩

end MathlibExt.NumberTheory.CrootUnitFractions
