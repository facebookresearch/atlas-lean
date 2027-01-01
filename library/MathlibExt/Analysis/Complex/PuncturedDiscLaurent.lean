/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Laurent series with finite principal part convergent on the punctured unit disc

A formal Laurent series `A : LaurentSeries ℂ` has a principal part with finitely many terms by
construction (its support is bounded below). It *converges on the punctured unit disc*
(`LaurentSeries.ConvergesOnPuncturedUnitDisc A`) if `∑ₙ ‖Aₙ‖ rⁿ` converges for every
`0 < r < 1`; then `∑' n : ℤ, A.coeff n * w ^ n` converges absolutely for `0 < ‖w‖ < 1`.

This file proves:

* convergence on the punctured disc is the same as summability of `∑ₙ Aₙ wⁿ` at every point of
  the punctured disc (`LaurentSeries.convergesOnPuncturedUnitDisc_iff_summable`);
* closure under `+`, `-`, subtraction and `HahnSeries.single`, with the sum of a monomial;
* the coefficients are unique: if the sum vanishes on the punctured disc, the series is `0`
  (`LaurentSeries.ConvergesOnPuncturedUnitDisc.eq_zero_of_tsum_eq_zero`,
  `LaurentSeries.ConvergesOnPuncturedUnitDisc.ext_of_tsum_eq`).

Uniqueness is reduced to the uniqueness of power series coefficients
(`HasFPowerSeriesAt.eq_zero`) after multiplication by `w ^ m`. Products, and the link with
main's `ModularCurve.RealL`, are in
`MathlibExt.NumberTheory.ModularForms.ModularPolynomial.RealLUnique`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). Used in Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 19, in the proof of Theorem 19.17, p. 9.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace LaurentSeries

/-- A Laurent series `A : LaurentSeries ℂ` (finite principal part by construction) *converges
on the punctured unit disc* if `∑ₙ ‖Aₙ‖ rⁿ` is summable for every `0 < r < 1`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
def ConvergesOnPuncturedUnitDisc (A : LaurentSeries ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℤ => ‖A.coeff n‖ * r ^ n

variable {A B : LaurentSeries ℂ}

/-- For a Laurent series convergent on the punctured unit disc and `‖w‖ < 1`, the series
`∑ₙ ‖Aₙ wⁿ‖` converges. The punctured-disc statement for `0 < ‖w‖ < 1` is the special case
`w ≠ 0`. At `w = 0` only the `n = 0` term can be nonzero, since `0 ^ n = 0` for `n ≠ 0`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.summable_norm (hA : A.ConvergesOnPuncturedUnitDisc)
    {w : ℂ} (hw1 : ‖w‖ < 1) : Summable fun n : ℤ => ‖A.coeff n * w ^ n‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [Finset.mem_singleton] at hn
    simp [zero_zpow n hn]
  · simpa only [norm_mul, norm_zpow] using hA ‖w‖ (norm_pos_iff.mpr hw0) hw1

/-- A Laurent series converges on the punctured unit disc if and only if `∑ₙ Aₙ wⁿ` is summable
for every `w` with `0 < ‖w‖ < 1` (over `ℂ` summability is absolute summability).

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem convergesOnPuncturedUnitDisc_iff_summable :
    A.ConvergesOnPuncturedUnitDisc ↔
      ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → Summable fun n : ℤ => A.coeff n * w ^ n := by
  refine ⟨fun hA w _ hw1 => (hA.summable_norm hw1).of_norm, fun h r hr0 hr1 => ?_⟩
  have hw0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hw1 : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hs := summable_norm_iff.mpr (h r hw0 hw1)
  simpa only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le] using hs

/-- The sum of two Laurent series convergent on the punctured unit disc is one.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.add (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc) : (A + B).ConvergesOnPuncturedUnitDisc := by
  intro r hr0 hr1
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (zpow_pos hr0 n).le)
    (fun n => ?_) ((hA r hr0 hr1).add (hB r hr0 hr1))
  rw [← add_mul, HahnSeries.coeff_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_pos hr0 n).le

/-- The negative of a Laurent series convergent on the punctured unit disc is one.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.neg (hA : A.ConvergesOnPuncturedUnitDisc) :
    (-A).ConvergesOnPuncturedUnitDisc := by
  intro r hr0 hr1
  simpa only [HahnSeries.coeff_neg, norm_neg] using hA r hr0 hr1

/-- The difference of two Laurent series convergent on the punctured unit disc is one.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.sub (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc) : (A - B).ConvergesOnPuncturedUnitDisc := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- A monomial `HahnSeries.single n₀ c` converges on the punctured unit disc.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem convergesOnPuncturedUnitDisc_single (n₀ : ℤ) (c : ℂ) :
    ConvergesOnPuncturedUnitDisc (HahnSeries.single n₀ c : LaurentSeries ℂ) := by
  intro r _ _
  refine summable_of_ne_finset_zero (s := {n₀}) fun n hn => ?_
  rw [Finset.mem_singleton] at hn
  rw [HahnSeries.coeff_single_of_ne hn, norm_zero, zero_mul]

/-- The sum of the monomial `HahnSeries.single n₀ c` at `w` is `c * w ^ n₀`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem tsum_coeff_single_mul_zpow (n₀ : ℤ) (c w : ℂ) :
    ∑' n : ℤ, (HahnSeries.single n₀ c : LaurentSeries ℂ).coeff n * w ^ n = c * w ^ n₀ := by
  rw [← tsum_ite_eq n₀ (fun _ => c * w ^ n₀)]
  refine tsum_congr fun n => ?_
  by_cases h : n = n₀
  · subst h
    simp
  · simp [HahnSeries.coeff_single_of_ne h, h]

/-- **Uniqueness of Laurent coefficients.** If a Laurent series convergent on the punctured unit
disc has sum `0` at every `w` with `0 < ‖w‖ < 1`, it is `0`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). The proof multiplies by `w ^ m` and uses the uniqueness of power series
coefficients. -/
theorem ConvergesOnPuncturedUnitDisc.eq_zero_of_tsum_eq_zero
    (hA : A.ConvergesOnPuncturedUnitDisc)
    (h : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ∑' n : ℤ, A.coeff n * w ^ n = 0) : A = 0 := by
  set m : ℕ := (-A.order).toNat with hmdef
  have hm : ∀ n : ℤ, n < -(m : ℤ) → A.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-A.order); omega)
  set a : ℕ → ℂ := fun k => A.coeff ((k : ℤ) - m) with ha
  set p := FormalMultilinearSeries.ofScalars ℂ a with hp
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - m := fun k l hkl => by
    simp only at hkl
    omega
  have hrange : ∀ n : ℤ, (∀ k : ℕ, (k : ℤ) - m ≠ n) → A.coeff n = 0 := fun n hn => by
    refine hm n ?_
    by_contra hc
    exact hn (n + m).toNat (by omega)
  -- the radius of `p` is at least `1/2`
  have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    have hs := (hA (1 / 2) (by norm_num) (by norm_num)).comp_injective hinj
    have hs2 := hs.mul_left (((1 : ℝ) / 2) ^ m)
    refine hs2.congr fun k => ?_
    simp only [Function.comp_apply, hp, FormalMultilinearSeries.ofScalars_norm, ha,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2
    ring
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simp) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  -- the sum of `p` vanishes on a punctured neighbourhood of `0`
  have hzero : ∀ y : ℂ, y ≠ 0 → ‖y‖ < 1 / 2 → p.sum y = 0 := by
    intro y hy0 hy1
    have hy1' : ‖y‖ < 1 := by linarith
    have hsum : p.sum y = ∑' k : ℕ, a k * y ^ k := by
      rw [FormalMultilinearSeries.sum]
      simp only [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hlaur := h y hy0 hy1'
    rw [← (hinj.tsum_eq (f := fun n : ℤ => A.coeff n * y ^ n) fun n hn => ?_)] at hlaur
    · rw [hsum]
      have e : ∀ k : ℕ, a k * y ^ k =
          y ^ (m : ℤ) * (A.coeff ((k : ℤ) - m) * y ^ ((k : ℤ) - m)) := by
        intro k
        rw [ha, mul_left_comm, ← zpow_add₀ hy0, ← zpow_natCast]
        congr 2
        ring
      simp only [e]
      rw [tsum_mul_left, hlaur, mul_zero]
    · by_contra hc
      exact hn (by
        change A.coeff n * y ^ n = 0
        rw [hrange n fun k hk => hc ⟨k, hk⟩, zero_mul])
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p.sum z = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz hz0
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hzero z hz0 hz
  have hev0 := (hball.analyticAt.frequently_zero_iff_eventually_zero).mp hev.frequently
  have hp0 : p = 0 := (hball.hasFPowerSeriesAt.congr hev0).eq_zero
  ext n
  rw [HahnSeries.coeff_zero]
  by_cases hn : n < -(m : ℤ)
  · exact hm n hn
  · have hk := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q (n + m).toNat) hp0
    simp only [FormalMultilinearSeries.zero_apply] at hk
    have hk' := (FormalMultilinearSeries.ofScalars_eq_zero ℂ (c := a) _).mp hk
    rw [ha] at hk'
    simp only at hk'
    rw [show ((n + m).toNat : ℤ) - m = n by omega] at hk'
    exact hk'

/-- **Uniqueness of Laurent coefficients**, two-series form: two Laurent series convergent on the
punctured unit disc with the same sum at every `w` with `0 < ‖w‖ < 1` are equal.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.ext_of_tsum_eq (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc)
    (h : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 →
      ∑' n : ℤ, A.coeff n * w ^ n = ∑' n : ℤ, B.coeff n * w ^ n) : A = B := by
  refine sub_eq_zero.mp ((hA.sub hB).eq_zero_of_tsum_eq_zero fun w hw0 hw1 => ?_)
  simp only [HahnSeries.coeff_sub, sub_mul]
  rw [((hA.summable_norm hw1).of_norm).tsum_sub ((hB.summable_norm hw1).of_norm),
    h w hw0 hw1, sub_self]

end LaurentSeries
