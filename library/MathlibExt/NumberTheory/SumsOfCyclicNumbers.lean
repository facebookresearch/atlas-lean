/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import MathlibExt.NumberTheory.OppermannCyclicNumbers
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.CyclicNumberGaps
import MathlibExt.NumberTheory.FareyRankTwoDivPeriod
import MathlibExt.NumberTheory.PollackPomeranceSieve
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh
import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
import MathlibExt.NumberTheory.TotientSigmaDistribution

/-!
# Power sums of cyclic numbers

For every positive integral power, the sums over the first cyclic numbers and over cyclic numbers
up to a real cutoff have explicit asymptotic equivalents.

## References

* [J. E. Cohen, *Conjectures about Primes and Cyclic Numbers* (Theorem 1)][cohen2025cyclicNumbers]
-/

open Asymptotics Filter Finset Topology
noncomputable section

namespace MetaMathlibExt.CyclicPowerSums

open Real
open MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted
open MathlibExt.NumberTheory.FareyNumeratorWanted (card_coprime_Ioc_blocks)
open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshWanted (brun_titchmarsh)
open card_totient_sigma_ge_div_isBigO
open cyclicNumber_gap_isLittleO_of_riemannHypothesis (prime_cyclic infinite_cyclic)

open Classical in
private noncomputable abbrev C (x : ℝ) : ℕ := ((Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card
private noncomputable abbrev c (n : ℕ) : ℝ := Nat.nth IsCyclicNumber (n - 1)

open Classical in
/-- The inclusive cutoff corresponds to the strict count one step later. -/
private theorem count_eq (x : ℝ) : C x = Nat.count IsCyclicNumber (⌊x⌋₊ + 1) := by
  classical
  rw [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext m
  simp only [mem_filter, mem_Icc, mem_range]
  exact ⟨fun ⟨⟨_, hm⟩, hc⟩ ↦ ⟨by omega, hc⟩, fun ⟨hm, hc⟩ ↦ ⟨⟨hc.1, by omega⟩, hc⟩⟩

private theorem count_bounds {p : ℕ} (hp : IsCyclicNumber p) {x : ℝ} (hpx : (p : ℝ) ≤ x) :
    p ≤ c (C x) ∧ c (C x) ≤ x := by
  classical
  have hpn : p < ⌊x⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor hpx)
  have hlt := Nat.count_strict_mono hp hpn
  rw [← count_eq] at hlt
  have hl : Nat.count IsCyclicNumber p ≤ C x - 1 := by omega
  have hlo : p ≤ Nat.nth IsCyclicNumber (C x - 1) := (Nat.count_le_iff_le_nth infinite_cyclic).mp hl
  have hu := Nat.nth_lt_of_lt_count (p := IsCyclicNumber) (n := ⌊x⌋₊ + 1)
    (k := C x - 1) (by rw [← count_eq]; omega)
  have hum : Nat.nth IsCyclicNumber (C x - 1) ≤ ⌊x⌋₊ := by omega
  exact ⟨by exact_mod_cast hlo, (Nat.cast_le.mpr hum).trans (Nat.floor_le
      ((Nat.cast_nonneg p).trans hpx))⟩

/-- Every relative interval ending at a large cutoff contains a prime, hence a cyclic number. -/
private theorem last_equiv_self : (fun x ↦ c (C x)) ~[atTop] (fun x : ℝ ↦ x) := by
  apply isEquivalent_of_tendsto_one
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Nat.eventually_exists_prime_mem_Ioc_sub (sub_pos.mpr ha),
      eventually_gt_atTop (0 : ℝ)] with x ⟨p, hp, hl, hu⟩ hx
    apply (lt_div_iff₀ hx).mpr
    have h := (count_bounds (prime_cyclic hp) hu).1
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h := (count_bounds (prime_cyclic Nat.prime_two) (by simpa using hx)).2
    exact lt_of_le_of_lt ((div_le_one (by linarith : 0 < x)).mpr h) hb

private theorem fourth (k : ℕ) :
    (fun x : ℝ ↦ C x * c (C x) ^ k / (k + 1)) ~[atTop]
      (fun x ↦ C x * x ^ k / (k + 1)) :=
  ((IsEquivalent.refl (u := fun x : ℝ ↦ (C x : ℝ))).mul (last_equiv_self.pow k)).div
    (IsEquivalent.refl (u := fun _ : ℝ ↦ (k : ℝ) + 1))

private noncomputable abbrev L (x : ℝ) := Real.log (Real.log (Real.log x))

private theorem corr (γ : ℝ) : (fun x : ℝ ↦ 1 - γ / L x) ~[atTop] (fun _ ↦ (1 : ℝ)) := by
  apply (isEquivalent_const_iff_tendsto one_ne_zero).mpr
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hL :
    Tendsto (fun x ↦ γ / L x) atTop (𝓝 0))

private theorem fifth_iff_count (C : ℝ → ℕ) (γ : ℝ) (k : ℕ) :
    ((fun x : ℝ ↦ C x * x ^ k / (k + 1)) ~[atTop]
      (fun x ↦ x ^ (k + 1) / ((k + 1) * Real.exp γ * L x) * (1 - γ / L x))) ↔
    ((fun x : ℝ ↦ (C x : ℝ)) ~[atTop] (fun x ↦ x / (Real.exp γ * L x))) := by
  let w : ℝ → ℝ := fun x ↦ x ^ k / (k + 1)
  let u : ℝ → ℝ := fun x ↦ x / (Real.exp γ * L x)
  let c : ℝ → ℝ := fun x ↦ C x
  let r : ℝ → ℝ := fun x ↦ 1 - γ / L x
  have hform : (fun x : ℝ ↦ C x * x ^ k / (k + 1)) = c * w := by
    ext x; dsimp [c, w]; ring
  have hmain : (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1) * Real.exp γ * L x) * (1 - γ / L x)) =
      (u * w) * r := by
    ext x; simp only [u, w, r, Pi.mul_apply, pow_succ, div_eq_mul_inv, mul_inv_rev]; ring
  have hr : (u * w) * r ~[atTop] (u * w) := by
    have h : (u * w) * r ~[atTop] (u * w) * 1 :=
      (IsEquivalent.refl (u := u * w) (l := atTop)).mul (corr γ)
    simpa only [mul_one] using h
  rw [hform, hmain]
  constructor
  · intro h
    have hh := (h.trans hr).div (IsEquivalent.refl (u := w))
    have he (f : ℝ → ℝ) : (f * w / w) =ᶠ[atTop] f := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_div_cancel_right₀ (f x) (show w x ≠ 0 by dsimp [w]; positivity)
    exact (hh.congr_left (he c)).congr_right (he u)
  · intro h
    exact (h.mul (IsEquivalent.refl (u := w))).trans hr.symm

private noncomputable abbrev A (x : ℝ) : ℝ := C x
private noncomputable abbrev mainCount (a x : ℝ) : ℝ := x / (a * L x)
open Classical in
private noncomputable abbrev S (k : ℕ) (x : ℝ) :=
  ∑ m ∈ (Icc 1 ⌊x⌋₊).filter IsCyclicNumber, (m : ℝ) ^ k

private theorem Ltop : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem logScale {u : ℝ} (hu : 0 < u) :
    (fun x : ℝ ↦ L (u * x)) ~[atTop] L := by
  have h : (fun x : ℝ ↦ Real.log (u * x)) ~[atTop] Real.log := by
    apply (IsEquivalent.refl (u := Real.log)).const_add_of_norm_tendsto_atTop
      (c := Real.log u) (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop) |>.congr_left
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.log_mul hu.ne' hx.ne').symm
  exact (h.log Real.tendsto_log_atTop).log (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem scaled_count {a : ℝ} (h : A ~[atTop] mainCount a)
    {u : ℝ} (hu : 0 < u) : Tendsto (fun x : ℝ ↦ A (u * x) / A x) atTop (𝓝 u) := by
  classical
  have hc := h.comp_tendsto (tendsto_id.const_mul_atTop hu)
  have hl := logScale hu
  have hform : (fun x ↦ mainCount a (u * x)) ~[atTop] (fun x ↦ u * mainCount a x) := by
    have hs := (IsEquivalent.refl (u := fun x : ℝ ↦ u * x) (l := atTop)).div
      ((IsEquivalent.refl (u := fun _ : ℝ ↦ a)).mul hl)
    exact hs.congr_right (Eventually.of_forall fun x ↦ by dsimp [mainCount]; ring)
  have hf : (fun x ↦ A (u * x)) ~[atTop] (fun x ↦ u * A x) :=
    hc.trans (hform.trans ((IsEquivalent.refl (u := fun _ : ℝ ↦ u)).mul h.symm))
  have he : ∀ᶠ x in atTop, A x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hC := Nat.count_strict_mono (prime_cyclic Nat.prime_two) (n := ⌊x⌋₊ + 1)
      (Nat.lt_succ_of_le (Nat.le_floor (by simpa using hx)))
    rw [← count_eq] at hC
    exact_mod_cast (Nat.zero_lt_of_lt hC).ne'
  apply ((hf.div (IsEquivalent.refl (u := A))).congr_right (v := (fun x ↦ u * A x) / A)
    (he.mono fun x hx ↦ mul_div_cancel_right₀ u hx)).tendsto_const

open MeasureTheory

private theorem amono : Monotone A := by
  classical
  intro x y hxy
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono hxy)))

private theorem apos {x : ℝ} (hx : 1 ≤ x) : 0 < A x := by
  classical
  apply Nat.cast_pos.mpr
  apply card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hx)⟩,
    by simp [IsCyclicNumber]⟩⟩

/-- After scaling to the unit interval, monotonicity bounds the normalized counts by one. -/
private theorem normalized_integral {a : ℝ} (h : A ~[atTop] mainCount a) (j : ℕ) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, t ^ j * (A (t * x) / A x)) atTop
      (𝓝 (1 / ((j : ℝ) + 2))) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hI := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun x t : ℝ ↦ t ^ j * (A (t * x) / A x)) (f := fun t : ℝ ↦ t ^ (j + 1))
    (l := atTop) (fun _ ↦ (1 : ℝ))
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun t ↦ t ^ j * (A (t * x) / A x)) μ :=
    ((measurable_id.pow_const _).mul
      ((amono.measurable.comp (measurable_id.mul_const x)).div_const _)).aestronglyMeasurable
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ᵐ t ∂μ, ‖t ^ j * (A (t * x) / A x)‖ ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hAx := apos hx
    have hr : A (t * x) / A x ≤ 1 := (div_le_one hAx).mpr
      (amono (mul_le_of_le_one_left (by linarith) ht.2))
    have hn : 0 ≤ A (t * x) / A x := div_nonneg (Nat.cast_nonneg _) hAx.le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 _) hn)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht.2) hn).trans (by simpa using hr)
  have hpt : ∀ᵐ t ∂μ, Tendsto (fun x ↦ t ^ j * (A (t * x) / A x)) atTop (𝓝 (t ^ (j + 1))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    simpa only [pow_succ] using (scaled_count h ht.1).const_mul (t ^ j)
  have lim := hI (Eventually.of_forall hmeas) hbound (by dsimp [μ]; exact integrable_const _) hpt
  have hval : (∫ t in (0 : ℝ)..1, t ^ (j + 1)) = 1 / ((j : ℝ) + 2) := by
    rw [integral_pow]; push_cast; simp; ring
  rw [← hval, intervalIntegral.integral_of_le zero_le_one]
  simpa only [intervalIntegral.integral_of_le zero_le_one] using lim

private theorem abel_identity (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    S (j + 1) x = x ^ (j + 1) * A x - ((j : ℝ) + 1) * ∫ t in (0 : ℝ)..x, t ^ j * A t := by
  classical
  let w (n : ℕ) : ℝ := if IsCyclicNumber n then 1 else 0
  have hset (t : ℝ) : ((Icc 0 ⌊t⌋₊).filter IsCyclicNumber) =
      (Icc 1 ⌊t⌋₊).filter IsCyclicNumber := by
    ext m
    simp only [mem_filter, mem_Icc, zero_le, true_and]
    exact ⟨fun ⟨hm, hc⟩ ↦ ⟨⟨hc.1, hm⟩, hc⟩, fun ⟨hm, hc⟩ ↦ ⟨hm.2, hc⟩⟩
  have hsum (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, w n) = A t := by
    simp only [w, sum_boole, hset, A, C]
  have hw : (∑ n ∈ Icc 0 ⌊x⌋₊, (n : ℝ) ^ (j + 1) * w n) = S (j + 1) x := by
    simp only [w, mul_ite, mul_one, mul_zero, ← sum_filter, hset, S]
  have hd : deriv (fun t : ℝ ↦ t ^ (j + 1)) = fun t ↦ ((j : ℝ) + 1) * t ^ j := by
    ext t; simp
  have id := sum_mul_eq_sub_integral_mul (f := fun t : ℝ ↦ t ^ (j + 1)) w hx
    (fun t _ ↦ differentiableAt_pow _)
        (by rw [hd]; exact (by fun_prop : Continuous _).integrableOn_Icc)
  simp only [hw, hsum, hd, ← intervalIntegral.integral_of_le hx, mul_assoc,
    intervalIntegral.integral_const_mul] at id
  exact id

/-- Abel summation transfers regular variation of the count to the weighted sum. -/
private theorem moment {a : ℝ} (h : A ~[atTop] mainCount a) (j : ℕ) :
    S (j + 1) ~[atTop] (fun x : ℝ ↦ A x * x ^ (j + 1) / ((j : ℝ) + 2)) := by
  let I (x : ℝ) := ∫ t in (0 : ℝ)..1, t ^ j * (A (t * x) / A x)
  have hI : Tendsto I atTop (𝓝 (1 / ((j : ℝ) + 2))) := normalized_integral h j
  have hr : Tendsto (fun x ↦ (1 - ((j : ℝ) + 1) * I x) * ((j : ℝ) + 2)) atTop (𝓝 1) := by
    convert ((tendsto_const_nhds (x :=
        (1 : ℝ))).sub (hI.const_mul ((j : ℝ) + 1))).mul_const ((j : ℝ) + 2) using 2
    field_simp; ring
  apply isEquivalent_of_tendsto_one
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hAx := apos hx
  have hchange := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ ↦ t ^ j * A t) hx0.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hchange
  have hint : x ^ j * (A x * I x) = x⁻¹ * ∫ t in (0 : ℝ)..x, t ^ j * A t := by
    rw [← hchange]
    dsimp [I]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [mul_pow]
    field_simp [hAx.ne']
  change _ = S (j + 1) x / _
  rw [abel_identity j hx0.le]
  field_simp [hx0.ne', hAx.ne'] at hint ⊢
  rw [← hint]
  ring

private theorem cyclicNth_tendsto : Tendsto c atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono infinite_cyclic).tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1))

private theorem count_nth {n : ℕ} (hn : 0 < n) : C (c n) = n := by
  classical
  rw [count_eq]; simp only [c, Nat.floor_natCast, Nat.count_nth_succ_of_infinite infinite_cyclic]
  omega

private theorem sum_at_n {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ i ∈ Icc 1 n, c i ^ k) = S k (c n) := by
  classical
  simp only [c, S, Nat.floor_natCast]
  apply sum_bij (fun i _ ↦ Nat.nth IsCyclicNumber (i - 1))
  · intro i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.nth_mem_of_infinite infinite_cyclic _).1,
      Nat.nth_monotone infinite_cyclic (Nat.sub_le_sub_right (mem_Icc.mp hi).2 1)⟩,
      Nat.nth_mem_of_infinite infinite_cyclic _⟩
  · intro i hi j hj he
    have he' := (Nat.nth_strictMono infinite_cyclic).injective he
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    omega
  · intro m hm
    obtain ⟨hmb, hmc⟩ := mem_filter.mp hm
    have ht := (Nat.count_monotone IsCyclicNumber) (mem_Icc.mp hmb).2
    rw [Nat.count_nth_of_infinite infinite_cyclic] at ht
    refine ⟨Nat.count IsCyclicNumber m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [Nat.nth_count hmc]
  · intros; rfl

private theorem count_tendsto : Tendsto A atTop atTop := by
  apply amono.tendsto_atTop_atTop
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (max b 0)
  have hpos : 0 < n := by exact_mod_cast ((le_max_right b 0).trans_lt hn)
  exact ⟨c n, by change b ≤ (C (c n) : ℝ); rw [count_nth hpos]; exact (le_max_left ..).trans hn.le⟩

private theorem L_count_equiv {a : ℝ} (ha : 0 < a) (h : A ~[atTop] mainCount a) :
    (fun x ↦ L (A x)) ~[atTop] L := by
  have ht := h.tendsto_atTop count_tendsto
  have hlog := h.log ht
  have h₁ : (fun x : ℝ ↦ Real.log (Real.log x)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h₂ : (fun x ↦ Real.log (L x)) =o[atTop] L := Real.isLittleO_log_id_atTop.comp_tendsto Ltop
  have h₃ : L =o[atTop] (fun x : ℝ ↦ Real.log (Real.log x)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hsm : (fun x ↦ Real.log a + Real.log (L x)) =o[atTop] Real.log :=
    (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))).add
      ((h₂.trans h₃).trans h₁)
  have hm : (fun x ↦ Real.log (mainCount a x)) ~[atTop] Real.log := by
    apply (IsEquivalent.refl.sub_isLittleO hsm).congr_left
    filter_upwards [eventually_gt_atTop (0 : ℝ), Ltop.eventually_gt_atTop 0] with x hx hL
    simp [mainCount, Real.log_div hx.ne' (mul_pos ha hL).ne', Real.log_mul ha.ne' hL.ne']
  exact ((hlog.trans hm).log Real.tendsto_log_atTop).log
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem nth_asymptotic {a : ℝ} (ha : 0 < a) (h : A ~[atTop] mainCount a) :
    c ~[atTop] (fun n : ℕ ↦ (n : ℝ) * a * L n) := by
  have he := (h.mul (IsEquivalent.refl (u := fun _ : ℝ ↦ a))).mul (L_count_equiv ha h)
  have hf : (fun x ↦ A x * a * L (A x)) ~[atTop] (fun x : ℝ ↦ x) := by
    apply he.congr_right
    filter_upwards [Ltop.eventually_gt_atTop 0] with x hx
    change x / (a * L x) * a * L x = x
    field_simp [ha.ne', hx.ne']
  apply (hf.symm.comp_tendsto cyclicNth_tendsto).congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (C (c n) : ℝ) * a * L (C (c n)) = _
  rw [count_nth hn]



private def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
open Classical in
private def R (s : Finset ℕ) (x : ℝ) : ℝ := ((Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ s, ¬p ∣ n)).card
private def mprod (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- Discarding or completing the last partial period bounds the count from both sides. -/
private theorem rough_sandwich {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {x : ℝ} (hx : 0 ≤ x) :
    (x - mprod s) * weight s ≤ R s x ∧ R s x ≤ (x + mprod s) * weight s := by
  classical
  let P := mprod s
  have hP : 0 < P := prod_pos fun p hp ↦ (hs p hp).pos
  have hPR : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have ht : ((P.totient : ℕ) : ℝ) = (P : ℝ) * weight s := by
    have h := congrArg (fun t : ℚ ↦ (t : ℝ)) (Nat.totient_eq_mul_prod_factors P)
    push_cast at h
    rw [show P.primeFactors = s from Nat.primeFactors_prod hs] at h
    exact h
  have he : R s x = (((Ioc 0 ⌊x⌋₊).filter P.Coprime).card : ℝ) := by
    apply congrArg (fun t : Finset ℕ ↦ (t.card : ℝ))
    ext n; simp only [mem_filter, mem_Icc, mem_Ioc, P, mprod, Nat.coprime_prod_left_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, by omega⟩, fun p hp ↦ (hs p hp).coprime_iff_not_dvd.mpr (h₃ p hp)⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, by omega⟩, fun p hp ↦ (hs p hp).coprime_iff_not_dvd.mp (h₃ p hp)⟩
  rw [he]
  let b := ⌊x / P⌋₊
  have hb : (b : ℝ) * P ≤ x := (le_div_iff₀ hPR).mp (Nat.floor_le (div_nonneg hx hPR.le))
  have hb' : x < ((b : ℝ) + 1) * P := (div_lt_iff₀ hPR).mp (Nat.lt_floor_add_one _)
  have hw : 0 ≤ weight s := (nonneg_of_mul_nonneg_right (ht ▸ Nat.cast_nonneg P.totient) hPR)
  have hbN : b * P ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hb)
  have hbN' : ⌊x⌋₊ ≤ (b + 1) * P := by
    apply Nat.cast_le.mp ((Nat.floor_le hx).trans (le_of_lt ?_))
    simpa only [Nat.cast_mul, Nat.cast_add_one] using hb'
  have blocks (m : ℕ) : ((Ioc 0 (m * P)).filter P.Coprime).card = m * P.totient := by
    simpa only [zero_add, Nat.mul_comm P m] using card_coprime_Ioc_blocks P 0 m
  constructor
  · calc
      _ ≤ (b : ℝ) * P.totient := by rw [ht]; nlinarith [mul_le_mul_of_nonneg_right hb'.le hw]
      _ = (((Ioc 0 (b * P)).filter P.Coprime).card : ℝ) := by rw [blocks, Nat.cast_mul]
      _ ≤ _ := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right hbN)))
  · calc
      _ ≤ (((Ioc 0 ((b + 1) * P)).filter P.Coprime).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right hbN')))
      _ = ((b : ℝ) + 1) * P.totient := by rw [blocks, Nat.cast_mul, Nat.cast_add_one]
      _ ≤ _ := by rw [ht]; nlinarith [mul_le_mul_of_nonneg_right hb hw]

private theorem mertens_weight : Tendsto (fun z : ℝ ↦ weight ⌊z⌋₊.primesLE * log z) atTop
    (𝓝 (exp (-eulerMascheroniConstant))) := by
  have H := tendsto_sum_log_inv_one_sub_inv_sub_log_log
  apply ((Real.continuous_exp.tendsto _).comp H.neg).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hf {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  simp only [Function.comp_apply, neg_sub, sum_neg_distrib, sub_neg_eq_add, exp_add,
      exp_log (log_pos hz)]
  rw [← Real.log_prod (fun p hp ↦ (hf (Nat.prime_of_mem_primesLE hp)).ne'),
    exp_log (prod_pos fun p hp ↦ hf (Nat.prime_of_mem_primesLE hp))]
  exact mul_comm ..


private def ap (p N : ℕ) := N.primesLE.filter (fun q ↦ q ≡ 1 [MOD p])
private noncomputable abbrev recip (s : Finset ℕ) := ∑ q ∈ s, (q : ℝ)⁻¹

/-- Brun–Titchmarsh bounds each dyadic block by a harmonic summand divided by the totient. -/
private lemma ap_dyadic {p : ℕ} (hp : p.Prime) (j : ℕ) :
    recip (ap p (p * 2 ^ j)) ≤ (4 / (p.totient * Real.log 2)) * harmonic j := by
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hφ : 0 < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction j with
  | zero =>
    have he : ap p p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro q hq
      obtain ⟨hq', heq⟩ := mem_filter.mp hq
      obtain ⟨hle, hqp⟩ := Nat.mem_primesLE.mp hq'
      rcases hle.eq_or_lt with rfl | hlt
      · have h := hp.one_lt
        simp [Nat.ModEq, Nat.mod_eq_of_lt h] at heq
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] at heq
        exact hqp.ne_one heq
    simp [he, recip]
  | succ j ih =>
    let n := p * 2 ^ j
    have hn : 0 < n := Nat.mul_pos hp.pos (by positivity)
    have hs : ap p n ⊆ ap p (n * 2) := filter_subset_filter _ (Nat.primesLE_mono (by omega))
    have hpn : p ≤ n := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have hcount := brun_titchmarsh (n * 2) p 1 (Nat.coprime_one_left _) hp.one_le (by omega)
    have hadd : recip (ap p (n * 2) \ ap p n) ≤ ((ap p (n * 2)).card : ℝ) * (n : ℝ)⁻¹ := by
      have hpt (q : ℕ) (h : q ∈ ap p (n * 2) \ ap p n) : (q : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
        have hq := mem_sdiff.mp h
        have hge : n < q := by
          by_contra! hle
          exact hq.2 (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE
              (mem_filter.mp hq.1).1⟩, (mem_filter.mp hq.1).2⟩)
        exact inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hge.le)
      apply (sum_le_card_nsmul _ _ _ hpt).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sdiff_subset (s :=
          ap p (n * 2)) (t := ap p n)))) (by positivity)
    have hbound : ((ap p (n * 2)).card : ℝ) * (n : ℝ)⁻¹ ≤ (4 / (p.totient * Real.log 2)) *
        ((j : ℝ) + 1)⁻¹ := by
      change (Nat.primeCountingMod (n * 2) p 1 : ℝ) * _ ≤ _
      have he : ((n * 2 : ℕ) : ℝ) / p = (2 : ℝ) ^ (j + 1) :=
          by dsimp [n]; push_cast; field_simp; ring
      rw [he, Real.log_pow, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat] at hcount
      apply (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans
      apply le_of_eq
      field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
    rw [show p * 2 ^ (j + 1) = n * 2 by dsimp [n]; ring, harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast,
      mul_add, Nat.cast_add_one, recip, ← sum_sdiff hs]
    linarith only [ih, hadd.trans hbound]

private theorem ap_recip_upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ p : ℕ, p.Prime →
    recip (ap p ⌊x⌋₊) ≤ K * log (log x) / p := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := 1 + (Real.log 2)⁻¹
  have hd : 1 ≤ d := by dsimp [d]; linarith [inv_pos.mpr hl]
  refine ⟨24 / Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (max (Real.log d) 1)]
    with x hx hlx hll p hp
  let N := ⌊x⌋₊
  let j := Nat.clog 2 N
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hj : 0 < j := Nat.clog_pos (by decide) (by omega)
  have hφ : 0 < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hφ2 : (p : ℝ) ≤ 2 * p.totient := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le,
        Nat.cast_one]; linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
  have hsub : ap p N ⊆ ap p (p * 2 ^ j) := filter_subset_filter _ (Nat.primesLE_mono
    ((Nat.le_pow_clog (by decide : 1 < 2) N).trans (Nat.le_mul_of_pos_left _ hp.pos)))
  have hjb : (j : ℝ) ≤ d * Real.log x := by
    rw [show j = ⌈Real.logb 2 N⌉₊ by simpa [j] using (Real.natCeil_logb_natCast 2 N).symm]
    have hNl : 0 ≤ Real.logb 2 N :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    apply (Nat.ceil_lt_add_one hNl).le.trans
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog := Real.log_le_log hN0 (Nat.floor_le (by linarith : 0 ≤ x))
    dsimp [d]; rw [Real.logb, div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hlog (inv_pos.mpr hl).le]
  have hH : (harmonic j : ℝ) ≤ 3 * log (log x) := by
    apply (harmonic_le_one_add_log j).trans
    have hlog := log_le_log (Nat.cast_pos.mpr hj) hjb
    rw [log_mul (by linarith) (by linarith)] at hlog
    change max (log d) 1 ≤ log (log x) at hll
    linarith [le_max_left (log d) 1, le_max_right (log d) 1]
  have hll0 : 0 ≤ log (log x) := log_nonneg hlx
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))).trans
  apply (ap_dyadic hp j).trans
  apply (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 4 / (p.totient * Real.log 2))).trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hφ2 hll0]



section Characters
open Complex MeasureTheory DirichletCharacter
private abbrev prodChar {p q : ℕ} (f : DirichletCharacter ℂ p) (g : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (p * q) :=
        changeLevel (p.dvd_mul_right q) f * changeLevel (q.dvd_mul_left p) g

/-- For complex Dirichlet characters of levels `p` and `q`, the product of their lifts to
level `p * q` evaluates at every natural number to the product of their original values,
even when the argument is not coprime to `p * q`. -/
public lemma prodChar_apply {p q : ℕ} (f : DirichletCharacter ℂ p) (g : DirichletCharacter ℂ q)
    (n : ℕ) :
    (changeLevel (p.dvd_mul_right q) f * changeLevel (q.dvd_mul_left p) g) n = f n * g n := by
  by_cases h : n.Coprime (p * q)
  · have hn : IsCoprime (n : ℤ) (p * q : ℕ) := by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr h)
    have hf := f.changeLevel_eq_cast_of_dvd' (p.dvd_mul_right q) hn
    have hg := g.changeLevel_eq_cast_of_dvd' (q.dvd_mul_left p) hn
    simpa [MulChar.mul_apply] using congrArg₂ (· * ·) hf hg
  · have hnot {m : ℕ} (h : ¬ n.Coprime m) : ¬ IsUnit (n : ZMod m) := by
      simpa [ZMod.isUnit_iff_coprime] using h
    rw [MulChar.map_nonunit _ (hnot h)]
    rw [Nat.coprime_mul_iff_right] at h
    rcases not_and_or.mp h with hp | hq
    · rw [MulChar.map_nonunit f (hnot hp), zero_mul]
    · rw [MulChar.map_nonunit g (hnot hq), mul_zero]

private lemma prodChar_ne {p q : ℕ} [NeZero p] (hpq : p.Coprime q)
    (f : DirichletCharacter ℂ p) (g : DirichletCharacter ℂ q) (hf : f ≠ 1)
    (hg : g.IsQuadratic) : prodChar f g ≠ 1 := by
  intro H
  have H' := eq_inv_of_mul_eq_one_left H
  change changeLevel (p.dvd_mul_right q) f = (changeLevel (q.dvd_mul_left p) g)⁻¹ at H'
  rw [← map_inv, hg.inv] at H'
  have hh := f.factorsThrough_gcd g H'
  rw [hpq.gcd_eq_one, factorsThrough_one_iff] at hh
  exact hf hh

private lemma four_factor (u v t : ℝ) (hu : u = 0 ∨ u = 1 ∨ u = -1) (hv : v = 0 ∨ v = 1 ∨ v = -1)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    0 < (1 - t) * (1 - u * t) * (1 - v * t) * (1 - u * v * t) ∧ (1 - t) * (1 - u * t) *
        (1 - v * t) * (1 - u * v * t) ≤ 1 := by
  have hA := sub_pos.mpr ht₁
  have hB : 0 < 1 + t := by linarith
  have hA1 : 1 - t ≤ 1 := by linarith
  have hA2 := pow_le_one₀ hA.le hA1 (n := 2)
  have hA4 := pow_le_one₀ hA.le hA1 (n := 4)
  have hAB : (1 - t) * (1 + t) ≤ 1 := by nlinarith [sq_nonneg t]
  have hAB2 := pow_le_one₀ (mul_pos hA hB).le hAB (n := 2)
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [zero_mul, one_mul, mul_zero, sub_zero, sub_neg_eq_add,
      neg_neg, mul_one, neg_mul] <;>
    constructor <;> first | positivity | nlinarith only [hA1, hA2, hA4, hAB, hAB2]

private abbrev V {q : ℕ} (f : DirichletCharacter ℂ q) (s : ℝ) : ℝ :=
  ‖LSeries (fun n : ℕ ↦ f n) (s : ℂ)‖

private lemma real_value {q : ℕ} {f : DirichletCharacter ℂ q} (hf : f.IsQuadratic) (n : ℕ) :
    ∃ u : ℝ, f n = u ∧ (u = 0 ∨ u = 1 ∨ u = -1) := by
  rcases hf (n : ZMod q) with h | h | h
  · exact ⟨0, by simpa using h, Or.inl rfl⟩
  · exact ⟨1, by simpa using h, Or.inr (Or.inl rfl)⟩
  · exact ⟨-1, by simpa using h, Or.inr (Or.inr rfl)⟩

/-- At a real argument greater than one, the product of the norms of zeta and the three
Dirichlet series for two quadratic characters and their product is at least one. -/
public lemma pair_prod {p q : ℕ} (f : DirichletCharacter ℂ p) (g : DirichletCharacter ℂ q)
    (hf : f.IsQuadratic) (hg : g.IsQuadratic) {s : ℝ} (hs : 1 < s) :
    1 ≤ ‖riemannZeta (s : ℂ)‖ * ‖LSeries (fun n : ℕ ↦ f n) (s : ℂ)‖ *
      ‖LSeries (fun n : ℕ ↦ g n) (s : ℂ)‖ *
      ‖LSeries (fun n : ℕ ↦ (changeLevel (p.dvd_mul_right q) f *
        changeLevel (q.dvd_mul_left p) g) n) (s : ℂ)‖ := by
  change 1 ≤ ‖riemannZeta (s : ℂ)‖ * V f s * V g s * V (prodChar f g) s
  have hs' : 1 < (s : ℂ).re := by simpa
  have H := (((riemannZeta_eulerProduct_hasProd hs').mul (f.LSeries_eulerProduct_hasProd hs')).mul
    (g.LSeries_eulerProduct_hasProd hs')).mul ((prodChar f g).LSeries_eulerProduct_hasProd hs')
  simp only [V, ← norm_mul]
  apply ge_of_tendsto' (Filter.Tendsto.norm (H : Tendsto _ _ _))
  intro T
  rw [norm_prod]
  apply Finset.one_le_prod₀
  intro r _
  let t : ℝ := (r.val : ℝ) ^ (-s)
  have ht : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast r.prop.pos) _
  have ht' : t < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast r.prop.one_lt) (by linarith)
  have he : (r.val : ℂ) ^ (-(s : ℂ)) = (t : ℂ) := by
    dsimp [t]; rw [Complex.ofReal_cpow (Nat.cast_nonneg _), ofReal_neg, ofReal_natCast]
  obtain ⟨u, hu, hu'⟩ := real_value hf r.val
  obtain ⟨v, hv, hv'⟩ := real_value hg r.val
  obtain ⟨hpos, hle⟩ := four_factor u v t hu' hv' ht.le ht'
  change 1 ≤ ‖(1 - (r.val : ℂ) ^ (- (s : ℂ)))⁻¹ * (1 - f r.val * _)⁻¹ *
    (1 - g r.val * _)⁻¹ * (1 - prodChar f g r.val * _)⁻¹‖
  rw [prodChar, prodChar_apply, he, hu, hv]
  have hid : (1 - (t : ℂ))⁻¹ * (1 - (u : ℂ) * t)⁻¹ * (1 - (v : ℂ) * t)⁻¹ *
      (1 - (u : ℂ) * v * t)⁻¹ = (((1 - t) * (1 - u * t) * (1 - v * t) *
          (1 - u * v * t) : ℝ) : ℂ)⁻¹ := by
    push_cast; simp only [mul_inv_rev]
    ac_rfl
  rw [hid, norm_inv, norm_real, Real.norm_of_nonneg hpos.le]
  exact (one_le_inv₀ hpos).mpr hle

private lemma zeta_norm_upper {s : ℝ} (hs : 1 < s) : ‖riemannZeta (s : ℂ)‖ ≤ 1 + (s - 1)⁻¹ := by
  have hs' : 1 < (s : ℂ).re := by simpa
  have he : riemannZeta (s : ℂ) = LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n) (s : ℂ) := by
    rw [show (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n) = (1 : ℕ → ℂ) from
      funext fun n ↦ MulChar.one_apply (isUnit_of_subsingleton _), LSeries_one_eq_riemannZeta hs']
  rw [he]
  exact (norm_series_le_zeta_sum _ hs).trans (zeta_sum_bounds hs).2

/-- Moving the exponent slightly to the right prevents two distinct levels being exceptional. -/
private lemma one_of_two_conductors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {W s : ℝ} (hpW : (p : ℝ) ≤ W) (hqW : (q : ℝ) ≤ W) (hs : 1 < s)
    (f : DirichletCharacter ℂ p) (g : DirichletCharacter ℂ q) (hf : f ≠ 1) (hg : g ≠ 1) :
    ((16 * W)⁻¹) ^ 8 ≤ V f s ∨ ((16 * W)⁻¹) ^ 8 ≤ V g s := by
  let np : NeZero p := ⟨hp.ne_zero⟩
  let nq : NeZero q := ⟨hq.ne_zero⟩
  let fp : Fact (1 < p) := ⟨hp.one_lt⟩
  let fq : Fact (1 < q) := ⟨hq.one_lt⟩
  let fpq : Fact (1 < p * q) := ⟨lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ hq.pos)⟩
  have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  let a := 16 * W
  let t := a⁻¹ ^ 8
  have hW : 1 ≤ W := (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p).trans hpW
  have ha : 1 < a := by dsimp [a]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans ha.le)) (inv_le_one_of_one_le₀ ha.le)
  by_cases hf₂ : f ^ 2 = 1
  case neg =>
    left
    exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity : (0 : ℝ) < 16 * p)
        (by linarith)) 8).trans
      (norm_even_series_lower f hf hf₂ hs)
  by_cases hg₂ : g ^ 2 = 1
  case neg =>
    right
    exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity : (0 : ℝ) < 16 * q)
        (by linarith)) 8).trans
      (norm_even_series_lower g hg hg₂ hs)
  by_contra! H
  have hquad := MulChar.isQuadratic_iff_sq_eq_one.mpr hg₂
  have hu : 1 < s + t := by linarith
  have hprod := pair_prod f g (MulChar.isQuadratic_iff_sq_eq_one.mpr hf₂) hquad hu
  have hc := norm_char_series_le _ (prodChar_ne
      ((Nat.coprime_primes hp hq).mpr hpq) f g hf hquad) hu
  have hz : ‖riemannZeta ((s + t : ℝ) : ℂ)‖ ≤ 2 / t := by
    apply (zeta_norm_upper hu).trans
    have hd : (s + t - 1)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
    have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
    linarith [show 2 / t = 2 * t⁻¹ by ring]
  have hsmall {r : ℕ} [NeZero r] [Fact (1 < r)] (χ : DirichletCharacter ℂ r)
      (hχ : χ ≠ 1) (hr : (r : ℝ) ≤ W) (h : V χ s < t) : V χ (s + t) ≤ a * t := by
    have hh := norm_char_series_sub_le χ hχ hs (show s ≤ s + t by linarith)
    rw [add_sub_cancel_left] at hh
    have hn := norm_le_insert (LSeries (fun n : ℕ ↦ χ n) (s : ℂ))
      (LSeries (fun n : ℕ ↦ χ n) ((s + t : ℝ) : ℂ))
    dsimp [V] at h ⊢
    dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right hr ht.le, mul_le_mul_of_nonneg_right hW ht.le]
  have hfg : V (prodChar f g) (s + t) ≤ W ^ 2 := hc.trans (by push_cast; rw [sq]; gcongr)
  have hf' := hsmall f hf hpW H.1
  have hg' := hsmall g hg hqW H.2
  have hmain : 1 ≤ (2 / t) * (a * t) * (a * t) * W ^ 2 := hprod.trans (by gcongr)
  have hcap : (2 / t) * (a * t) * (a * t) * W ^ 2 < 1 := by
    dsimp [t]
    field_simp [ha.ne', (zero_lt_one.trans ha).ne']
    have hwa : W ≤ a := by dsimp [a]; linarith
    have h₂ : W ^ 2 ≤ a ^ 2 := by gcongr
    have hp4 : a ^ 4 ≤ a ^ 8 := pow_le_pow_right₀ ha.le (by decide)
    have hp6 : a ^ 6 ≤ a ^ 8 := pow_le_pow_right₀ ha.le (by decide)
    have hbig : 2 < a ^ 2 := by dsimp [a]; nlinarith [sq_nonneg (W - 1)]
    nlinarith [mul_lt_mul_of_pos_right hbig (show 0 < a ^ 4 by positivity),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]
  exact hcap.not_ge hmain

private def Good (p : ℕ) (W s : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ((16 * W)⁻¹) ^ 8 ≤ V χ s

private theorem unique_bad {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {W s : ℝ}
    (hpW : (p : ℝ) ≤ W) (hqW : (q : ℝ) ≤ W) (hs : 1 < s)
    (hbp : ¬Good p W s) (hbq : ¬Good q W s) : p = q := by
  by_contra hne
  simp only [Good, not_forall, not_le] at hbp hbq
  obtain ⟨f, hf, hfb⟩ := hbp; obtain ⟨g, hg, hgb⟩ := hbq
  exact (one_of_two_conductors hp hq hne hpW hqW hs f g hf hg).elim (not_le_of_gt hfb)
      (not_le_of_gt hgb)

private def B (W : ℝ) := eulerError + Real.log 2 + 8 * Real.log (16 * W)

/-- At the identity residue, character orthogonality sums all logarithmic lower bounds with
positive sign. -/
private theorem class_one_lower {p : ℕ} (hp : p.Prime) {W s : ℝ} (hW : 1 ≤ W)
    (hs : 1 < s) (hg : Good p W s) :
    -Real.log (s - 1) / (p.totient : ℝ) - B W ≤
      ∑' r : Nat.Primes, if (r.val : ZMod p) = 1 then (r.val : ℝ) ^ (-s) else 0 := by
  classical
  let np : NeZero p := ⟨hp.ne_zero⟩
  let w (r : Nat.Primes) : ℝ := (r.val : ℝ) ^ (-s)
  let F (χ : DirichletCharacter ℂ p) (r : Nat.Primes) := (χ r.val).re * w r
  have hw := Nat.Primes.summable_rpow.mpr (show - s < -1 by linarith)
  have hF (χ : DirichletCharacter ℂ p) : Summable (F χ) := by
    refine (hw.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_).of_norm
    change ‖(χ (r.val : ZMod p)).re * w r‖ ≤ w r
    have hw0 : 0 ≤ w r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [norm_mul, Real.norm_of_nonneg hw0, Real.norm_eq_abs]
    exact mul_le_of_le_one_left hw0 ((abs_re_le_norm _).trans (χ.norm_le_one _))
  have hterm (χ : DirichletCharacter ℂ p) :
      (if χ = 1 then - Real.log (s - 1) else 0) - B W ≤ ∑' r, F χ r := by
    have herr := (abs_le.mp (prime_char_sum_approx χ hs)).1
    have h16 : 1 ≤ 16 * W := by linarith
    have h16' := Real.log_nonneg h16
    change -eulerError ≤ (∑' r, F χ r) - Real.log (V χ s) at herr
    rcases eq_or_ne χ 1 with rfl | hχ
    · have hb := norm_one_series_lower hp.primeFactors hp hs
      have hlog := Real.log_le_log (show 0 < (s - 1)⁻¹ / 2 by positivity) hb
      rw [Real.log_div (inv_ne_zero (by linarith)) (by norm_num), Real.log_inv] at hlog
      simp only [ite_true, B, V] at herr ⊢; linarith
    · have hlog := Real.log_le_log (show 0 < ((16 * W)⁻¹) ^ 8 by positivity) (hg χ hχ)
      simp only [Real.log_pow, Real.log_inv, Nat.cast_ofNat] at hlog
      simp only [hχ, ite_false, B, zero_sub]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have horth (r : Nat.Primes) : ∑ χ : DirichletCharacter ℂ p, F χ r =
      (p.totient : ℝ) * (if (r.val : ZMod p) = 1 then w r else 0) := by
    have ho := congrArg Complex.re (DirichletCharacter.sum_characters_eq ℂ (r.val : ZMod p))
    simp only [re_sum, apply_ite Complex.re, natCast_re, zero_re] at ho
    simp only [F, ← sum_mul, ho]
    split_ifs <;> simp
  have hsum := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ p))) (fun χ _ ↦ hterm χ)
  have hcard : Fintype.card (DirichletCharacter ℂ p) = p.totient :=
      Nat.card_eq_fintype_card.symm.trans
    (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p)
  rw [sum_sub_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, ← Summable.tsum_finsetSum
      (fun χ _ ↦ hF χ)] at hsum
  simp only [horth, tsum_mul_left, sum_ite_eq', mem_univ, ite_true] at hsum
  apply le_of_mul_le_mul_right (a :=
      (p.totient : ℝ)) _ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos))
  rw [sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp.pos).ne')]
  simpa [w, mul_comm] using hsum

private theorem reciprocal_sum_lower {p : ℕ} (hp : p.Prime) {W z : ℝ} (hW : 1 ≤ W)
    (hz : 1 ≤ Real.log z) (hz0 : 0 < z) (hg : Good p W (1 + (Real.log z)⁻¹)) :
    Real.log (Real.log z) / p.totient - B W - 1 ≤
      ∑ r ∈ (⌊z⌋₊.primesLE).filter (fun r : ℕ ↦ (r : ZMod p) = 1), (r : ℝ)⁻¹ := by
  classical
  let s := 1 + (Real.log z)⁻¹
  have hl : 0 < Real.log z := zero_lt_one.trans_le hz
  have hs : 1 < s := lt_add_of_pos_right 1 (inv_pos.mpr hl)
  let S := (⌊z⌋₊.primesLE).filter (fun r : ℕ ↦ (r : ZMod p) = 1)
  let w (r : ℕ) := (r : ℝ) ^ (-s)
  let F := {r : ℕ | r.Prime}.indicator (fun r ↦ if (r : ZMod p) = 1 then w r else 0)
  let G := (S : Set ℕ).indicator (fun r ↦ (r : ℝ)⁻¹)
  let H := {r : ℕ | r.Prime ∧ z < r}.indicator w
  have htail := tsum_rpow_neg_primes_gt_exp_inv_le (inv_pos.mpr hl) (inv_le_one_of_one_le₀ hz)
  rw [one_div, inv_inv, Real.exp_log hz0] at htail
  have ht : ∑' r, H r ≤ 1 := by
    change (∑' r : ℕ, {r : ℕ | r.Prime ∧ z < r}.indicator w r) ≤ 1
    rw [← _root_.tsum_subtype]
    have hbar : (∑' r : {n : ℕ // n.Prime ∧ z < (n : ℝ)}, (r.val : ℝ) ^ (-s)) ≤ 1 :=
      le_trans htail (by norm_num)
    exact hbar
  have hws : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have hgs : Summable G :=
      summable_of_hasFiniteSupport (S.finite_toSet.subset (Set.support_indicator_subset ..))
  have hhs : Summable H := hws.indicator _
  have hfs : Summable F := hws.of_nonneg_of_le (fun n ↦ by
    by_cases hp' : n.Prime <;> by_cases h1 : (n : ZMod p) = 1 <;>
      simp [F, hp', h1, w, Real.rpow_nonneg]) (fun n ↦ by
    by_cases hp' : n.Prime <;> by_cases h1 : (n : ZMod p) = 1 <;>
      simp [F, hp', h1, w, Real.rpow_nonneg])
  have hfg (r : ℕ) : F r ≤ G r + H r := by
    have hn : 0 ≤ w r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hG : 0 ≤ G r := Set.indicator_nonneg (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) r
    have hH : 0 ≤ H r := Set.indicator_nonneg (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) r
    by_cases hp' : r.Prime
    · by_cases hr : (r : ZMod p) = 1
      · have hf : F r = w r := by simp [F, hp', hr]
        rw [hf]
        by_cases hrz : (r : ℝ) ≤ z
        · have hm : r ∈ S := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hrz, hp'⟩, hr⟩
          apply le_add_of_le_of_nonneg _ hH
          simp only [G, Set.indicator_of_mem hm]
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp'.one_le) (by linarith)
        · have htailmem : r ∈ {n : ℕ | n.Prime ∧ z < (n : ℝ)} := ⟨hp', lt_of_not_ge hrz⟩
          calc
            w r ≤ G r + w r := by linarith only [hG]
            _ = G r + H r := by simp only [H, Set.indicator_of_mem htailmem]
      · have hf : F r = 0 := by simp [F, hp', hr]
        rw [hf]; positivity
    · simpa [F, hp'] using add_nonneg hG hH
  have hu := hfs.tsum_le_tsum hfg (hgs.add hhs)
  have hsumG : ∑' r, G r = ∑ r ∈ S, (r : ℝ)⁻¹ := (sum_eq_tsum_indicator ..).symm
  rw [hgs.tsum_add hhs, hsumG] at hu
  have hmain := class_one_lower hp hW hs hg
  have hh : (∑' r, F r) = ∑' r : Nat.Primes, if (r.val : ZMod p) = 1 then w r.val else 0 :=
    (_root_.tsum_subtype {r : ℕ | r.Prime} _).symm
  change - Real.log (s - 1) / (p.totient : ℝ) - B W ≤ _ at hmain
  have hv : -Real.log (s - 1) = Real.log (Real.log z) := by simp [s]
  rw [hv, ← hh] at hmain
  linarith only [hmain, hu, ht]

/-- Nonvanishing at one rules out each fixed level eventually. -/
private theorem fixed_eventually_good {ι : Type*} {l : Filter ι} (p : ℕ) (hp : p.Prime)
    {W s : ι → ℝ} (hw : Tendsto W l atTop) (hs : Tendsto s l (𝓝 1)) (hgt : ∀ᶠ i in l, 1 < s i) :
    ∀ᶠ i in l, Good p (W i) (s i) := by
  let np : NeZero p := ⟨hp.ne_zero⟩
  have hzero := (hw.const_mul_atTop (by norm_num : (0 : ℝ) < 16)).inv_tendsto_atTop.pow 8
  have hzt : Tendsto (fun i ↦ (16 * W i)⁻¹ ^ 8) l (𝓝 0) := by simpa using hzero
  apply eventually_all.mpr
  intro χ
  by_cases he : χ = 1
  · exact Eventually.of_forall (fun _ h ↦ False.elim (h he))
  · have hne := χ.LFunction_ne_zero_of_one_le_re (s := (1 : ℂ)) (.inl he) (by simp)
    have hv := (χ.differentiableAt_LFunction 1 (.inr he)).continuousAt.tendsto.norm.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hs)
    filter_upwards [hgt, hzt.eventually_lt (by simpa only [ofReal_one] using hv)
        (norm_pos_iff.mpr hne)] with i hi hlt _
    simpa only [Function.comp_apply, V, χ.LFunction_eq_LSeries
        (by simpa using hi : 1 < (s i : ℂ).re)] using hlt.le
end Characters


private abbrev mults (N d : ℕ) := (Icc 1 N).filter (fun n ↦ d ∣ n)

private lemma mults_bound (N : ℕ) {x : ℝ} (hx : (N : ℝ) ≤ x) {d : ℕ} (hd : 0 < d) :
    ((mults N d).card : ℝ) ≤ x / d := by
  have he : mults N d = (range N.succ).filter (fun n ↦ n ≠ 0 ∧ d ∣ n) := by
    ext; simp only [mults, mem_filter, mem_Icc, mem_range]; omega
  rw [he, Nat.card_multiples']
  exact (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr ((by exact_mod_cast Nat.div_mul_le_self N d :
    ((N / d : ℕ) : ℝ) * d ≤ (N : ℝ)).trans hx)

/-- A rough noncyclic number contains a prime square or a forbidden pair of prime factors. -/
private theorem rough_minus_count {x J : ℝ} {y : ℕ} (hy : 0 < y) (hx : 0 ≤ x) (hJ : 0 ≤ J)
    (hrec : ∀ p : ℕ, p.Prime → recip (ap p ⌊x⌋₊) ≤ J / p) :
    R y.primesLE x ≤ A x + x * (1 + J) / y := by
  classical
  let N := ⌊x⌋₊
  let s := N.primesLE.filter (y < ·)
  let cover (p : ℕ) := mults N (p ^ 2) ∪ (ap p N).biUnion (fun q ↦ mults N (p * q))
  let good := (Icc 1 N).filter IsCyclicNumber
  let rough := (Icc 1 N).filter (fun n ↦ ∀ p ∈ y.primesLE, ¬p ∣ n)
  have hsub : rough ⊆ good ∪ s.biUnion cover := by
    intro n hn
    obtain ⟨hin, hr⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Icc.mp hin
    have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ s := mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn0 hd).trans hnN, hp⟩,
       lt_of_not_ge (fun h ↦ hr p (Nat.mem_primesLE.mpr ⟨h, hp⟩) hd)⟩
    by_cases hc : IsCyclicNumber n
    · exact mem_union_left _ (mem_filter.mpr ⟨hin, hc⟩)
    apply mem_union_right
    by_cases hsq : Squarefree n
    · have hh : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ p ∣ q - 1 := by
        by_contra! h
        exact hc (cyclicNumber_gap_isLittleO_of_riemannHypothesis.cyclic_of_squarefree hn0 hsq h)
      obtain ⟨p, q, hp, hq, hpn, hqn, hpq⟩ := hh
      have hne : p ≠ q := by
        rintro rfl
        exact Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega) (by have := hp.pos; omega) hpq
      have hqa : q ∈ ap p N :=
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn0 hqn).trans hnN, hq⟩,
        ((Nat.modEq_iff_dvd' hq.one_le).mpr hpq).symm⟩
      exact mem_biUnion.mpr ⟨p, hmem hp hpn, mem_union_right _ (mem_biUnion.mpr ⟨q, hqa,
        mem_filter.mpr ⟨hin, ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpn hqn⟩⟩)⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hpd⟩ := hsq
      exact mem_biUnion.mpr ⟨p, hmem hp ((dvd_mul_right p p).trans hpd),
        mem_union_left _ (mem_filter.mpr ⟨hin, by simpa [pow_two] using hpd⟩)⟩
  have hcov (p : ℕ) (hp : p ∈ s) : ((cover p).card : ℝ) ≤ x * (1 + J) * ((p : ℝ) ^ 2)⁻¹ := by
    have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hsq := mults_bound N (Nat.floor_le hx) (d := p ^ 2) (pow_pos hpr.pos _)
    have hpair : (((ap p N).biUnion (fun q ↦ mults N (p * q))).card : ℝ) ≤ x / p * recip
        (ap p N) := by
      rw [recip, mul_sum]
      apply (Nat.cast_le.mpr (card_biUnion_le (s := ap p N) (t :=
          fun q ↦ mults N (p * q))) |>.trans ?_)
      rw [Nat.cast_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have hqp := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
      exact (mults_bound N (Nat.floor_le hx) (Nat.mul_pos hpr.pos hqp.pos)).trans_eq
          (by push_cast; ring)
    have hun : ((cover p).card : ℝ) ≤ (mults N (p ^ 2)).card + (((ap p N).biUnion (fun q ↦ mults N
        (p * q))).card : ℝ) := by
      exact_mod_cast card_union_le ..
    have hrec' := mul_le_mul_of_nonneg_left (hrec p hpr) (div_nonneg hx hpR.le)
    push_cast at hsq
    calc
      _ ≤ x / (p : ℝ) ^ 2 + (x / p) * (J / p) := hun.trans (add_le_add hsq (hpair.trans hrec'))
      _ = _ := by ring
  have hs : s ⊆ Ioc y (max y N) := fun p hp ↦ mem_Ioc.mpr ⟨(mem_filter.mp hp).2,
    (Nat.le_of_mem_primesLE (mem_filter.mp hp).1).trans (le_max_right ..)⟩
  have hinv : (∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹) ≤ (y : ℝ)⁻¹ := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans
    exact (sum_Ioc_inv_sq_le_sub hy.ne' (le_max_left ..)).trans (sub_le_self _ (by positivity))
  have hc : (rough.card : ℝ) ≤ good.card + ∑ p ∈ s, ((cover p).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le ..).trans
        (Nat.add_le_add_left card_biUnion_le _))
  change (rough.card : ℝ) ≤ good.card + _
  apply hc.trans; apply add_le_add_right
  apply (sum_le_sum hcov).trans
  rw [← mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

/-- A cyclic multiple of a sieving prime avoids every prime congruent to one modulo that prime. -/
private theorem cyclic_upper_sieve : ∃ D : ℝ, 0 < D ∧ ∀ {x H : ℝ} (s : Finset ℕ),
    1 < x → (∀ p ∈ s, p.Prime) →
    (∀ p ∈ s, H ≤ ∑ q ∈ (⌊x⌋₊.primesLE.filter (fun q : ℕ ↦ (q : ZMod p) = 1)), (q : ℝ)⁻¹) →
    A x ≤ R s x + (s.card : ℝ) * (D * x * exp (-H)) := by
  classical
  obtain ⟨D, hD, hB⟩ := card_free_of_prime_set_le_exp_neg_sum_inv
  refine ⟨D, hD, ?_⟩
  intro x H s hx hs hrec
  let U := Icc 1 ⌊x⌋₊
  let P (p : ℕ) := {q : ℕ | q.Prime ∧ (q : ZMod p) = 1}
  let survivors (p : ℕ) := U.filter (fun n ↦ ∀ q ∈ P p, ¬ q ∣ n)
  have hsub : U.filter IsCyclicNumber ⊆ U.filter (fun n ↦ ∀ p ∈ s,
      ¬p ∣ n) ∪ s.biUnion survivors := by
    intro n hn
    obtain ⟨hU, hc⟩ := mem_filter.mp hn
    by_cases h : ∀ p ∈ s, ¬p ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hU, h⟩)
    push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    apply mem_union_right; apply mem_biUnion.mpr; refine ⟨p, hp, mem_filter.mpr ⟨hU, ?_⟩⟩
    intro q hq hqn
    have hh : q ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_one] using hq.2)
    have hd : p ∣ q.totient :=
        by rw [Nat.totient_prime hq.1]; exact (Nat.modEq_iff_dvd' hq.1.one_le).mp hh.symm
    apply (hs p hp).not_dvd_one
    exact hc.2.gcd_eq_one ▸ Nat.dvd_gcd hpn (hd.trans (Nat.totient_dvd_of_dvd hqn))
  have hbound (p : ℕ) (hp : p ∈ s) : ((survivors p).card : ℝ) ≤ D * x * exp (-H) := by
    have h := hB (P p) (fun q hq ↦ hq.1) x hx
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (mul_pos hD (zero_lt_one.trans hx)).le
    rw [Real.exp_le_exp, neg_le_neg_iff]
    apply (hrec p hp).trans_eq
    exact sum_congr (by ext q; simp [P, Nat.mem_primesLE, and_assoc]) (fun _ _ ↦ (one_div _).symm)
  have hc := (card_le_card hsub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have hcR : A x ≤ R s x + ∑ p ∈ s, ((survivors p).card : ℝ) := by
    change ((U.filter IsCyclicNumber).card : ℝ) ≤ ((U.filter (fun n ↦ ∀ p ∈ s,
        ¬p ∣ n)).card : ℝ) + _
    exact_mod_cast hc
  apply hcR.trans
  apply add_le_add_right
  exact (sum_le_sum hbound).trans_eq (by simp)


/-- Parameterize the counting limit by its third iterated logarithm. -/
private abbrev X (u : ℝ) := exp (exp (exp u))
/-- Lower prime cutoff; its logarithm is asymptotic to the parameter. -/
private abbrev W (u : ℝ) := exp u / u ^ 3
/-- Upper prime cutoff for the rough-number lower estimate. -/
private abbrev Y (u : ℝ) := exp u * u ^ 3
private abbrev zset (z : ℝ) := ⌊z⌋₊.primesLE
private abbrev σ (u : ℝ) := 1 + (log (X u))⁻¹
open Classical in
private def sievingPrimes (u : ℝ) := (zset (W u)).filter (fun p ↦ Good p (W u) (σ u))
private abbrev a₀ := exp (-eulerMascheroniConstant)
private theorem xTop : Tendsto X atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_exp_atTop.comp tendsto_exp_atTop)
private theorem wTop : Tendsto W atTop atTop := tendsto_exp_div_pow_atTop 3
private theorem yTop : Tendsto Y atTop atTop :=
    tendsto_exp_atTop.atTop_mul_atTop₀ (tendsto_pow_atTop (by decide : 3 ≠ 0))
private theorem shift_tendsto_one : Tendsto σ atTop (𝓝 1) := by
  unfold σ X; simp only [log_exp]
  simpa only [add_zero, Function.comp_apply, Pi.inv_apply] using (tendsto_const_nhds (x :=
      (1 : ℝ))).add
    ((tendsto_exp_atTop.comp tendsto_exp_atTop).inv_tendsto_atTop)
private theorem one_lt_shift (u : ℝ) : 1 < σ u := by simp [σ, X, inv_pos, exp_pos]
private theorem logs : (fun u ↦ log (Y u)) ~[atTop] (fun u : ℝ ↦ u) ∧
    (fun u ↦ log (W u)) ~[atTop] (fun u : ℝ ↦ u) := by
  have hs : (fun u ↦ 3 * log u) =o[atTop] (fun u : ℝ ↦ u) := isLittleO_log_id_atTop.const_mul_left 3
  constructor
  · apply (IsEquivalent.refl.add_isLittleO hs).congr_left
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [Y, log_mul (exp_ne_zero _) (pow_ne_zero 3 hu.ne'), log_pow]
  · apply (IsEquivalent.refl.sub_isLittleO hs).congr_left
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp [W, log_div (exp_ne_zero _) (pow_ne_zero 3 hu.ne'), log_pow]
private theorem scaled_mertens {z : ℝ → ℝ} (hz : Tendsto z atTop atTop)
    (hl : (fun u ↦ log (z u)) ~[atTop] (fun u : ℝ ↦ u)) :
    Tendsto (fun u ↦ weight (zset (z u)) * u) atTop (𝓝 a₀) := by
  have he := (isEquivalent_iff_tendsto_one
      (Real.tendsto_log_atTop.comp hz |>.eventually_ne_atTop 0)).mp hl.symm
  have h := (mertens_weight.comp hz).mul he
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(Real.tendsto_log_atTop.comp hz).eventually_ne_atTop 0] with u hu
  change weight (zset (z u)) * log (z u) * (u / log (z u)) = _
  change log (z u) ≠ 0 at hu
  field_simp [hu]

private theorem weight_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < weight s :=
  prod_pos fun p hp ↦ sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hs p hp).one_lt))

/-- The full primorial, even at the larger cutoff, is negligible relative to the counting limit. -/
private theorem period_small {s : ℝ → Finset ℕ} (hsub : ∀ᶠ u in atTop, s u ⊆ zset (Y u)) :
    Tendsto (fun u ↦ (mprod (s u) : ℝ) / X u) atTop (𝓝 0) := by
  have hlog : ∀ᶠ u : ℝ in atTop, Y u * log 4 ≤ log (X u) / 2 := by
    have h := (tendsto_exp_div_pow_atTop 3).eventually_ge_atTop 1
    have h' := (tendsto_exp_div_pow_atTop 1).eventually_ge_atTop 3
    filter_upwards [h, h', eventually_ge_atTop (1 : ℝ), tendsto_exp_atTop.eventually_ge_atTop
        (2 * log 4)] with u hu hu' hu1 h4
    have hu₀ : 0 < u := zero_lt_one.trans_le hu1
    have hpow : u ^ 3 ≤ exp u := (one_le_div (pow_pos hu₀ _)).mp hu
    have h3 : 3 * u ≤ exp u := (le_div_iff₀ hu₀).mp (by simpa only [pow_one] using hu')
    have hE := exp_le_exp.mpr h3
    rw [show 3 * u = u + (u + u) by ring, exp_add, exp_add] at hE
    dsimp only [Y, X]; rw [log_exp]
    nlinarith only [hE, mul_le_mul_of_nonneg_right h4 (sq_nonneg (exp u)),
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (exp_nonneg u) (log_nonneg
          (by norm_num : (1 : ℝ) ≤ 4)))]
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_log_atTop.comp xTop).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun u ↦ div_nonneg (Nat.cast_nonneg _) (exp_nonneg _)
  filter_upwards [hsub, hlog, yTop.eventually_ge_atTop 0] with u hsu hu hy
  have hP : mprod (s u) ≤ primorial ⌊Y u⌋₊ := by
    rw [primorial_eq_prod_primesLE]
    apply prod_le_prod_of_subset_of_one_le₀ hsu (fun _ _ ↦ Nat.zero_le _)
    exact fun p hp _ ↦ (Nat.prime_of_mem_primesLE hp).one_le
  have h2 : (mprod (s u) : ℝ) ≤ exp (log (X u) / 2) := by
    calc
      _ ≤ ((4 : ℝ) ^ ⌊Y u⌋₊) := by exact_mod_cast hP.trans (primorial_le_four_pow _)
      _ = exp ((⌊Y u⌋₊ : ℝ) * log 4) :=
          (Real.exp_nat_mul _ _).trans (by rw [exp_log (by norm_num : (0 : ℝ) < 4)]) |>.symm
      _ ≤ _ := exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (Nat.floor_le hy) (log_nonneg
          (by norm_num))).trans hu)
  apply (div_le_div_of_nonneg_right h2 (exp_nonneg _)).trans_eq
  change exp (log (X u) / 2) / X u = exp (-(log (X u) / 2))
  conv_lhs => arg 2; rw [← exp_log (by positivity : 0 < X u)]
  rw [← exp_sub]; congr 1; ring

private theorem rough_lim {s : ℝ → Finset ℕ} (hs : ∀ᶠ u in atTop, s u ⊆ zset (Y u))
    (hw : Tendsto (fun u ↦ weight (s u) * u) atTop (𝓝 a₀)) :
    Tendsto (fun u ↦ R (s u) (X u) * u / X u) atTop (𝓝 a₀) := by
  have hp := period_small hs
  have hlo := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul hw
  have hhi := ((tendsto_const_nhds (x := (1 : ℝ))).add hp).mul hw
  simp only [sub_zero, add_zero, one_mul] at hlo hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with u hsu hu
    have h := rough_sandwich (fun p hp ↦ Nat.prime_of_mem_primesLE (hsu hp)) (x :=
        X u) (exp_nonneg _)
    have hx0 : 0 < X u := exp_pos _
    field_simp [hx0.ne']
    first | exact h.1 | exact h.2

open Classical in
private def exceptionalPrimes (u : ℝ) := (zset (W u)).filter (fun p ↦ ¬ Good p (W u) (σ u))
private theorem exceptional_eq_singleton {u : ℝ} (hW : 0 ≤ W u) {p : ℕ}
    (hp : p ∈ exceptionalPrimes u) : exceptionalPrimes u = {p} := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hq', hqb⟩ := mem_filter.mp hq
    obtain ⟨hp', hpb⟩ := mem_filter.mp hp
    exact mem_singleton.mpr (unique_bad (Nat.prime_of_mem_primesLE hq')
        (Nat.prime_of_mem_primesLE hp')
      ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hq')).trans (Nat.floor_le hW))
      ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp')).trans (Nat.floor_le hW))
          (one_lt_shift u) hqb hpb)
  · simpa using (fun h : q = p ↦ h ▸ hp)

/-- There is at most one omitted Euler factor and its prime escapes every fixed finite set. -/
private theorem bad_weight_lim : Tendsto (fun u ↦ weight (exceptionalPrimes u)) atTop (𝓝 1) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - b)⁻¹)
    have hev : ∀ᶠ u : ℝ in atTop, ∀ p ∈ N.primesLE, Good p (W u) (σ u) :=
      (eventually_all_finset _).mpr fun p hp ↦ fixed_eventually_good p
          (Nat.prime_of_mem_primesLE hp)
        wTop shift_tendsto_one (Eventually.of_forall one_lt_shift)
    filter_upwards [hev, wTop.eventually_ge_atTop 0] with u hu hw
    rcases (exceptionalPrimes u).eq_empty_or_nonempty with h|⟨p, hp⟩
    · simpa [weight, h] using hb
    · have hh := mem_filter.mp hp
      have hlarge : N < p := lt_of_not_ge fun h ↦ hh.2
        (hu p (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hh.1⟩))
      rw [exceptional_eq_singleton hw hp]; simp only [weight, prod_singleton]
      have hi : (p : ℝ)⁻¹ < 1 - b :=
          (inv_lt_comm₀ (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hh.1).pos)
        (sub_pos.mpr hb)).mpr (hN.trans (Nat.cast_lt.mpr hlarge))
      linarith
  · intro b hb
    filter_upwards [wTop.eventually_ge_atTop 0] with u hu
    rcases (exceptionalPrimes u).eq_empty_or_nonempty with h|⟨p, hp⟩
    · simpa [weight, h] using hb
    · rw [exceptional_eq_singleton hu hp]
      simp only [weight, prod_singleton]; exact (sub_le_self _ (by positivity)).trans_lt hb

private theorem gweight : Tendsto (fun u ↦ weight (sievingPrimes u) * u) atTop (𝓝 a₀) := by
  classical
  have hlim := (scaled_mertens wTop logs.2).div bad_weight_lim one_ne_zero
  rw [div_one] at hlim
  apply hlim.congr (fun u ↦ ?_)
  have hpos : 0 < weight (exceptionalPrimes u) :=
      weight_pos (fun _ hp ↦ Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
  have hprod : weight (sievingPrimes u) * weight (exceptionalPrimes u) = weight (zset (W u)) :=
      prod_filter_mul_prod_filter_not ..
  change weight (zset (W u)) * u / weight (exceptionalPrimes u) = _
  rw [← hprod]; field_simp

private theorem sieving_primes_subset : ∀ᶠ u in atTop, sievingPrimes u ⊆ zset (Y u) := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  apply (filter_subset ..).trans
  apply Nat.primesLE_mono (Nat.floor_mono ?_)
  have h1 : 1 ≤ u ^ 3 := one_le_pow₀ hu
  exact (div_le_self (exp_nonneg _) h1).trans (le_mul_of_one_le_right (exp_nonneg _) h1)

private theorem sieving_prime_mass : ∀ᶠ u in atTop, ∀ p ∈ sievingPrimes u, 3 * u ≤
    ∑ r ∈ (zset (X u)).filter (fun r : ℕ ↦ (r : ZMod p) = 1), (r : ℝ)⁻¹ := by
  classical
  let k := eulerError + Real.log 2 + 8 * Real.log 16 + 1
  filter_upwards [eventually_ge_atTop (max 4 k), wTop.eventually_ge_atTop 1] with u hu hW p hp
  have h4 := (le_max_left (4 : ℝ) k).trans hu
  have hK := (le_max_right (4 : ℝ) k).trans hu
  obtain ⟨hp', hg⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primesLE hp'
  have hpW : (p : ℝ) ≤ W u :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp')).trans (Nat.floor_le (by linarith))
  have hv := reciprocal_sum_lower hpr hW (z :=
      X u) (by simp only [X, log_exp, one_le_exp_iff]; positivity) (exp_pos _) hg
  apply le_trans _ hv
  simp only [X, log_exp]
  have hpφ : 0 < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpr.pos)
  have hpp : (p.totient : ℝ) ≤ p := Nat.cast_le.mpr (Nat.totient_le p)
  have hW' : W u ≤ exp u := div_le_self (exp_nonneg _) (one_le_pow₀ (by linarith))
  have hlog := Real.log_le_log (zero_lt_one.trans_le hW) hW'
  rw [log_exp] at hlog
  have h3 : u ^ 3 ≤ exp u / p.totient := by
    apply (le_div_iff₀ hpφ).mpr
    have h' := (le_div_iff₀ (by positivity : 0 < u ^ 3)).mp (hpp.trans hpW)
    simpa [mul_comm] using h'
  simp only [B, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by linarith : W u ≠ 0)]
  dsimp [k] at hK
  have hmul := mul_le_mul_of_nonneg_right (show 16 ≤ u ^ 2 by nlinarith [sq_nonneg (u - 4)])
      (by linarith : 0 ≤ u)
  nlinarith only [hK, hmul, h3, hlog, h4]

/-- With the third iterated logarithm as parameter, both rough-number bounds have the same limit. -/
private theorem count_limit : Tendsto (fun u ↦ A (X u) * u / X u) atTop (𝓝 a₀) := by
  classical
  obtain ⟨K, hK, hap⟩ := ap_recip_upper
  obtain ⟨D, hD, hS⟩ := cyclic_upper_sieve
  have hlo := rough_lim (s :=
      fun u ↦ zset (Y u)) (Eventually.of_forall fun _ ↦ Subset.rfl) (scaled_mertens yTop logs.1)
  have hhi := rough_lim sieving_primes_subset gweight
  have her : Tendsto (fun u : ℝ ↦ 2 * (1 + K) / u ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have heu : Tendsto (fun u : ℝ ↦ D * (u * exp (-u))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D
  have hlow := hlo.sub her
  have hhigh := hhi.add heu
  rw [sub_zero] at hlow; rw [add_zero] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [xTop.eventually hap, yTop.eventually_ge_atTop 2,
      eventually_ge_atTop (1 : ℝ)] with u hrec hy hu
    have hu0 := zero_lt_one.trans_le hu
    have hx := exp_pos (exp (exp u))
    have hE : 1 ≤ exp u := one_le_exp (by linarith)
    have hy2 : Y u ≤ 2 * (⌊Y u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (Y u)]
    have hyN : 0 < ⌊Y u⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hyR := Nat.cast_pos (α := ℝ).mpr hyN
    have hh := rough_minus_count (x := X u) (y := ⌊Y u⌋₊) (J := K * exp u) hyN hx.le
      (mul_nonneg hK.le (exp_nonneg u)) (by simpa only [X, log_exp] using hrec)
    have hc : (1 + K * exp u) * u / (⌊Y u⌋₊ : ℝ) ≤ 2 * (1 + K) / u ^ 2 := by
      rw [div_le_div_iff₀ hyR (sq_pos_of_pos hu0)]
      dsimp only [Y] at hy2
      nlinarith only [mul_le_mul_of_nonneg_right hE (pow_nonneg hu0.le 3),
        mul_le_mul_of_nonneg_left hy2 (show 0 ≤ 1 + K by positivity)]
    calc
      _ ≤ R (zset (Y u)) (X u) * u / X u - (1 + K * exp u) * u / (⌊Y u⌋₊ : ℝ) :=
          sub_le_sub_left hc _
      _ ≤ _ := by
        apply (le_div_iff₀ hx).mpr
        rw [sub_mul, div_mul_cancel₀ _ hx.ne']
        have hN := mul_le_mul_of_nonneg_right hh hu0.le
        linear_combination hN
  · filter_upwards [sieving_prime_mass, wTop.eventually_ge_atTop 0, eventually_ge_atTop (1 : ℝ),
      xTop.eventually_gt_atTop 1] with u hg hw hu hx
    have hu0 := zero_lt_one.trans_le hu
    have hx0 := zero_lt_one.trans hx
    have hh := hS (sievingPrimes u) hx (fun _ hp ↦ Nat.prime_of_mem_primesLE
        (mem_filter.mp hp).1) hg
    have hcard : ((sievingPrimes u).card : ℝ) ≤ exp u := by
      have h₁ : (sievingPrimes u).card ≤ ⌊W u⌋₊ := by
        have hsub : sievingPrimes u ⊆ Icc 1 ⌊W u⌋₊ := fun p hp ↦ mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,
            Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩
        simpa using card_le_card hsub
      exact ((Nat.cast_le.mpr h₁).trans (Nat.floor_le hw)).trans (div_le_self (exp_nonneg _)
          (one_le_pow₀ hu))
    have he : exp u * exp (-(3 * u)) ≤ exp (-u) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have hco : (sievingPrimes u).card * exp (-(3 * u)) ≤ exp (-u) :=
        (mul_le_mul_of_nonneg_right hcard (exp_nonneg _)).trans he
    calc
      _ ≤ R (sievingPrimes u) (X u) * u / X u + D * (u * ((sievingPrimes u).card * exp
          (-(3 * u)))) := by
        apply (div_le_iff₀ hx0).mpr
        rw [add_mul, div_mul_cancel₀ _ hx0.ne']
        have hN := mul_le_mul_of_nonneg_right hh hu0.le
        linear_combination hN
      _ ≤ _ := by gcongr

private theorem cyclic_count_first_order : A ~[atTop] mainCount (exp eulerMascheroniConstant) := by
  have h := count_limit.comp Ltop
  have he : ∀ᶠ x : ℝ in atTop, X (L x) = x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0] with x hx h1 h2
    simp only [X, L, Function.comp_apply] at *; rw [exp_log h2, exp_log h1, exp_log hx]
  have hlim := (h.mul_const (exp eulerMascheroniConstant))
  rw [show a₀ * exp eulerMascheroniConstant = 1 by simp [a₀, ← exp_add]] at hlim
  apply isEquivalent_of_tendsto_one
  apply hlim.congr'
  filter_upwards [he] with x hx
  change (A (X (L x)) * L x / X (L x)) * exp eulerMascheroniConstant = A x / (x /
      (exp eulerMascheroniConstant * L x))
  rw [hx]; simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

end MetaMathlibExt.CyclicPowerSums

namespace MetaMathlibExt

open CyclicPowerSums in
open Classical in
/-- **Power sums of cyclic numbers.** Let $k \ge 1$ be an integer. Let $c_n$ be the $n$-th cyclic
number ($c_1 = 1$), let $C(x)$ be the number of cyclic numbers $m \le x$, and let $\gamma$ be the
Euler–Mascheroni constant. Then, as $n \to \infty$ through the natural numbers,
$$
\sum_{i=1}^{n} c_i^k \sim \frac{n c_n^k}{k+1}
\sim \frac{n^{k+1} e^{k\gamma} (\log \log \log n)^k}{k+1},
$$
and, as $x \to \infty$ through the real numbers,
$$
\sum_{m \le x,\ m \text{ cyclic}} m^k \sim \frac{C(x)\, c_{C(x)}^k}{k+1}
\sim \frac{C(x)\, x^k}{k+1}
\sim \frac{x^{k+1}}{(k+1) e^{\gamma} \log \log \log x}
\left(1 - \frac{\gamma}{\log \log \log x}\right).
$$

Source: Joel E. Cohen, *Conjectures about Primes and Cyclic Numbers*, Journal of
Integer Sequences 28 (2025), Article 25.4.7, Theorem 1 (`jis-2025-25.4.7-thm-1`). -/
public theorem sum_pow_cyclicNumbers_isEquivalent (k : ℕ) (hk : 1 ≤ k) :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    let γ := Real.eulerMascheroniConstant
    let C : ℝ → ℕ := fun x => ((Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card
    IsEquivalent atTop (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, c i ^ k)
        (fun n : ℕ => n * c n ^ k / (k + 1)) ∧
    IsEquivalent atTop (fun n : ℕ => n * c n ^ k / (k + 1))
        (fun n : ℕ => (n : ℝ) ^ (k + 1) * Real.exp (k * γ) *
          Real.log (Real.log (Real.log n)) ^ k / (k + 1)) ∧
    IsEquivalent atTop
        (fun x : ℝ => ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber, (m : ℝ) ^ k)
        (fun x : ℝ => C x * c (C x) ^ k / (k + 1)) ∧
    IsEquivalent atTop (fun x : ℝ => C x * c (C x) ^ k / (k + 1))
        (fun x : ℝ => C x * x ^ k / (k + 1)) ∧
    IsEquivalent atTop (fun x : ℝ => C x * x ^ k / (k + 1))
        (fun x : ℝ => x ^ (k + 1) / ((k + 1) * Real.exp γ * Real.log (Real.log (Real.log x))) *
          (1 - γ / Real.log (Real.log (Real.log x)))) := by
  have h := cyclic_count_first_order
  let γ := Real.eulerMascheroniConstant
  have hm : S k ~[atTop] (fun x : ℝ ↦ A x * x^k / ((k : ℝ)+1)) := by
    cases k with
    | zero => omega
    | succ j => simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using moment h j
  have hc := nth_asymptotic (Real.exp_pos γ) h
  refine ⟨?_, ?_, hm.trans (fourth k).symm, fourth k, (fifth_iff_count C γ k).mpr h⟩
  · refine ((hm.comp_tendsto cyclicNth_tendsto).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (sum_at_n hn k).symm
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change (C (c n) : ℝ) * c n ^ k / _ = _
      rw [count_nth hn]
  · apply (((IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul (hc.pow k)).div
        (IsEquivalent.refl (u := fun _ : ℕ ↦ (k : ℝ)+1))).congr_right
    filter_upwards with n
    change n * ((n : ℝ) * Real.exp γ * L n)^k / ((k : ℝ)+1) = _
    simp only [Real.exp_nat_mul, mul_pow, pow_succ, L, γ]
    ring

end MetaMathlibExt

end
