/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.CyclicNumberGaps
public import MathlibExt.NumberTheory.OppermannCyclicNumbers

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.WeakPNT
import MathlibExt.NumberTheory.MonotoneCharacterSums
import MathlibExt.NumberTheory.PollackPomeranceSieve
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh
import MathlibExt.NumberTheory.PrimeCounting.PrimeZetaTailBound
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence

/-!
# Regular variation of cyclic counting functions

`MetaMathlibExt.cyclicCountingFunctions_regularlyVarying_index_one` proves that dilation
by a positive real factor multiplies the counts of cyclic numbers, primes, and composite
cyclic numbers asymptotically by that factor. A sieve estimates the total cyclic count
using an Euler product over primes up to the iterated logarithm of the counting bound.

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1.
-/

open Asymptotics Filter Finset Topology

namespace MetaMathlibExt

private lemma log_scale_equiv {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => Real.log (a * x)) ~[atTop] Real.log := by
  have h := (IsEquivalent.refl (u := Real.log)).add_const_of_norm_tendsto_atTop
    (c := Real.log a) (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)
  apply h.congr_left
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_mul ha.ne' hx.ne', add_comm]

private lemma scaling_of_equivalent {f g : ℝ → ℝ} (h : f ~[atTop] g)
    {a : ℝ} (ha : 0 < a) (hg : Tendsto (fun x => g (a * x) / g x) atTop (𝓝 a)) :
    Tendsto (fun x => f (a * x) / f x) atTop (𝓝 a) :=
  ((h.comp_tendsto (tendsto_id.const_mul_atTop ha)).div h).symm.tendsto_nhds hg

private lemma prime_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊a * x⌋₊ : ℝ) / Nat.primeCounting ⌊x⌋₊)
      atTop (𝓝 a) := by
  apply scaling_of_equivalent Nat.isEquivalent_primeCounting ha
  have hlog := (isEquivalent_iff_tendsto_one
    ((Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually_ne_atTop 0)).mp
      (log_scale_equiv ha).symm
  have h := hlog.const_mul a
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change a * (Real.log x / Real.log (a * x)) =
    (a * x / Real.log (a * x)) / (x / Real.log x)
  by_cases hax : Real.log (a * x) = 0
  · simp [hax]
  field_simp [hax, (Real.log_pos hx).ne', (zero_lt_one.trans hx).ne']

private lemma cyclic_prime {p : ℕ} (hp : p.Prime) : IsCyclicNumber p := by
  refine ⟨hp.pos, ?_⟩
  rw [Nat.totient_prime hp]
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos zero_lt_one))

open Classical in
private noncomputable def compositeCount (x : ℝ) : ℝ :=
  ((Icc 1 ⌊x⌋₊).filter fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card

open Classical in
private noncomputable def cyclicCount (x : ℝ) : ℝ :=
  ((Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card

private lemma cyclicCount_eq (x : ℝ) (hx : 1 ≤ x) :
    cyclicCount x = compositeCount x + Nat.primeCounting ⌊x⌋₊ + 1 := by
  classical
  let c := (Icc 1 ⌊x⌋₊).filter fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime
  have hfin : (Icc 1 ⌊x⌋₊).filter IsCyclicNumber = insert 1 (c ∪ ⌊x⌋₊.primesLE) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert, mem_union, Nat.mem_primesLE, c]
    constructor
    · rintro ⟨⟨hn, hnx⟩, hc⟩
      by_cases h : n = 1
      · exact Or.inl h
      · by_cases hp : n.Prime
        · exact Or.inr (Or.inr ⟨hnx, hp⟩)
        · exact Or.inr (Or.inl ⟨⟨hn, hnx⟩, hc, by omega, hp⟩)
    · rintro (rfl | ⟨hn, hc, _, _⟩ | ⟨hn, hp⟩)
      · exact ⟨⟨le_rfl, Nat.le_floor (by simpa using hx)⟩, by simp [IsCyclicNumber]⟩
      · exact ⟨hn, hc⟩
      · exact ⟨⟨hp.one_le, hn⟩, cyclic_prime hp⟩
  have hd : Disjoint c ⌊x⌋₊.primesLE :=
    Finset.disjoint_left.mpr fun n hn hp =>
      (mem_filter.mp hn).2.2.2 (Nat.prime_of_mem_primesLE hp)
  have h1 : 1 ∉ c ∪ ⌊x⌋₊.primesLE := by simp [c, Nat.mem_primesLE, Nat.not_prime_one]
  unfold cyclicCount compositeCount
  rw [hfin, card_insert_of_notMem h1, card_union_of_disjoint hd,
    Nat.primesLE_card_eq_primeCounting]
  push_cast
  rfl

private lemma primeCount_tendsto_atTop :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)

section CharacterEstimates

open Complex MeasureTheory

private noncomputable def charKernel (s t : ℝ) : ℝ := s * t ^ (-s - 1)

private lemma integrable_charKernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (charKernel s) (Set.Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).const_mul s

private lemma integral_charKernel {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi 1, charKernel s t = 1 := by
  unfold charKernel
  rw [integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one, Real.one_rpow]
  have h : -s - 1 + 1 = -s := by ring
  rw [h]
  field_simp

private lemma charKernel_sub_bound {s u t : ℝ} (hs : 0 < s) (hsu : s ≤ u) (ht : 1 < t) :
    |charKernel s t - charKernel u t| ≤
      charKernel s t - charKernel u t + (2 * (u - s) / u) * charKernel u t := by
  have htu : t ^ (-u - 1) ≤ t ^ (-s - 1) :=
    Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
  have hu := hs.trans_le hsu
  have hidentity : (2 * (u - s) / u) * charKernel u t = 2 * (u - s) * t ^ (-u - 1) := by
    unfold charKernel
    field_simp
  rw [hidentity, abs_le]
  constructor
  · unfold charKernel
    linarith only [mul_le_mul_of_nonneg_left htu hs.le]
  · linarith only [mul_nonneg (show 0 ≤ 2 * (u - s) by linarith)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le (-u - 1))]

-- Partial summation bounds the change in a nonprincipal L-series as its exponent varies.
private lemma norm_nonprincipal_LSeries {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) :
    ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ ≤ m ∧
      ‖LSeries (fun n : ℕ => χ n) (s : ℂ) - LSeries (fun n : ℕ => χ n) (u : ℂ)‖ ≤
        2 * m * (u - s) := by
  let partialSum (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ k
  have hb (n : ℕ) : ‖partialSum n‖ ≤ m := by
    cases n with
    | zero => simp [partialSum]
    | succ n =>
      have h := DirichletCharacter.norm_sum_monotone_weights hχ (fun _ => 1) 1 n
        (Or.inl (monotone_const.monotoneOn _))
      have he : Icc 1 (n + 1) = (range (n + 1)).map (addLeftEmbedding 1) := by
        rw [range_eq_Ico, map_add_left_Ico]
        ext k
        simp only [mem_Icc, mem_Ico]
        omega
      simpa [partialSum, he, sum_map, addLeftEmbedding_apply] using h
  let S (t : ℝ) := partialSum ⌊t⌋₊
  have hS : Measurable S :=
    (Measurable.of_discrete : Measurable partialSum).comp Nat.measurable_floor
  have hIntegral {v : ℝ} (hv : 1 < v) :
      LSeries (fun n : ℕ => χ n) (v : ℂ) =
        ∫ t in Set.Ioi 1, S t * (charKernel v t : ℂ) := by
    have ho : partialSum =O[atTop] (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) :=
      IsBigO.of_bound m (Eventually.of_forall fun n => by simpa using hb n)
    rw [LSeries_eq_mul_integral _ (r := 0) le_rfl (by simpa using zero_lt_one.trans hv)
      (χ.LSeriesSummable_of_one_lt_re (by simpa)) ho, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht₀ := zero_lt_one.trans (show 1 < t from ht)
    simp only [charKernel, Complex.ofReal_mul, Complex.ofReal_cpow ht₀.le]
    change (v : ℂ) * _ = S t * ((v : ℂ) * (t : ℂ) ^ ((-v - 1 : ℝ) : ℂ))
    dsimp [S, partialSum]
    push_cast
    ring
  have hdom {v : ℝ} (hv : 0 < v) :
      ∀ᵐ t ∂volume.restrict (Set.Ioi 1),
        ‖S t * (charKernel v t : ℂ)‖ ≤ (m : ℝ) * charKernel v t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht₀ := zero_lt_one.trans (show 1 < t from ht)
    have hnn : 0 ≤ charKernel v t := by unfold charKernel; positivity
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn] using
      mul_le_mul_of_nonneg_right (hb ⌊t⌋₊) hnn
  have hInt {v : ℝ} (hv : 0 < v) :
      IntegrableOn (fun t => S t * (charKernel v t : ℂ)) (Set.Ioi 1) := by
    apply ((integrable_charKernel hv).const_mul (m : ℝ)).mono'
    · have hm : Measurable (charKernel v) := by unfold charKernel; fun_prop
      exact (hS.mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable
    · exact hdom hv
  have hs₀ := zero_lt_one.trans hs
  have hu := hs.trans_le hsu
  have hu₀ := zero_lt_one.trans hu
  rw [hIntegral hs, hIntegral hu]
  constructor
  · simpa [integral_const_mul, integral_charKernel hs₀] using
      norm_integral_le_of_norm_le ((integrable_charKernel hs₀).const_mul (m : ℝ)) (hdom hs₀)
  · rw [← integral_sub (hInt hs₀) (hInt hu₀)]
    let c := 2 * (u - s) / u
    let G (t : ℝ) := charKernel s t - charKernel u t + c * charKernel u t
    have hG : IntegrableOn G (Set.Ioi 1) :=
      ((integrable_charKernel hs₀).sub (integrable_charKernel hu₀)).add
        ((integrable_charKernel hu₀).const_mul c)
    have hib : (∫ t in Set.Ioi 1, G t) = c := by
      unfold G
      rw [integral_add (f := fun t => charKernel s t - charKernel u t)
        ((integrable_charKernel hs₀).sub (integrable_charKernel hu₀))
        ((integrable_charKernel hu₀).const_mul c),
        integral_sub (integrable_charKernel hs₀) (integrable_charKernel hu₀),
        integral_const_mul, integral_charKernel hs₀, integral_charKernel hu₀]
      ring
    calc
      _ ≤ ∫ t in Set.Ioi 1, (m : ℝ) * G t := by
        apply norm_integral_le_of_norm_le (hG.const_mul (m : ℝ))
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have h := charKernel_sub_bound hs₀ hsu (show 1 < t from ht)
        rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hb ⌊t⌋₊) h (abs_nonneg _) (Nat.cast_nonneg _)
      _ = m * c := by rw [integral_const_mul, hib]
      _ ≤ _ := by
        unfold c
        have hh : 2 * (u - s) / u ≤ 2 * (u - s) :=
          div_le_self (by linarith) hu.le
        linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

private noncomputable def primeWeight (s : ℝ) (r : Nat.Primes) : ℝ :=
  (r.val : ℝ) ^ (-s)

private lemma primeWeight_le_inv {s : ℝ} (hs : 1 < s) (r : Nat.Primes) :
    primeWeight s r ≤ (r.val : ℝ)⁻¹ := by
  unfold primeWeight
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr r.prop.one_le) (by linarith)

private lemma summable_primeWeight {s : ℝ} (hs : 1 < s) : Summable (primeWeight s) :=
  Nat.Primes.summable_rpow.mpr (by linarith)

private noncomputable def primeSquareSum : ℝ :=
  ∑' r : Nat.Primes, (r.val : ℝ) ^ (-2 : ℝ)

private lemma primeCharLog {m : ℕ} (χ : DirichletCharacter ℂ m) {s : ℝ} (hs : 1 < s) :
    |Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ -
      (∑' r : Nat.Primes, (χ r.val).re * primeWeight s r)| ≤ primeSquareSum := by
  let Z (r : Nat.Primes) : ℂ := χ r.val * (r.val : ℂ) ^ (-(s : ℂ))
  let G (r : Nat.Primes) : ℂ := -Complex.log (1 - Z r)
  have hsC : 1 < (s : ℂ).re := by simpa
  have hG : Summable G := χ.summable_neg_log_one_sub_mul_prime_cpow hsC
  have hZ (r : Nat.Primes) : (r.val : ℂ) ^ (-(s : ℂ)) = (primeWeight s r : ℂ) := by
    unfold primeWeight
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  have hnorm (r : Nat.Primes) : ‖Z r‖ ≤ primeWeight s r := by
    dsimp only [Z]
    rw [hZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold primeWeight; positivity)]
    exact mul_le_of_le_one_left (by unfold primeWeight; positivity) (χ.norm_le_one _)
  have hsumZ : Summable Z :=
    ((summable_primeWeight hs).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm).of_norm
  have hlog : Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ = ∑' r, (G r).re := by
    rw [← χ.LSeries_eulerProduct_exp_log hsC]
    change Real.log ‖Complex.exp (∑' r, G r)‖ = _
    rw [Complex.norm_exp, Real.log_exp, Complex.re_tsum hG]
  have heq : (fun r : Nat.Primes => (χ r.val).re * primeWeight s r) = fun r => (Z r).re := by
    funext r
    simp [Z, hZ, Complex.mul_re]
  rw [heq, hlog, ← (hasSum_re hG.hasSum).summable.tsum_sub (hasSum_re hsumZ.hasSum).summable]
  have habs (r : Nat.Primes) : |(G r).re - (Z r).re| ≤ (r.val : ℝ) ^ (-2 : ℝ) := by
    have hb := (hnorm r).trans (primeWeight_le_inv hs r)
    have hh := hb.trans (inv_anti₀ (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast r.prop.two_le))
    have hlt : ‖Z r‖ < 1 := hh.trans_lt (by norm_num)
    have h := norm_log_one_sub_inv_sub_self_le hlt
    have hsl := slitPlane_arg_ne_pi (mem_slitPlane_of_norm_lt_one (z := -Z r)
      (by simpa using hlt))
    rw [Complex.log_inv (1 - Z r) (by simpa [sub_eq_add_neg] using hsl)] at h
    calc
      _ ≤ ‖G r - Z r‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      _ ≤ ‖Z r‖ ^ 2 / (2 * (1 - ‖Z r‖)) := by
        convert h using 1
        field_simp [ne_of_gt (sub_pos.mpr hlt)]
      _ ≤ ‖Z r‖ ^ 2 := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_two, ← inv_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have hSq := Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  have hS := hSq.of_nonneg_of_le (fun r => abs_nonneg ((G r).re - (Z r).re)) habs
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hS)).trans
    (hS.tsum_le_tsum habs hSq)

private lemma zeta_norm_near_one :
    ∀ᶠ s : ℝ in 𝓝[>] 1, (1 / 2 : ℝ) < (s - 1) * ‖riemannZeta (s : ℂ)‖ ∧
      (s - 1) * ‖riemannZeta (s : ℂ)‖ < 2 := by
  have hmap : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
  have h := (riemannZeta_residue_one.comp hmap).norm
  simp only [norm_one, Function.comp_def] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
    h.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with s (hs : 1 < s) hlo hhi
  have he : ‖((s : ℂ) - 1) * riemannZeta (s : ℂ)‖ = (s - 1) * ‖riemannZeta (s : ℂ)‖ := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hs.le)]
  rw [he] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma principal_norm_bounds {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    ‖riemannZeta (s : ℂ)‖ / 2 ≤
        ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ p) n) (s : ℂ)‖ ∧
      ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ p) n) (s : ℂ)‖ ≤
        ‖riemannZeta (s : ℂ)‖ := by
  have hsC : 1 < (s : ℂ).re := by simpa
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have h := DirichletCharacter.LSeries_changeLevel (one_dvd p) (1 : DirichletCharacter ℂ 1) hsC
  have hχ : (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) = 1 :=
    funext fun n => MulChar.one_apply (isUnit_of_subsingleton _)
  let r : Nat.Primes := ⟨p, hp⟩
  have hpow : (p : ℂ) ^ (-(s : ℂ)) = (primeWeight s r : ℂ) := by
    unfold primeWeight
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  have hweight : primeWeight s r ≤ 1 / 2 :=
    (primeWeight_le_inv hs r).trans (by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.two_le))
  have hnonneg : 0 ≤ primeWeight s r := by unfold primeWeight; positivity
  rw [DirichletCharacter.changeLevel_one, hp.primeFactors, prod_singleton, hχ,
    LSeries_one_eq_riemannZeta hsC, MulChar.one_apply (isUnit_of_subsingleton _),
    one_mul, hpow] at h
  rw [h, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (by linarith only [hweight] : 0 ≤ 1 - primeWeight s r)]
  have hz := norm_nonneg (riemannZeta (s : ℂ))
  constructor <;> nlinarith

private lemma large_nonreal_LSeries {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 ≠ 1)
    {B s : ℝ} (hB : 16 ≤ B) (hpB : 1 + 2 * (p : ℝ) ≤ B) (hs : 1 < s)
    (hzeta : ‖riemannZeta ((s + B⁻¹ ^ 8 : ℝ) : ℂ)‖ ≤ 2 * B ^ 8) :
    B⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  let t := B⁻¹ ^ 8
  let u := s + t
  have hB₀ : 0 < B := by linarith
  have hu : 1 < u := by unfold u t; linarith [show 0 < B⁻¹ ^ 8 by positivity]
  have hsu : s ≤ u := le_add_of_nonneg_right (by unfold t; positivity)
  have hprod := χ.norm_LSeries_product_ge_one (x := u - 1) (sub_pos.mpr hu) 0
  have huC : (1 : ℂ) + (((u - 1 : ℝ) : ℂ)) = (u : ℂ) := by push_cast; ring
  simp only [Complex.ofReal_zero, mul_zero, add_zero, huC, norm_mul, norm_pow] at hprod
  have hprincipal := ((principal_norm_bounds hp hu).2.trans hzeta)
  have hsq := (norm_nonprincipal_LSeries (χ ^ 2) hχ₂ hu le_rfl).1
  by_contra! h
  have hdiff := (norm_nonprincipal_LSeries χ hχ hs hsu).2
  have huEq : u - s = t := by dsimp [u]; ring
  rw [huEq] at hdiff
  have hupper : ‖LSeries (fun n : ℕ => χ n) (u : ℂ)‖ ≤ B * t := by
    calc
      _ ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ +
        ‖LSeries (fun n : ℕ => χ n) (s : ℂ) - LSeries (fun n : ℕ => χ n) (u : ℂ)‖ :=
        norm_le_insert _ _
      _ ≤ t + 2 * p * t := add_le_add h.le hdiff
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hpB (show 0 ≤ t by positivity)]
  have hlt : (2 * B ^ 8) ^ 3 * (B * t) ^ 4 * (p : ℝ) < 1 := by
    have hb4 : 8 * (p : ℝ) < B ^ 4 := by
      have := le_self_pow₀ (show 1 ≤ B by linarith) (by decide : 3 ≠ 0)
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ B by positivity)]
    have he : (2 * B ^ 8) ^ 3 * (B * t) ^ 4 * (p : ℝ) = 8 * p / B ^ 4 := by
      dsimp [t]
      field_simp
      ring
    rw [he, div_lt_one (by positivity)]
    exact hb4
  exact hlt.not_ge (hprod.trans (by gcongr))

private lemma primeCharSum_summable {m : ℕ} (χ : DirichletCharacter ℂ m)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun r : Nat.Primes => (χ r.val).re * primeWeight s r) := by
  apply Summable.of_norm
  refine (summable_primeWeight hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
  have hw : 0 ≤ primeWeight s r := by unfold primeWeight; positivity
  rw [norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
  exact mul_le_of_le_one_left hw ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))

-- For two quadratic characters, the four Euler products have nonnegative combined
-- first-order coefficients. The remaining logarithmic terms have summable errors.
private lemma norm_quadratic_pair_LSeries {m : ℕ} (χ ψ : DirichletCharacter ℂ m)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) {s : ℝ} (hs : 1 < s) :
    Real.exp (-4 * primeSquareSum) ≤
      ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ m) n) (s : ℂ)‖ *
        ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ *
        ‖LSeries (fun n : ℕ => ψ n) (s : ℂ)‖ *
        ‖LSeries (fun n : ℕ => (χ * ψ) n) (s : ℂ)‖ := by
  let F (θ : DirichletCharacter ℂ m) (r : Nat.Primes) := (θ r.val).re * primeWeight s r
  let G (θ : DirichletCharacter ℂ m) := ‖LSeries (fun n : ℕ => θ n) (s : ℂ)‖
  have hquad (θ : DirichletCharacter ℂ m) (hθ : θ ^ 2 = 1)
      {x : ZMod m} (hx : IsUnit x) : θ x = 1 ∨ θ x = -1 := by
    have h := congrArg (fun f : DirichletCharacter ℂ m => f x) hθ
    rw [pow_two, MulChar.mul_apply, MulChar.one_apply hx] at h
    have hh : (θ x - 1) * (θ x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hh with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp h₁)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)
  have hpt (r : Nat.Primes) : 0 ≤ F 1 r + F χ r + F ψ r + F (χ * ψ) r := by
    by_cases hr : IsUnit (r.val : ZMod m)
    · have hw : 0 ≤ primeWeight s r := by unfold primeWeight; positivity
      rcases hquad χ hχ hr with hχr | hχr <;> rcases hquad ψ hψ hr with hψr | hψr <;>
        simp [F, MulChar.one_apply hr, MulChar.mul_apply, hχr, hψr]
      linarith only [hw]
    · simp [F, MulChar.map_nonunit _ hr]
  have hf (θ : DirichletCharacter ℂ m) : Summable (F θ) := primeCharSum_summable θ hs
  have hsum : 0 ≤ ∑' r, (F 1 r + F χ r + F ψ r + F (χ * ψ) r) := tsum_nonneg hpt
  rw [((hf 1).add (hf χ) |>.add (hf ψ)).tsum_add (hf (χ * ψ)),
    ((hf 1).add (hf χ)).tsum_add (hf ψ), (hf 1).tsum_add (hf χ)] at hsum
  have hlo (θ : DirichletCharacter ℂ m) :
      -primeSquareSum ≤ Real.log (G θ) - ∑' r, F θ r :=
    (abs_le.mp (primeCharLog θ hs)).1
  have hpos (θ : DirichletCharacter ℂ m) : 0 < G θ := norm_pos_iff.mpr
    (θ.LSeries_ne_zero_of_one_lt_re (by simpa))
  change _ ≤ G 1 * G χ * G ψ * G (χ * ψ)
  have h₁ := mul_pos (hpos 1) (hpos χ)
  have h₂ := mul_pos h₁ (hpos ψ)
  apply (Real.log_le_log_iff (Real.exp_pos _) (mul_pos h₂ (hpos _))).mp
  rw [Real.log_exp, Real.log_mul h₂.ne' (hpos _).ne', Real.log_mul h₁.ne' (hpos _).ne',
    Real.log_mul (hpos _).ne' (hpos _).ne']
  linarith only [hsum, hlo 1, hlo χ, hlo ψ, hlo (χ * ψ)]

private lemma raiseLevel_norm_le {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : m = p * q) (hd : p ∣ m) (χ : DirichletCharacter ℂ p) {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => (χ.changeLevel hd) n) (s : ℂ)‖ ≤
      2 * ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ := by
  subst m
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  let instNeZeroPQ : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h := DirichletCharacter.LSeries_changeLevel hd χ
    (s := (s : ℂ)) (by simpa)
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    singleton_union, prod_insert (by simpa), prod_singleton] at h
  have hz : χ (p : ZMod p) = 0 := by
    let instPrimeP : Fact p.Prime := ⟨hp⟩
    rw [ZMod.natCast_self]
    exact χ.map_nonunit not_isUnit_zero
  rw [hz, zero_mul, sub_zero, one_mul] at h
  rw [h, norm_mul]
  have hh : ‖(q : ℂ) ^ (-(s : ℂ))‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos hq.pos, neg_re, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq.one_le) (by linarith)
  have hh' : ‖χ q * (q : ℂ) ^ (-(s : ℂ))‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hh
  have hbound := norm_sub_le (1 : ℂ) (χ q * (q : ℂ) ^ (-(s : ℂ)))
  rw [norm_one] at hbound
  nlinarith [norm_nonneg (LSeries (fun n : ℕ => χ n) (s : ℂ)),
    mul_le_mul_of_nonneg_left (by linarith only [hh', hbound] :
      ‖1 - χ q * (q : ℂ) ^ (-(s : ℂ))‖ ≤ 2)
      (norm_nonneg (LSeries (fun n : ℕ => χ n) (s : ℂ)))]

private lemma conductor_prime {p : ℕ} (hp : p.Prime) {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) : χ.conductor = p := by
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  exact ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left
    (fun h => hχ (χ.eq_one_iff_conductor_eq_one.mpr h))

private lemma principal_norm_le_zeta (m : ℕ) [NeZero m] {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ m) n) (s : ℂ)‖ ≤ ‖riemannZeta (s : ℂ)‖ := by
  have hsC : 1 < (s : ℂ).re := by simpa
  have h := DirichletCharacter.LSeries_changeLevel (one_dvd m) (1 : DirichletCharacter ℂ 1) hsC
  have hχ : (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) = 1 :=
    funext fun n => MulChar.one_apply (isUnit_of_subsingleton _)
  rw [DirichletCharacter.changeLevel_one, hχ, LSeries_one_eq_riemannZeta hsC] at h
  rw [h, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
  intro p hp
  let r : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  have hpow : (p : ℂ) ^ (-(s : ℂ)) = (primeWeight s r : ℂ) := by
    unfold primeWeight
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  have hw₀ : 0 ≤ primeWeight s r := by unfold primeWeight; positivity
  have hw₁ : primeWeight s r ≤ 1 :=
    (primeWeight_le_inv hs r).trans (inv_le_one_of_one_le₀ (by exact_mod_cast r.prop.one_le))
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, hpow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hw₁)]
  linarith

private lemma quadratic_not_both_small {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (χ : DirichletCharacter ℂ p) (ψ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχ₂ : χ ^ 2 = 1) (hψ₂ : ψ ^ 2 = 1)
    {B s : ℝ} (hB : 16 ≤ B) (hpB : 1 + 2 * (p : ℝ) ≤ B) (hqB : 1 + 2 * (q : ℝ) ≤ B)
    (hBE : 32 * Real.exp (4 * primeSquareSum) ≤ B) (hs : 1 < s)
    (hzeta : ‖riemannZeta ((s + B⁻¹ ^ 8 : ℝ) : ℂ)‖ ≤ 2 * B ^ 8) :
    B⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ ∨
      B⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => ψ n) (s : ℂ)‖ := by
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  let instNeZeroQ : NeZero q := ⟨hq.ne_zero⟩
  let instNeZeroPQ : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let t := B⁻¹ ^ 8
  let u := s + t
  have hB₀ : 0 < B := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hsu : s ≤ u := le_add_of_nonneg_right ht.le
  have hu := hs.trans_le hsu
  let α := χ.changeLevel (dvd_mul_right p q)
  let β := ψ.changeLevel (dvd_mul_left q p)
  have hα₂ : α ^ 2 = 1 := by
    unfold α
    rw [← map_pow, hχ₂, map_one]
  have hβ₂ : β ^ 2 = 1 := by
    unfold β
    rw [← map_pow, hψ₂, map_one]
  have hprod : α * β ≠ 1 := by
    intro h
    have he : α = β := calc
      α = (α * β) * β := by rw [mul_assoc, ← pow_two, hβ₂, mul_one]
      _ = β := by rw [h, one_mul]
    have hα : α.conductor = p :=
      (DirichletCharacter.conductor_changeLevel χ _).trans (conductor_prime hp hχ)
    have hβ : β.conductor = q :=
      (DirichletCharacter.conductor_changeLevel ψ _).trans (conductor_prime hq hψ)
    exact hpq (hα.symm.trans (he ▸ hβ))
  by_contra! hsmall
  have hclose {m : ℕ} [NeZero m] (θ : DirichletCharacter ℂ m) (hne : θ ≠ 1)
      (hm : 1 + 2 * (m : ℝ) ≤ B)
      (h : ‖LSeries (fun n : ℕ => θ n) (s : ℂ)‖ < t) :
      ‖LSeries (fun n : ℕ => θ n) (u : ℂ)‖ ≤ B * t := by
    have hdiff := (norm_nonprincipal_LSeries θ hne hs hsu).2
    have heq : u - s = t := by dsimp [u]; ring
    rw [heq] at hdiff
    have htriangle := norm_le_insert
      (LSeries (fun n : ℕ => θ n) (s : ℂ)) (LSeries (fun n : ℕ => θ n) (u : ℂ))
    linarith only [htriangle, hdiff, h, mul_le_mul_of_nonneg_right hm ht.le]
  have hαu : ‖LSeries (fun n : ℕ => α n) (u : ℂ)‖ ≤ 2 * (B * t) :=
    (raiseLevel_norm_le hp hq hpq rfl _ χ hu).trans
      (mul_le_mul_of_nonneg_left (hclose χ hχ hpB hsmall.1) (by norm_num))
  have hβu : ‖LSeries (fun n : ℕ => β n) (u : ℂ)‖ ≤ 2 * (B * t) :=
    (raiseLevel_norm_le hq hp hpq.symm (Nat.mul_comm p q) _ ψ hu).trans
      (mul_le_mul_of_nonneg_left (hclose ψ hψ hqB hsmall.2) (by norm_num))
  have hab := (norm_nonprincipal_LSeries (α * β) hprod hu le_rfl).1
  have htriv := (principal_norm_le_zeta (p * q) hu).trans hzeta
  have hbound := norm_quadratic_pair_LSeries α β hα₂ hβ₂ hu
  have h := hbound.trans (show _ ≤ (2 * B ^ 8) * (2 * (B * t)) *
      (2 * (B * t)) * ((p * q : ℕ) : ℝ) by gcongr)
  have hpqB : ((p * q : ℕ) : ℝ) ≤ B ^ 2 := by
    push_cast
    exact (mul_le_mul (by linarith : (p : ℝ) ≤ B) (by linarith : (q : ℝ) ≤ B)
      (by positivity) hB₀.le).trans_eq (by ring)
  have hE := h.trans (mul_le_mul_of_nonneg_left hpqB (by positivity))
  have he : (2 * B ^ 8) * (2 * (B * t)) * (2 * (B * t)) * B ^ 2 = 8 / B ^ 4 := by
    dsimp [t]
    field_simp
    ring
  rw [he, le_div_iff₀ (by positivity)] at hE
  have hB4 : B ≤ B ^ 4 := le_self_pow₀ (by linarith) (by decide)
  have hE' := mul_le_mul_of_nonneg_left (hBE.trans hB4) (Real.exp_pos (-4 * primeSquareSum)).le
  have hexp : Real.exp (-4 * primeSquareSum) * (32 * (Real.exp (4 * primeSquareSum))) = 32 := by
    calc
      _ = 32 * Real.exp (-4 * primeSquareSum + 4 * primeSquareSum) := by rw [Real.exp_add]; ring
      _ = _ := by rw [show -4 * primeSquareSum + 4 * primeSquareSum = 0 by ring]; simp
  nlinarith only [hE, hE', hexp]

end CharacterEstimates

section ArithmeticEstimates

open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshWanted (brun_titchmarsh)

private def residuePrimes (N p : ℕ) : Finset ℕ :=
  N.primesLE.filter fun q => q ≡ 1 [MOD p]

private noncomputable def residueReciprocals (N p : ℕ) : ℝ :=
  ∑ q ∈ residuePrimes N p, (q : ℝ)⁻¹

private lemma residueReciprocals_mono (p : ℕ) : Monotone (residueReciprocals · p) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Nat.primesLE_mono hab)) (fun q _ _ => by positivity)

private lemma residueReciprocals_zero {p : ℕ} (hp : p.Prime) :
    residueReciprocals p p = 0 := by
  have h : residuePrimes p p = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro q hq
    obtain ⟨hq, hmod⟩ := mem_filter.mp hq
    obtain ⟨hqp, hq⟩ := Nat.mem_primesLE.mp hq
    have hdvd := (Nat.modEq_iff_dvd' hq.one_le).1 hmod.symm
    have hlt : q - 1 < p := by have := hp.pos; omega
    have hn : q - 1 ≠ 0 := by have := hq.two_le; omega
    exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
  simp [residueReciprocals, h]

private lemma dyadic_residueReciprocals {p : ℕ} (hp : p.Prime) (j : ℕ) :
    residueReciprocals (p * 2 ^ (j + 1)) p - residueReciprocals (p * 2 ^ j) p ≤
      8 / (Real.log 2 * p) * (1 / ((j : ℝ) + 1)) := by
  let A := p * 2 ^ j
  let B := p * 2 ^ (j + 1)
  have hB : B = 2 * A := by simp [B, A, pow_succ]; ring
  have hpA : p ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
  have hAB : A ≤ B := by omega
  have hpos : (0 : ℝ) < A := by exact_mod_cast hp.pos.trans_le hpA
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsub : residuePrimes A p ⊆ residuePrimes B p :=
    filter_subset_filter _ (Nat.primesLE_mono hAB)
  have hBT := brun_titchmarsh B p 1 (Nat.coprime_one_left p) hp.one_le (by have := hp.pos; omega)
  have hlog : Real.log ((B : ℝ) / p) = (j + 1 : ℕ) * Real.log 2 := by
    have h : (B : ℝ) / p = (2 : ℝ) ^ (j + 1) := by
      dsimp [B]
      push_cast [Nat.cast_pow]
      field_simp
    rw [h, Real.log_pow]
  have hphi : (p : ℝ) / 2 ≤ p.totient := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hφpos : 0 < (p.totient : ℝ) := by linarith
  unfold residueReciprocals
  change (∑ q ∈ residuePrimes B p, (q : ℝ)⁻¹) -
    (∑ q ∈ residuePrimes A p, (q : ℝ)⁻¹) ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ _ ∈ residuePrimes B p \ residuePrimes A p, (A : ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => inv_anti₀ hpos (Nat.cast_le.mpr ?_)
      obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hq
      obtain ⟨hq, hm⟩ := mem_filter.mp hmem
      by_contra! hlt
      exact hnot (mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hlt.le, Nat.prime_of_mem_primesLE hq⟩, hm⟩)
    _ ≤ (Nat.primeCountingMod B p 1 : ℝ) / A := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
        (by positivity)
    _ ≤ (2 * (B : ℝ) / ((p.totient : ℝ) * Real.log ((B : ℝ) / p))) / A :=
      div_le_div_of_nonneg_right hBT hpos.le
    _ = 4 / ((p.totient : ℝ) * ((j : ℝ) + 1) * Real.log 2) := by
      rw [hlog, hB]
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hphi (by positivity : 0 ≤ (j : ℝ) + 1)) hlog₂.le
      calc
        _ ≤ 4 / ((p : ℝ) / 2 * ((j : ℝ) + 1) * Real.log 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h
        _ = _ := by field_simp [hpR.ne', hlog₂.ne']; ring

private lemma residueReciprocals_upper {p : ℕ} (hp : p.Prime) (N : ℕ) :
    residueReciprocals N p ≤
      8 / (Real.log 2 * p) * (1 + Real.log (Nat.log 2 N + 1 : ℕ)) := by
  have hdyadic (k : ℕ) : residueReciprocals (p * 2 ^ k) p ≤
      8 / (Real.log 2 * p) * (harmonic k : ℝ) := by
    induction k with
    | zero => simpa using (residueReciprocals_zero hp).le
    | succ k ih =>
      have h := dyadic_residueReciprocals hp k
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one, mul_add]
      rw [one_div] at h
      linarith only [ih, h]
  let k := Nat.log 2 N + 1
  have hN : N ≤ p * 2 ^ k := (Nat.lt_pow_succ_log_self (b := 2) (by decide) N).le.trans
    (Nat.le_mul_of_pos_left _ hp.pos)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ((residueReciprocals_mono p hN).trans (hdyadic k)).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity))

open Complex in
private lemma residueSeries_lower {p : ℕ} (hp : p.Prime) {B s : ℝ}
    (hB : 1 ≤ B) (hs : 1 < s) (hζ : 1 / 2 ≤ (s - 1) * ‖riemannZeta (s : ℂ)‖)
    (hgood : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      B⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖) :
    (-Real.log (s - 1) - Real.log 4) / p.totient - (8 * Real.log B + primeSquareSum) ≤
      ∑' r : Nat.Primes, if r.val ≡ 1 [MOD p] then primeWeight s r else 0 := by
  classical
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  let f (χ : DirichletCharacter ℂ p) (r : Nat.Primes) := (χ r.val).re * primeWeight s r
  let D := 8 * Real.log B + primeSquareSum
  have hpos : 0 < s - 1 := sub_pos.mpr hs
  have hK : ((1 : ℝ) / 4) / (s - 1) ≤
      ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ p) n) (s : ℂ)‖ := by
    refine le_trans ((div_le_iff₀ hpos).mpr ?_) (principal_norm_bounds hp hs).1
    nlinarith only [hζ]
  have hterm (χ : DirichletCharacter ℂ p) :
      (if χ = 1 then -Real.log (s - 1) - Real.log 4 else 0) - D ≤
        ∑' r, f χ r := by
    have h := (abs_le.mp (primeCharLog χ hs)).2
    change Real.log ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖ - (∑' r, f χ r) ≤
      primeSquareSum at h
    by_cases htriv : χ = 1
    · subst χ
      have hlo := Real.log_le_log (by positivity : 0 < ((1 : ℝ) / 4) / (s - 1)) hK
      rw [Real.log_div (by norm_num) hpos.ne', one_div, Real.log_inv] at hlo
      simp only [ite_true]
      unfold D
      linarith only [hlo, h, Real.log_nonneg hB]
    · have hB₀ : 0 < B := zero_lt_one.trans_le hB
      have hlo := Real.log_le_log (by positivity : 0 < B⁻¹ ^ 8) (hgood χ htriv)
      rw [Real.log_pow, Real.log_inv] at hlo
      simp only [ite_false, htriv]
      unfold D
      norm_num at hlo
      linarith only [hlo, h]
  have hord (r : Nat.Primes) :
      (∑ χ : DirichletCharacter ℂ p, f χ r) =
        (p.totient : ℝ) * (if r.val ≡ 1 [MOD p] then primeWeight s r else 0) := by
    have h := congrArg Complex.re (DirichletCharacter.sum_char_inv_mul_char_eq ℂ
      (isUnit_one : IsUnit (1 : ZMod p)) (r.val : ZMod p))
    change (∑ χ : DirichletCharacter ℂ p, χ (1 : ZMod p)⁻¹ * χ (r.val : ZMod p)).re =
      (if 1 = (r.val : ZMod p) then (p.totient : ℂ) else 0).re at h
    have hone : (1 : ZMod p)⁻¹ = 1 := by
      let instPrimeP : Fact p.Prime := ⟨hp⟩
      exact inv_one
    simp only [hone, map_one, one_mul, Complex.re_sum] at h
    simp only [f, ← sum_mul]
    by_cases he : r.val ≡ 1 [MOD p]
    · have he' : (r.val : ZMod p) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff ..).mpr he
      rw [ite_eq_left he'.symm, Complex.natCast_re] at h
      rw [ite_eq_left he, h]
    · have he' : (r.val : ZMod p) ≠ 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff ..).not.mpr he
      rw [ite_eq_right he'.symm, Complex.zero_re] at h
      rw [ite_eq_right he, h, zero_mul, mul_zero]
  have hcard : Fintype.card (DirichletCharacter ℂ p) = p.totient :=
    Nat.card_eq_fintype_card.symm.trans
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p)
  have hb := sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ p))) fun χ _ => hterm χ
  rw [sum_sub_distrib, sum_const, card_univ, hcard, nsmul_eq_mul,
    ← Summable.tsum_finsetSum (f := f) (fun χ _ => primeCharSum_summable χ hs)] at hb
  simp only [sum_ite_eq', mem_univ, ite_true, hord, tsum_mul_left] at hb
  have hφ : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  rw [sub_le_iff_le_add, div_le_iff₀ hφ]
  dsimp [D] at hb
  linarith only [hb]

private lemma residueSeries_le_reciprocals {x : ℝ} (hx : Real.exp 1 ≤ x) (p : ℕ) :
    (∑' r : Nat.Primes, if r.val ≡ 1 [MOD p] then primeWeight (1 + (Real.log x)⁻¹) r
      else 0) ≤ residueReciprocals ⌊x⌋₊ p + 1 := by
  classical
  have hx₀ := (Real.exp_pos 1).trans_le hx
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hx
  let δ := (Real.log x)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hlog
  have hE : Real.exp (1 / δ) = x := by
    simp [δ, Real.exp_log hx₀]
  let s := 1 + δ
  have hs : 1 < s := lt_add_of_pos_right _ hδ
  let w (r : Nat.Primes) := if r.val ≡ 1 [MOD p] then primeWeight s r else 0
  have hW (r : Nat.Primes) : 0 ≤ w r ∧ w r ≤ primeWeight s r := by
    have hnn : 0 ≤ primeWeight s r := by unfold primeWeight; positivity
    by_cases hr : r.val ≡ 1 [MOD p] <;> simp [w, hr, hnn]
  have hsum := (summable_primeWeight hs).of_nonneg_of_le (fun r => (hW r).1)
    (fun r => (hW r).2)
  let embed : (↥(Nat.primesLE ⌊x⌋₊)) ↪ Nat.Primes :=
    ⟨fun r => ⟨r.val, Nat.prime_of_mem_primesLE r.prop⟩,
      fun a b h => Subtype.ext (congrArg (fun r : Nat.Primes => r.val) h)⟩
  let small := (Nat.primesLE ⌊x⌋₊).attach.map embed
  have hsmall (r : Nat.Primes) : r ∈ small ↔ (r.val : ℝ) ≤ x := by
    simp only [small, Finset.mem_map, mem_attach, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact (Nat.le_floor_iff hx₀.le).mp (Nat.le_of_mem_primesLE v.prop)
    · intro hr
      exact ⟨⟨r.val, Nat.mem_primesLE.mpr ⟨Nat.le_floor hr, r.prop⟩⟩, rfl⟩
  have hhead : (∑ r ∈ small, w r) ≤ residueReciprocals ⌊x⌋₊ p := by
    unfold residueReciprocals residuePrimes small
    rw [sum_map, sum_filter, ← sum_attach (Nat.primesLE ⌊x⌋₊)]
    refine sum_le_sum fun r _ => ?_
    change (if r.val ≡ 1 [MOD p] then primeWeight s (embed r) else 0) ≤ _
    split_ifs
    · exact primeWeight_le_inv hs _
    · exact le_rfl
  have htail : (∑' r : {r : Nat.Primes // r ∉ small}, w r.val) ≤ 1 := by
    let e : {r : Nat.Primes // r ∉ small} ≃ {p : ℕ // p.Prime ∧ Real.exp (1 / δ) < p} :=
      { toFun := fun r => ⟨r.val.val, r.val.prop, by simpa only [hE, hsmall, not_le] using r.prop⟩
        invFun := fun p => ⟨⟨p.val, p.prop.1⟩, fun hm =>
          (show x < (p.val : ℝ) by simpa only [hE] using p.prop.2).not_ge
            ((hsmall ⟨p.val, p.prop.1⟩).mp hm)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hb := tsum_rpow_neg_primes_gt_exp_inv_le hδ hδ₁
    have hb' : (∑' r : {r : Nat.Primes // r ∉ small}, primeWeight s r.val) ≤ 1 :=
      (e.tsum_eq (fun r => (r.val : ℝ) ^ (-(1 + δ)))).trans_le (hb.trans (by norm_num))
    have hwsmall : Summable (fun r : {r : Nat.Primes // r ∉ small} => w r.val) :=
      hsum.subtype (fun r => r ∉ small)
    have hwlarge : Summable (fun r : {r : Nat.Primes // r ∉ small} => primeWeight s r.val) :=
      (summable_primeWeight hs).subtype (fun r => r ∉ small)
    refine le_trans ?_ hb'
    exact hwsmall.tsum_le_tsum (g := fun r : {r : Nat.Primes // r ∉ small} =>
      primeWeight s r.val) (fun r => (hW r.val).2) hwlarge
  change (∑' r, w r) ≤ _
  rw [← hsum.sum_add_tsum_subtype_compl small]
  exact add_le_add hhead htail

open Classical in
private noncomputable def siftedNaturals (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => ∀ p ∈ s, ¬p ∣ n

private lemma small_prime_not_dvd_of_cyclic {p q n : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hmod : q ≡ 1 [MOD p]) (hpn : p ∣ n)
    (hc : IsCyclicNumber n) : ¬q ∣ n := by
  intro hqn
  have h := (Nat.modEq_iff_dvd' hq.one_le).mp hmod.symm
  rw [← Nat.totient_prime hq] at h
  exact (hp.coprime_iff_not_dvd.mp (hc.2.coprime_dvd_left hpn))
    (h.trans (Nat.totient_dvd_of_dvd hqn))

private lemma bad_cyclic_obstruction {n : ℕ} (hn : 0 < n) (h : ¬IsCyclicNumber n) :
    (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≡ 1 [MOD p] ∧ p * q ∣ n := by
  classical
  by_cases hs : Squarefree n
  · right
    have hc : ¬n.Coprime n.totient := fun hc => h ⟨hn, hc⟩
    have hd : ∃ p, p.Prime ∧ p ∣ n ∧ p ∣ n.totient := by
      by_contra! he
      exact hc (Nat.coprime_of_dvd he)
    obtain ⟨p, hp, hpn, ht⟩ := hd
    have he : n.totient = ∏ q ∈ n.primeFactors, (q - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self hn, one_mul]
    rw [he, hp.prime.dvd_finsetProd_iff] at ht
    obtain ⟨q, hq, hd⟩ := ht
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hmod := ((Nat.modEq_iff_dvd' hqP.one_le).mpr hd).symm
    have hne : p ≠ q := by
      rintro rfl
      have h₁ := hp.two_le
      exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p - 1 < p)) hd
    exact ⟨p, q, hp, hqP, hmod, ((Nat.coprime_primes hp hqP).2 hne).mul_dvd_of_dvd_of_dvd
      hpn (Nat.dvd_of_mem_primeFactors hq)⟩
  · left
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    exact ⟨p, hp, by simpa only [pow_two] using hd⟩

private lemma card_positive_multiples_le (N d : ℕ) :
    (((Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ N / (d : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by ext n; simp [Nat.lt_iff_add_one_le]
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

private lemma sum_inv_sq_tail_le {N y : ℕ} (hy : 0 < y) :
    ∑ p ∈ N.primesLE \ y.primesLE, (p : ℝ)⁻¹ ^ 2 ≤ (y : ℝ)⁻¹ := by
  have hsub : N.primesLE \ y.primesLE ⊆ Ioc y (max y N) := by
    intro p hp
    obtain ⟨hpN, hpY⟩ := mem_sdiff.mp hp
    refine mem_Ioc.mpr ⟨?_, (Nat.le_of_mem_primesLE hpN).trans (le_max_right _ _)⟩
    exact lt_of_not_ge fun h => hpY (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hpN⟩)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  simpa only [inv_pow] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hy.ne' (le_max_left y N)).trans
    (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))

-- A noncyclic survivor contributes either a prime square or two primes with q ≡ 1 mod p.
private lemma sifted_le_cyclic_add_error (N y : ℕ) (hy : 0 < y) :
    ((siftedNaturals N y.primesLE).card : ℝ) ≤ cyclicCount N +
      (N : ℝ) * (1 + 8 / Real.log 2 * (1 + Real.log (Nat.log 2 N + 1 : ℕ))) / y := by
  classical
  let P := N.primesLE \ y.primesLE
  let multiples (d : ℕ) := (Icc 1 N).filter (d ∣ ·)
  let cover (p : ℕ) := multiples (p ^ 2) ∪
    (residuePrimes N p).biUnion fun q => multiples (p * q)
  have hsub : siftedNaturals N y.primesLE ⊆
      (Icc 1 N).filter IsCyclicNumber ∪ P.biUnion cover := by
    intro n hn
    obtain ⟨hnI, hr⟩ := mem_filter.mp hn
    have hn₀ : 0 < n := (mem_Icc.mp hnI).1
    have hnN := (mem_Icc.mp hnI).2
    have hm {p : ℕ} (hp : p.Prime) (h : p ∣ n) : p ∈ P :=
      mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn₀ h).trans hnN, hp⟩,
        fun hpY => hr p hpY h⟩
    by_cases hc : IsCyclicNumber n
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hc⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ?_)
      rcases bad_cyclic_obstruction hn₀ hc with ⟨p, hp, hd⟩ | ⟨p, q, hp, hq, hmod, hd⟩
      · refine ⟨p, hm hp ((dvd_pow_self _ (by decide)).trans hd), ?_⟩
        exact mem_union_left _ (mem_filter.mpr ⟨hnI, hd⟩)
      · refine ⟨p, hm hp ((dvd_mul_right p q).trans hd), mem_union_right _ (mem_biUnion.mpr ?_)⟩
        have hqN := (Nat.le_of_dvd hn₀ ((dvd_mul_left q p).trans hd)).trans hnN
        exact ⟨q, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqN, hq⟩, hmod⟩,
          mem_filter.mpr ⟨hnI, hd⟩⟩
  have hbound (p : ℕ) (hp : p ∈ P) :
      ((cover p).card : ℝ) ≤
        (N : ℝ) * (1 + 8 / Real.log 2 * (1 + Real.log (Nat.log 2 N + 1 : ℕ))) * (p : ℝ)⁻¹ ^ 2 := by
    have hpp := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hs : ((multiples (p ^ 2)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
      rw [← Nat.cast_pow]
      exact card_positive_multiples_le N (p ^ 2)
    have hpair (q : ℕ) (_hq : q ∈ residuePrimes N p) :
        ((multiples (p * q)).card : ℝ) ≤ (N : ℝ) / p * (q : ℝ)⁻¹ := by
      simpa only [Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_assoc] using
        card_positive_multiples_le N (p * q)
    have hb : ((cover p).card : ℝ) ≤ ((multiples (p ^ 2)).card : ℝ) +
        ∑ q ∈ residuePrimes N p, ((multiples (p * q)).card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    refine hb.trans ((add_le_add hs (sum_le_sum hpair)).trans ?_)
    rw [← mul_sum]
    have H := mul_le_mul_of_nonneg_left (residueReciprocals_upper hpp N)
      (by positivity : 0 ≤ (N : ℝ) / p)
    change (N : ℝ) / p * (∑ q ∈ residuePrimes N p, (q : ℝ)⁻¹) ≤ _ at H
    refine (add_le_add (le_refl _) H).trans_eq ?_
    ring
  have hcnt : ((siftedNaturals N y.primesLE).card : ℝ) ≤
      cyclicCount N + ∑ p ∈ P, ((cover p).card : ℝ) := by
    unfold cyclicCount
    rw [Nat.floor_natCast]
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hK : 0 ≤ (N : ℝ) * (1 + 8 / Real.log 2 *
      (1 + Real.log (Nat.log 2 N + 1 : ℕ))) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine hcnt.trans (add_le_add (le_refl _) ((sum_le_sum hbound).trans ?_))
  rw [← mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hy) hK

-- If a cyclic number has a small prime divisor p, its quotient by p avoids every
-- prime congruent to one modulo p. Apply the sieve to those quotients.
private lemma cyclic_le_sifted_add_error :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} {T : ℕ} {B : ℝ} {s : Finset ℕ},
      (∀ p ∈ s, p.Prime ∧ 1 < x / p ∧ T ≤ ⌊x / p⌋₊ ∧ B ≤ residueReciprocals T p) →
      cyclicCount x ≤ ((siftedNaturals ⌊x⌋₊ s).card : ℝ) +
        (s.card : ℝ) * (C * x * Real.exp (-B)) := by
  classical
  obtain ⟨C, hC, sieve⟩ := card_free_of_prime_set_le_exp_neg_sum_inv
  refine ⟨C, hC, fun {x T B s} hs => ?_⟩
  let base := (Icc 1 ⌊x⌋₊).filter IsCyclicNumber
  let multiples (p : ℕ) := base.filter (p ∣ ·)
  have hbound (p : ℕ) (hp : p ∈ s) : ((multiples p).card : ℝ) ≤ C * x * Real.exp (-B) := by
    obtain ⟨hpP, hx, hT, hB⟩ := hs p hp
    let Q : Set ℕ := residuePrimes T p
    let bound := (Icc 1 ⌊x / p⌋₊).filter fun k => ∀ q ∈ Q, ¬q ∣ k
    have hle : (multiples p).card ≤ bound.card := by
      apply card_le_card_of_injOn (fun n : ℕ => n / p)
      · intro n hn
        obtain ⟨hn, hpn⟩ := mem_filter.mp hn
        obtain ⟨hI, hc⟩ := mem_filter.mp hn
        have hpos := (mem_Icc.mp hI).1
        have hn : (n : ℝ) ≤ x := (Nat.le_floor_iff (by
          have hpR : (0 : ℝ) < p := by exact_mod_cast hpP.pos
          linarith only [(one_lt_div hpR).mp hx, hpR])).mp (mem_Icc.mp hI).2
        have he := Nat.div_mul_cancel hpn
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd hpos hpn) hpP.pos
        · apply (le_div_iff₀ (by exact_mod_cast hpP.pos)).mpr
          rw [← Nat.cast_mul, he]
          exact hn
        · intro q hq hqk
          obtain ⟨hq, hmod⟩ := mem_filter.mp hq
          exact small_prime_not_dvd_of_cyclic (Nat.prime_of_mem_primesLE hq) hpP hmod hpn hc
            (he ▸ hqk.trans (dvd_mul_right (n / p) p))
      · intro n hn m hm he
        change n / p = m / p at he
        rw [← Nat.div_mul_cancel (mem_filter.mp hn).2,
          ← Nat.div_mul_cancel (mem_filter.mp hm).2, he]
    have he : (Iic ⌊x / p⌋₊).filter (· ∈ Q) = residuePrimes T p := by
      ext q
      simp only [mem_filter, mem_Iic, Q, mem_coe]
      exact ⟨And.right, fun h => ⟨(Nat.le_of_mem_primesLE (mem_filter.mp h).1).trans hT, h⟩⟩
    have hv := sieve Q (fun q hq => Nat.prime_of_mem_primesLE (mem_filter.mp hq).1) (x / p) hx
    have hv' : (bound.card : ℝ) ≤ C * (x / p) *
        Real.exp (-(∑ q ∈ (Iic ⌊x / p⌋₊).filter (· ∈ Q), (1 : ℝ) / q)) := by
      convert! hv using 1 <;> congr!
    rw [he] at hv'
    simp only [one_div] at hv'
    have hpR : 0 < (p : ℝ) := by exact_mod_cast hpP.pos
    have hx₀ : 0 < x := hpR.trans ((one_lt_div hpR).mp hx)
    have hx_le : x / p ≤ x := div_le_self hx₀.le (by exact_mod_cast hpP.one_le)
    exact (Nat.cast_le.mpr hle).trans (hv'.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hx_le hC.le)
        (Real.exp_le_exp.mpr (neg_le_neg hB)) (Real.exp_nonneg _) (by positivity)))
  have hsub : base ⊆ siftedNaturals ⌊x⌋₊ s ∪ s.biUnion multiples := by
    intro n hn
    by_cases h : ∀ p ∈ s, ¬p ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, h⟩)
    · push Not at h
      obtain ⟨p, hp, hd⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hn, hd⟩⟩)
  have hcard : cyclicCount x ≤ ((siftedNaturals ⌊x⌋₊ s).card : ℝ) +
      ∑ p ∈ s, ((multiples p).card : ℝ) := by
    unfold cyclicCount
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  refine hcard.trans (add_le_add (le_refl _) ((sum_le_sum hbound).trans_eq ?_))
  rw [sum_const, nsmul_eq_mul]

private noncomputable def siftDensity (s : Finset ℕ) : ℝ :=
  let modulus := ∏ p ∈ s, p
  (modulus.totient : ℝ) / modulus

private lemma siftDensity_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < siftDensity s := by
  have hM : 0 < ∏ p ∈ s, p := prod_pos fun p hp => (hs p hp).pos
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)) (Nat.cast_pos.mpr hM)

private lemma siftDensity_le_one (s : Finset ℕ) : siftDensity s ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le _)) (Nat.cast_nonneg _)

private lemma siftDensity_eq_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    siftDensity s = ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos fun p hp => (hs p hp).pos
  have he := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
  rw [show M.primeFactors = s from Nat.primeFactors_prod hs] at he
  push_cast at he
  change (M.totient : ℝ) / M = _
  rw [he, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

private lemma siftDensity_sdiff {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    siftDensity t = siftDensity (t \ s) * siftDensity s := by
  rw [siftDensity_eq_prod ht,
    siftDensity_eq_prod (s := t \ s) (fun p hp => ht p (mem_sdiff.mp hp).1),
    siftDensity_eq_prod (s := s) (fun p hp => ht p (hst hp))]
  exact (prod_sdiff hst).symm

private lemma siftDensity_antitone {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    siftDensity t ≤ siftDensity s := by
  rw [siftDensity_sdiff hst ht]
  exact mul_le_of_le_one_left (siftDensity_pos fun p hp => ht p (hst hp)).le (siftDensity_le_one _)

private lemma sifted_card_estimate {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {x : ℝ} (hx : 0 ≤ x) :
    |((siftedNaturals ⌊x⌋₊ s).card : ℝ) - x * siftDensity s| ≤
      (∏ p ∈ s, (p : ℝ)) + 1 := by
  classical
  let M : ℕ := ∏ p ∈ s, p
  let N := ⌊x⌋₊
  let block (n : ℕ) := (Ico 1 (1 + n)).filter M.Coprime
  have hM : 0 < M := prod_pos fun p hp => (hs p hp).pos
  have hc (n : ℕ) : M.Coprime n ↔ ∀ p ∈ s, ¬p ∣ n := by
    constructor
    · intro h p hp hd
      exact (hs p hp).coprime_iff_not_dvd.mp
        (h.coprime_dvd_left (dvd_prod_of_mem id hp)) hd
    · intro h
      apply Nat.coprime_of_dvd fun p hp hpM hpn => ?_
      have hpt : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne'⟩
      rw [show M.primeFactors = s from Nat.primeFactors_prod hs] at hpt
      exact h p hpt hpn
  have hcount (n : ℕ) : siftedNaturals n s = block n := by
    ext k
    simp only [siftedNaturals, block, mem_filter, mem_Icc, mem_Ico]
    exact and_congr (by omega) (hc k).symm
  have hblock (k : ℕ) : (block (k * M)).card = k * M.totient := by
    induction k with
    | zero => simp [block]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      have h₁ : 1 ≤ 1 + k * M := by omega
      have h₂ : 1 + k * M ≤ (1 + k * M) + M := by omega
      change ((Ico 1 (1 + (k * M + M))).filter M.Coprime).card = _
      rw [← Nat.add_assoc, ← Ico_union_Ico_eq_Ico h₁ h₂, filter_union,
        card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
        Nat.filter_coprime_Ico_eq_totient, ← ih]
  have hmono : Monotone fun n => (block n).card := by
    intro i j hij
    apply card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))
  have hloN := Nat.div_mul_le_self N M
  have hhiN : N < (N / M + 1) * M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  have hS₁ := hmono hloN
  have hS₂ := hmono hhiN.le
  dsimp only at hS₁ hS₂
  rw [hblock, ← hcount] at hS₁
  rw [hblock, ← hcount] at hS₂
  have hreal : (M.totient : ℝ) = (M : ℝ) * siftDensity s := by
    change (M.totient : ℝ) = M * ((M.totient : ℝ) / M)
    field_simp [Nat.cast_ne_zero.mpr hM.ne']
  have hD₀ := (siftDensity_pos hs).le
  have hD₁ := siftDensity_le_one s
  have hbase : (((N / M : ℕ) : ℝ)) * M ≤ x := by
    have hn : (N / M) * M ≤ N := Nat.div_mul_le_self _ _
    exact (by exact_mod_cast hn : ((N / M : ℕ) : ℝ) * M ≤ N).trans (Nat.floor_le hx)
  have hceil : x ≤ ((((N / M : ℕ) : ℝ)) + 1) * M := by
    have hn : N < ((N / M) + 1) * M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
    have hn' : (N : ℝ) + 1 ≤ ((((N / M : ℕ) : ℝ)) + 1) * M := by
      exact_mod_cast hn
    exact (Nat.lt_floor_add_one x).le.trans hn'
  rw [← Nat.cast_prod]
  change |((siftedNaturals N s).card : ℝ) - x * siftDensity s| ≤ (M : ℝ) + 1
  have hlo := (show ((N / M : ℕ) : ℝ) * M.totient ≤
      ((siftedNaturals N s).card : ℝ) by exact_mod_cast hS₁)
  have hhi := (show ((siftedNaturals N s).card : ℝ) ≤
      (((N / M : ℕ) : ℝ) + 1) * M.totient by exact_mod_cast hS₂)
  rw [hreal] at hlo hhi
  have hd := mul_le_mul_of_nonneg_left hD₁ (Nat.cast_nonneg (α := ℝ) M)
  exact abs_le.mpr ⟨by nlinarith only [hlo, hd, mul_le_mul_of_nonneg_right hceil hD₀],
    by nlinarith only [hhi, hd, mul_le_mul_of_nonneg_right hbase hD₀]⟩

private lemma moduli_le_exp {s : Finset ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hs : s ⊆ (⌊y⌋₊).primesLE) : (∏ p ∈ s, (p : ℝ)) ≤ Real.exp (Real.log 4 * y) := by
  have h := Chebyshev.theta_le_log4_mul_x hy
  rw [Chebyshev.theta_eq_log_primorial] at h
  have hpos : (0 : ℝ) < (primorial ⌊y⌋₊ : ℝ) := by exact_mod_cast primorial_pos _
  refine le_trans ?_ ((Real.log_le_iff_le_exp hpos).mp h)
  have hsub := prod_le_prod_of_subset_of_one_le hs
    (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)
  rw [primorial_eq_prod_primesLE, ← Nat.cast_prod]
  exact Nat.cast_le.mpr hsub

open Complex in
private def largeCharacters (s B : ℝ) (p : ℕ) : Prop :=
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
    B⁻¹ ^ 8 ≤ ‖LSeries (fun n : ℕ => χ n) (s : ℂ)‖

private lemma exceptional_prime_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {s B : ℝ} (hs : 1 < s) (hB : 16 ≤ B) (hBE : 32 * Real.exp (4 * primeSquareSum) ≤ B)
    (hpB : 1 + 2 * (p : ℝ) ≤ B) (hqB : 1 + 2 * (q : ℝ) ≤ B)
    (hzeta : ‖riemannZeta ((s + B⁻¹ ^ 8 : ℝ) : ℂ)‖ ≤ 2 * B ^ 8)
    (hpbad : ¬largeCharacters s B p) (hqbad : ¬largeCharacters s B q) : p = q := by
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have instNeZeroQ : NeZero q := ⟨hq.ne_zero⟩
  by_contra hne
  unfold largeCharacters at hpbad hqbad
  push Not at hpbad hqbad
  obtain ⟨χ, hχ, hχs⟩ := hpbad
  obtain ⟨ψ, hψ, hψs⟩ := hqbad
  have hχ₂ : χ ^ 2 = 1 := by
    by_contra h
    exact hχs.not_ge (large_nonreal_LSeries hp χ hχ h hB hpB hs hzeta)
  have hψ₂ : ψ ^ 2 = 1 := by
    by_contra h
    exact hψs.not_ge (large_nonreal_LSeries hq ψ hψ h hB hqB hs hzeta)
  exact (quadratic_not_both_small hp hq hne χ ψ hχ hψ hχ₂ hψ₂ hB hpB hqB hBE
    hs hzeta).elim hχs.not_ge hψs.not_ge

private lemma eventually_largeCharacters {s B : ℝ → ℝ}
    (hs : Tendsto s atTop (𝓝[>] 1)) (hB : Tendsto B atTop atTop)
    {p : ℕ} (hp : p.Prime) :
    ∀ᶠ x in atTop, largeCharacters (s x) (B x) p := by
  classical
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hδ : Tendsto (fun x => (B x)⁻¹ ^ 8) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hB).pow 8
  unfold largeCharacters
  apply eventually_all.mpr
  intro χ
  by_cases hχ : χ = 1
  · exact Eventually.of_forall fun _ h => (h hχ).elim
  · have hcont := (χ.differentiable_LFunction hχ).continuous
    have hcont' : Continuous (fun x : ℝ => χ.LFunction (x : ℂ)) :=
      hcont.comp Complex.continuous_ofReal
    have ht := hcont'.continuousAt.tendsto.comp (hs.mono_right nhdsWithin_le_nhds)
    have hpos : 0 < ‖χ.LFunction (1 : ℂ)‖ :=
      norm_pos_iff.mpr (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simp))
    have hd := ht.norm.sub hδ
    rw [sub_zero] at hd
    filter_upwards [hs.eventually self_mem_nhdsWithin,
      hd.eventually_const_lt hpos] with x (hx : 1 < s x) hxδ _
    change 0 < ‖χ.LFunction (s x : ℂ)‖ - (B x)⁻¹ ^ 8 at hxδ
    rw [χ.LFunction_eq_LSeries (by simpa using hx)] at hxδ
    linarith

private lemma siftDensity_log_diff {s t : Finset ℕ} (hst : s ⊆ t)
    (ht : ∀ p ∈ t, p.Prime) :
    |Real.log (siftDensity t) - Real.log (siftDensity s)| ≤
      2 * ∑ p ∈ t \ s, (p : ℝ)⁻¹ := by
  have ht' : ∀ p ∈ t \ s, p.Prime := fun p hp => ht p (mem_sdiff.mp hp).1
  have hs' : ∀ p ∈ s, p.Prime := fun p hp => ht p (hst hp)
  have he := siftDensity_sdiff hst ht
  rw [he, Real.log_mul (siftDensity_pos ht').ne' (siftDensity_pos hs').ne', add_sub_cancel_right]
  have hlog := Real.log_nonpos (siftDensity_pos ht').le (siftDensity_le_one _)
  rw [abs_of_nonpos hlog]
  rw [siftDensity_eq_prod ht', Real.log_prod (fun p hp => (sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (ht' p hp).one_lt))).ne'),
    ← sum_neg_distrib, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (ht' p hp).two_le
  have hu₀ : 0 < (p : ℝ)⁻¹ := by positivity
  have hu : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hv : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  refine h.trans ?_
  have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - (p : ℝ)⁻¹) by linarith)
    hu₀.le
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hv]
  nlinarith only [hmul]

private lemma log_siftDensity_primesLE {y z : ℕ} (hy : 1 < y) (hyz : y ≤ z) :
    |Real.log (siftDensity z.primesLE) - Real.log (siftDensity y.primesLE)| ≤
      8 * (Real.log ((z : ℝ) / y) + Real.log 2) / Real.log y := by
  let W (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, Real.log p / p
  have hmono : Monotone W := by
    intro a b hab
    exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hab) fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hstep (i : ℕ) : W (y * 2 ^ (i + 1)) - W (y * 2 ^ i) ≤ 2 * Real.log 4 := by
    have he : y * 2 ^ (i + 1) = 2 * (y * 2 ^ i) := by rw [pow_succ]; ring
    rw [he]
    have hsub : (y * 2 ^ i).primesLE ⊆ (2 * (y * 2 ^ i)).primesLE :=
      Nat.primesLE_mono (by omega)
    simpa only [W, sum_sdiff_eq_sub hsub] using Nat.sum_primesLE_sdiff_log_div_le (y * 2 ^ i)
  have hsum (k : ℕ) : W (y * 2 ^ k) - W y ≤ 2 * Real.log 4 * (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith only [ih, hstep k]
  let k := Nat.log 2 (z / y) + 1
  have hy₀ : 0 < y := by omega
  have hzbound : z ≤ y * 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (z / y)
    exact ((Nat.div_lt_iff_lt_mul hy₀).mp h).le.trans_eq (Nat.mul_comm _ _)
  have hk : (k : ℝ) * Real.log 2 ≤ Real.log ((z : ℝ) / y) + Real.log 2 := by
    have h₀ : z / y ≠ 0 := by exact Nat.ne_of_gt (Nat.div_pos hyz hy₀)
    have hN := Nat.pow_log_le_self 2 h₀
    have hcast : (2 : ℝ) ^ Nat.log 2 (z / y) ≤ (z : ℝ) / y :=
      (by exact_mod_cast hN : (2 : ℝ) ^ Nat.log 2 (z / y) ≤ (z / y : ℕ)).trans
        (Nat.cast_div_le (α := ℝ) (m := z) (n := y))
    have hh := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow] at hh
    dsimp [k]
    push_cast
    linarith only [hh]
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  have hweight : (∑ p ∈ z.primesLE \ y.primesLE, (p : ℝ)⁻¹) ≤ (W z - W y) / Real.log y := by
    dsimp only [W]
    rw [← sum_sdiff_eq_sub (Nat.primesLE_mono hyz), sum_div]
    refine sum_le_sum fun p hp => (le_div_iff₀ hlogy).mpr ?_
    have hpy : y < p := lt_of_not_ge fun h => (mem_sdiff.mp hp).2
      (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1⟩)
    have h := Real.log_le_log (Nat.cast_pos.mpr hy₀ : 0 < (y : ℝ)) (Nat.cast_le.mpr hpy.le)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hlog₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hW := ((sub_le_sub_right (hmono hzbound) _).trans (hsum k))
  have hW' : W z - W y ≤ 4 * (Real.log ((z : ℝ) / y) + Real.log 2) := by
    rw [hlog₄] at hW
    linarith only [hW, hk]
  refine (siftDensity_log_diff (Nat.primesLE_mono hyz)
    (fun p hp => Nat.prime_of_mem_primesLE hp)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hweight.trans
    (div_le_div_of_nonneg_right hW' hlogy.le)) (by norm_num)).trans_eq ?_
  ring

private lemma siftDensity_primesLE_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 3 ≤ y → c / (Real.log y + 2) ≤ siftDensity (⌊y⌋₊.primesLE) := by
  obtain ⟨c, hc, hφ⟩ := totient_div_gg_and_sigma_div_ll_log_log.1
  refine ⟨c, hc, fun y hy => ?_⟩
  let M := primorial ⌊y⌋₊
  have h3 : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hM : 6 ≤ M := by
    have h := primorial_mono h3
    norm_num [primorial] at h
    exact h
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMlog : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hMloglog : 0 < Real.log (Real.log (M : ℝ)) := by
    apply Real.log_pos
    apply (Real.lt_log_iff_exp_lt hM₀).mpr
    exact Real.exp_one_lt_d9.trans_le ((by norm_num : (2.7182818286 : ℝ) ≤ 6).trans
      (Nat.cast_le.mpr hM))
  have hθ := Chebyshev.theta_le_log4_mul_x (show 0 ≤ y by linarith)
  rw [Chebyshev.theta_eq_log_primorial] at hθ
  have hle : Real.log (Real.log (M : ℝ)) ≤ Real.log y + 2 := calc
    _ ≤ Real.log (Real.log 4 * y) := Real.log_le_log hMlog hθ
    _ = Real.log (Real.log 4) + Real.log y :=
      Real.log_mul (Real.log_pos (by norm_num)).ne' (by linarith)
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
  have he : (M.totient : ℝ) / M = siftDensity (⌊y⌋₊.primesLE) := by
    simp only [M, primorial_eq_prod_primesLE, siftDensity]
  rw [← he]
  exact (div_le_div_of_nonneg_left hc.le hMloglog hle).trans (hφ M (by omega))

-- At x = exp (exp t), the lower and upper sieves have asymptotically equal densities.
private noncomputable def lowerCutoff (t : ℝ) : ℝ := t / Real.log t ^ 2

private noncomputable def upperCutoff (t : ℝ) : ℝ := t * Real.log t ^ 2

private noncomputable def cutoffDensity (t : ℝ) : ℝ := siftDensity ⌊t⌋₊.primesLE

private lemma cutoffDensity_pos (t : ℝ) : 0 < cutoffDensity t :=
  siftDensity_pos fun _ hp => Nat.prime_of_mem_primesLE hp

private lemma cutoffDensity_antitone : Antitone cutoffDensity := fun _ _ h =>
  siftDensity_antitone (Nat.primesLE_mono (Nat.floor_mono h))
    (fun _ hp => Nat.prime_of_mem_primesLE hp)

private lemma tendsto_log_pow_div_atTop (k : ℕ) :
    Tendsto (fun t : ℝ => Real.log t ^ k / t) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero

private lemma tendsto_lowerCutoff : Tendsto lowerCutoff atTop atTop := by
  have hh : Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_log_pow_div_atTop 2)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_pos (pow_pos (Real.log_pos ht) _) (by linarith)
  exact (tendsto_inv_nhdsGT_zero.comp hh).congr' (.of_forall fun t => inv_div _ _)

private lemma half_le_floor {t : ℝ} (ht : 2 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one t
  linarith

private lemma cutoffs_order :
    ∀ᶠ t : ℝ in atTop, lowerCutoff t ≤ t ∧ t ≤ upperCutoff t := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with t ht hl
  have hh : 1 ≤ Real.log t ^ 2 := by nlinarith only [hl, sq_nonneg (Real.log t - 1)]
  exact ⟨div_le_self ht hh, le_mul_of_one_le_right ht hh⟩

private lemma log_cutoffDensity_diff :
    Tendsto (fun t : ℝ => Real.log (cutoffDensity (upperCutoff t)) -
      Real.log (cutoffDensity (lowerCutoff t))) atTop (𝓝 0) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hsmall := (tendsto_log_pow_div_atTop 1).comp hlog
  have hloglog : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hsmall
  have hpow : Tendsto (fun t : ℝ => 64 * (Real.log (Real.log t) / Real.log t) +
      (32 * Real.log 2) * (1 / Real.log t)) atTop (𝓝 0) := by
    convert (hloglog.const_mul 64).add
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog).const_mul (32 * Real.log 2)) using 1
    simp
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hpow
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      hlog.eventually_ge_atTop 1, tendsto_lowerCutoff.eventually_ge_atTop 4, cutoffs_order,
      hloglog.eventually_lt_const (show (0 : ℝ) < 1 / 8 by norm_num),
      hlog.eventually_ge_atTop (4 * Real.log 2)] with t ht hH hy hyz hr hc
  let Y := ⌊lowerCutoff t⌋₊
  let Z := ⌊upperCutoff t⌋₊
  have hyz' : Y ≤ Z := Nat.floor_mono (hyz.1.trans hyz.2)
  have hyR : (1 : ℝ) < (Y : ℝ) := by
    have := half_le_floor (show 2 ≤ lowerCutoff t by linarith)
    change lowerCutoff t / 2 ≤ (Y : ℝ) at this
    linarith
  have hy' : 1 < Y := by exact_mod_cast hyR
  have hzR : (0 : ℝ) < (Z : ℝ) := by
    exact_mod_cast (show 0 < Z by omega)
  have hH₀ : 0 < Real.log t := by linarith
  have hlow : Real.log t - 2 * Real.log (Real.log t) - Real.log 2 ≤ Real.log Y := calc
    _ = Real.log (lowerCutoff t / 2) := by
      rw [lowerCutoff, Real.log_div (by positivity) (by norm_num),
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := Real.log_le_log (by positivity) (half_le_floor (by linarith))
  have hden : Real.log t / 2 ≤ Real.log Y := by
    rw [div_lt_iff₀ hH₀] at hr
    linarith
  have huz : Real.log Z ≤ Real.log t + 2 * Real.log (Real.log t) := calc
    _ ≤ Real.log (upperCutoff t) := Real.log_le_log hzR
      (Nat.floor_le (by dsimp [upperCutoff]; positivity : 0 ≤ upperCutoff t))
    _ = _ := by
      rw [upperCutoff, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
  have hnum : Real.log ((Z : ℝ) / Y) + Real.log 2 ≤
      4 * Real.log (Real.log t) + 2 * Real.log 2 := by
    rw [Real.log_div hzR.ne' (by linarith : (Y : ℝ) ≠ 0)]
    linarith
  have hnum₀ : 0 ≤ 8 * (4 * Real.log (Real.log t) + 2 * Real.log 2) := by
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hH))
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
  calc
    _ ≤ 8 * (Real.log ((Z : ℝ) / Y) + Real.log 2) / Real.log Y :=
      log_siftDensity_primesLE hy' hyz'
    _ ≤ 8 * (4 * Real.log (Real.log t) + 2 * Real.log 2) / Real.log Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num))
        (Real.log_nonneg hyR.le)
    _ ≤ 8 * (4 * Real.log (Real.log t) + 2 * Real.log 2) / (Real.log t / 2) :=
      div_le_div_of_nonneg_left hnum₀ (by positivity) hden
    _ = _ := by ring

private lemma tendsto_cutoffDensity_ratio {u v : ℝ → ℝ}
    (h : ∀ᶠ t : ℝ in atTop,
      lowerCutoff t ≤ u t ∧ u t ≤ upperCutoff t ∧
      lowerCutoff t ≤ v t ∧ v t ≤ upperCutoff t) :
    Tendsto (fun t => cutoffDensity (u t) / cutoffDensity (v t)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun t => Real.log (cutoffDensity (u t)) -
      Real.log (cutoffDensity (v t))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      ((tendsto_zero_iff_abs_tendsto_zero _).mp log_cutoffDensity_diff)
    filter_upwards [h] with t ⟨hu, hu', hv, hv'⟩
    have hle {a b : ℝ} (hab : a ≤ b) :
        Real.log (cutoffDensity b) ≤ Real.log (cutoffDensity a) :=
      Real.log_le_log (cutoffDensity_pos b) (cutoffDensity_antitone hab)
    refine abs_le.mpr ?_
    have hbound : Real.log (cutoffDensity (lowerCutoff t)) -
        Real.log (cutoffDensity (upperCutoff t)) ≤
        |Real.log (cutoffDensity (upperCutoff t)) -
          Real.log (cutoffDensity (lowerCutoff t))| := by
      simpa only [neg_sub] using neg_le_abs (Real.log (cutoffDensity (upperCutoff t)) -
        Real.log (cutoffDensity (lowerCutoff t)))
    dsimp only [Function.comp_apply]
    constructor <;> linarith only [hbound, hle hu, hle hu', hle hv, hle hv']
  have he := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log (cutoffDensity_pos _), Real.exp_log (cutoffDensity_pos _)]

private noncomputable def halfScale (t : ℝ) : ℝ := Real.exp (Real.exp t / 2)

private noncomputable def fullScale (t : ℝ) : ℝ := Real.exp (Real.exp t)

private noncomputable def characterScale (t : ℝ) : ℝ :=
  (16 + 32 * Real.exp (4 * primeSquareSum)) * (1 + t)

private noncomputable def seriesParameter (t : ℝ) : ℝ := 1 + (Real.log (halfScale t))⁻¹

open Classical in
private noncomputable def goodPrimes (t : ℝ) : Finset ℕ :=
  ⌊lowerCutoff t⌋₊.primesLE.filter (largeCharacters (seriesParameter t) (characterScale t))

private lemma goodPrimes_subset (t : ℝ) : goodPrimes t ⊆ ⌊lowerCutoff t⌋₊.primesLE :=
  by classical exact filter_subset _ _

private lemma tendsto_characterScale : Tendsto characterScale atTop atTop := by
  apply Tendsto.const_mul_atTop (by positivity)
  exact tendsto_atTop_add_const_left _ _ tendsto_id

private lemma tendsto_seriesParameter : Tendsto seriesParameter atTop (𝓝[>] 1) := by
  have h : Tendsto (fun t : ℝ => Real.exp t / 2) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have ht := (tendsto_inv_atTop_zero.comp h).const_add 1
    change Tendsto (fun t => 1 + (Real.log (halfScale t))⁻¹) atTop (𝓝 1)
    simpa [halfScale, Function.comp_def] using ht
  · exact Eventually.of_forall fun t => lt_add_of_pos_right _
      (by simp only [halfScale, Real.log_exp]; positivity)

private lemma zeta_characterScale :
    ∀ᶠ t : ℝ in atTop, ‖riemannZeta
      ((seriesParameter t + (characterScale t)⁻¹ ^ 8 : ℝ) : ℂ)‖ ≤ 2 * (characterScale t) ^ 8 := by
  have hδ : Tendsto (fun t : ℝ => (characterScale t)⁻¹ ^ 8) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_characterScale).pow 8
  have hs := tendsto_seriesParameter
  have hu : Tendsto (fun t => seriesParameter t + (characterScale t)⁻¹ ^ 8) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [add_zero] using (hs.mono_right nhdsWithin_le_nhds).add hδ
    · filter_upwards [hs.eventually self_mem_nhdsWithin] with t (ht : 1 < seriesParameter t)
      exact ht.trans_le (le_add_of_nonneg_right (by positivity))
  filter_upwards [hu.eventually zeta_norm_near_one, hs.eventually self_mem_nhdsWithin,
    tendsto_characterScale.eventually_ge_atTop 16] with t hu (hs : 1 < seriesParameter t) hB
  have hB₀ : 0 < characterScale t := by linarith
  have hle : (characterScale t)⁻¹ ^ 8 ≤
      seriesParameter t + (characterScale t)⁻¹ ^ 8 - 1 := by linarith
  have hle' := (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hu.2.le
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hle'
  simpa only [inv_pow, mul_comm (2 : ℝ)] using hle'

private lemma characterScale_bounds :
    ∀ᶠ t : ℝ in atTop, 16 ≤ characterScale t ∧
      32 * Real.exp (4 * primeSquareSum) ≤ characterScale t ∧
      ∀ p ∈ ⌊lowerCutoff t⌋₊.primesLE, 1 + 2 * (p : ℝ) ≤ characterScale t := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), cutoffs_order] with t ht hy
  have hE := Real.exp_pos (4 * primeSquareSum)
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · unfold characterScale
    nlinarith only [ht, hE, mul_nonneg (sub_nonneg.mpr ht) hE.le]
  · unfold characterScale
    nlinarith only [ht, hE, mul_nonneg (sub_nonneg.mpr ht) hE.le]
  · have hp' : (p : ℝ) ≤ lowerCutoff t := (Nat.le_floor_iff (by dsimp [lowerCutoff]; positivity)).mp
      (Nat.le_of_mem_primesLE hp)
    unfold characterScale
    nlinarith only [ht, hE, mul_nonneg (sub_nonneg.mpr ht) hE.le, hp', hy.1]

private lemma goodPrimes_card_sdiff :
    ∀ᶠ t : ℝ in atTop, (⌊lowerCutoff t⌋₊.primesLE \ goodPrimes t).card ≤ 1 := by
  classical
  filter_upwards [zeta_characterScale, characterScale_bounds,
    tendsto_seriesParameter.eventually self_mem_nhdsWithin] with t hz ⟨hB, hE, hb⟩ (hs : 1 < _)
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_sdiff.mp hq
  exact exceptional_prime_unique (Nat.prime_of_mem_primesLE hp₁)
    (Nat.prime_of_mem_primesLE hq₁) hs hB hE (hb p hp₁) (hb q hq₁) hz
    (fun h => hp₂ (mem_filter.mpr ⟨hp₁, h⟩)) (fun h => hq₂ (mem_filter.mpr ⟨hq₁, h⟩))

private lemma tendsto_goodPrimes_density_ratio :
    Tendsto (fun t => siftDensity (goodPrimes t) / cutoffDensity (lowerCutoff t)) atTop (𝓝 1) := by
  classical
  have h : Tendsto (fun t => Real.log (siftDensity (goodPrimes t)) -
      Real.log (cutoffDensity (lowerCutoff t))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hM₀ : 0 < (M : ℝ) := (div_pos (by norm_num) hε).trans hM
    have hfixed : ∀ᶠ t : ℝ in atTop, ∀ p ∈ M.primesLE,
        largeCharacters (seriesParameter t) (characterScale t) p :=
      (eventually_all_finset M.primesLE).mpr fun _ hp =>
        eventually_largeCharacters tendsto_seriesParameter tendsto_characterScale
          (Nat.prime_of_mem_primesLE hp)
    filter_upwards [goodPrimes_card_sdiff, hfixed] with t hc hf
    let bad := ⌊lowerCutoff t⌋₊.primesLE \ goodPrimes t
    have hsum : (∑ p ∈ bad, (p : ℝ)⁻¹) ≤ (M : ℝ)⁻¹ := calc
      _ ≤ ∑ _ ∈ bad, (M : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp, hbad⟩ := mem_sdiff.mp hp
        have hpM : M < p := lt_of_not_ge fun hpM =>
          hbad (mem_filter.mpr ⟨hp, hf p (Nat.mem_primesLE.mpr
            ⟨hpM, Nat.prime_of_mem_primesLE hp⟩)⟩)
        exact inv_anti₀ hM₀ (by exact_mod_cast hpM.le)
      _ = (bad.card : ℝ) * (M : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine mul_le_of_le_one_left (by positivity) ?_
        exact_mod_cast hc
    have hb := siftDensity_log_diff (goodPrimes_subset t) fun _ hp =>
      Nat.prime_of_mem_primesLE hp
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    refine hb.trans_lt ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_lt ?_)
    rw [← div_eq_mul_inv, div_lt_iff₀ hM₀]
    exact (div_lt_iff₀ hε).mp hM |>.trans_eq (mul_comm _ _)
  have he := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log (siftDensity_pos fun _ hp =>
    Nat.prime_of_mem_primesLE (goodPrimes_subset t hp)), Real.exp_log (cutoffDensity_pos _)]

private lemma tendsto_sq_div_exp : Tendsto (fun t : ℝ => t ^ 2 / Real.exp t) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (tendsto_log_pow_div_atTop 2).comp Real.tendsto_exp_atTop

-- Except for at most one prime, character orthogonality gives enough excluded primes
-- in each progression to make the contribution of multiples of p negligible.
private lemma goodPrimes_reciprocals :
    ∀ᶠ t : ℝ in atTop, ∀ p ∈ goodPrimes t,
      p.Prime ∧ 1 < fullScale t / p ∧ ⌊halfScale t⌋₊ ≤ ⌊fullScale t / p⌋₊ ∧
      3 * Real.log t ≤ residueReciprocals ⌊halfScale t⌋₊ p := by
  classical
  let K := 16 + 32 * Real.exp (4 * primeSquareSum)
  have hK : 0 < K := by dsimp [K]; positivity
  let L := 8 * Real.log (2 * K) + primeSquareSum + 1
  filter_upwards [eventually_ge_atTop (max 2 (2 * (Real.log 2 + Real.log 4))),
    cutoffs_order, characterScale_bounds,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 24 (|L| + 1)),
    tendsto_seriesParameter.eventually zeta_norm_near_one,
    tendsto_seriesParameter.eventually self_mem_nhdsWithin,
    tendsto_sq_div_exp.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with t ht hy ⟨hB, _, _⟩ hh hz (hs : 1 < seriesParameter t) hexp p hp
  have ht₂ : 2 ≤ t := (le_max_left _ _).trans ht
  have hH : 24 ≤ Real.log t := (le_max_left _ _).trans hh
  have hL : |L| + 1 ≤ Real.log t := (le_max_right _ _).trans hh
  have hnum : t / 2 ≤ t - Real.log 2 - Real.log 4 := by
    linarith only [(le_max_right _ _).trans ht]
  obtain ⟨hp, hg⟩ := mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primesLE hp
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hpP.pos
  have hp_le : (p : ℝ) ≤ lowerCutoff t := (Nat.le_floor_iff (by dsimp [lowerCutoff]; positivity)).mp
    (Nat.le_of_mem_primesLE hp)
  have hp_t := hp_le.trans hy.1
  have hTlog : Real.log (halfScale t) = Real.exp t / 2 := Real.log_exp _
  have hT : Real.exp 1 ≤ halfScale t := by
    rw [halfScale]
    apply Real.exp_le_exp.mpr
    rw [div_lt_iff₀ (Real.exp_pos _)] at hexp
    nlinarith only [hexp, ht₂, sq_nonneg (t - 2)]
  have htT : t ≤ halfScale t := by
    have hh' := (div_lt_iff₀ (Real.exp_pos _)).mp hexp
    have he := Real.add_one_le_exp (Real.exp t / 2)
    change _ ≤ halfScale t at he
    nlinarith only [hh', ht₂, sq_nonneg (t - 2), he]
  have hT1 : 1 < halfScale t := (Real.one_lt_exp_iff.mpr one_pos).trans_le hT
  have hT2 : halfScale t ^ 2 = fullScale t := by
    rw [halfScale, fullScale, pow_two, ← Real.exp_add]
    ring_nf
  have hTx : halfScale t ≤ fullScale t / p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [← hT2, pow_two]
    exact mul_le_mul_of_nonneg_left (hp_t.trans htT) (Real.exp_pos _).le
  refine ⟨hpP, hT1.trans_le hTx, Nat.floor_mono hTx, ?_⟩
  have hlower := residueSeries_lower hpP (by linarith : 1 ≤ characterScale t) hs hz.1.le hg
  have hupper := residueSeries_le_reciprocals hT p
  change _ ≤ _ at hupper
  have hr := hlower.trans hupper
  have he : -Real.log (seriesParameter t - 1) - Real.log 4 = t - Real.log 2 - Real.log 4 := by
    simp only [seriesParameter, add_sub_cancel_left, hTlog, Real.log_inv,
      Real.log_div (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp, neg_neg]
  rw [he] at hr
  have hφ : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hpP.pos
  have hφp : (p.totient : ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
  have hnum' : Real.log t ^ 2 / 2 ≤ (t - Real.log 2 - Real.log 4) / p.totient := calc
    _ ≤ (t / 2) / (p : ℝ) := by
      apply (le_div_iff₀ hp₀).mpr
      rw [lowerCutoff, le_div_iff₀ (by positivity : 0 < Real.log t ^ 2)] at hp_le
      nlinarith only [hp_le]
    _ ≤ (t - Real.log 2 - Real.log 4) / (p : ℝ) := div_le_div_of_nonneg_right hnum hp₀.le
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hφ hφp
  have hlog : Real.log (characterScale t) ≤ Real.log t + Real.log (2 * K) := calc
    _ ≤ Real.log (t * (2 * K)) := by
      apply Real.log_le_log (by dsimp [characterScale]; positivity)
      change K * (1 + t) ≤ t * (2 * K)
      nlinarith only [mul_nonneg hK.le (show 0 ≤ t - 1 by linarith)]
    _ = _ := Real.log_mul (by positivity) (by positivity)
  have hpoly : 3 * Real.log t + (8 * Real.log (characterScale t) + primeSquareSum + 1) ≤
      Real.log t ^ 2 / 2 := by
    have hL' : L ≤ Real.log t := (le_abs_self L).trans (by linarith)
    have hh' := mul_nonneg (show 0 ≤ Real.log t - 24 by linarith) (show 0 ≤ Real.log t by linarith)
    dsimp [L] at hL'
    nlinarith only [hL', hh', hlog]
  linarith only [hpoly, hnum', hr]

private lemma scale_normalize {a X D e c H : ℝ} (hX : 0 < X) (hD : 0 < D) (hc : 0 < c)
    (hH : 0 < H) (hD' : c / H ≤ D) (he : 0 ≤ e) (ha : a ≤ X * e) :
    a / (X * D) ≤ e * H / c := by
  calc
    _ ≤ X * e / (X * D) := div_le_div_of_nonneg_right ha (by positivity)
    _ = e / D := by field_simp
    _ ≤ e / (c / H) := div_le_div_of_nonneg_left he (div_pos hc hH) hD'
    _ = _ := by field_simp

private lemma tendsto_log_add_div_sq :
    Tendsto (fun t : ℝ => (Real.log t + 2) / t ^ 2) atTop (𝓝 0) := by
  have h := ((tendsto_log_pow_div_atTop 1).add (tendsto_id.const_div_atTop (2 : ℝ))).mul
    (tendsto_id.const_div_atTop (1 : ℝ))
  refine (by simpa using h : Tendsto (fun t : ℝ =>
    (Real.log t / t + 2 / t) * (1 / t)) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp

private lemma tendsto_log_add_div_log_sq :
    Tendsto (fun t : ℝ => (Real.log t + 2) / Real.log t ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun h : ℝ => (h + 2) / h ^ 2) atTop (𝓝 0) := by
    have h₁ := tendsto_id.const_div_atTop (1 : ℝ)
    have h₂ := tendsto_id.const_div_atTop (2 : ℝ)
    have ht := h₁.add (h₂.mul h₁)
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [id]
    field_simp
  exact h.comp Real.tendsto_log_atTop

private lemma sifted_normalized {s : ℝ → Finset ℕ}
    (hs : ∀ᶠ t in atTop, s t ⊆ ⌊upperCutoff t⌋₊.primesLE)
    (hd : Tendsto (fun t => siftDensity (s t) / cutoffDensity t) atTop (𝓝 1)) :
    Tendsto (fun t => ((siftedNaturals ⌊fullScale t⌋₊ (s t)).card : ℝ) /
      (fullScale t * cutoffDensity t)) atTop (𝓝 1) := by
  obtain ⟨c, hc, hdensity⟩ := siftDensity_primesLE_lower
  have hsmall := tendsto_log_add_div_sq.const_mul (2 / c)
  rw [mul_zero] at hsmall
  have herr : Tendsto (fun t => ((siftedNaturals ⌊fullScale t⌋₊ (s t)).card : ℝ) /
        (fullScale t * cutoffDensity t) - siftDensity (s t) / cutoffDensity t)
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hsmall
    filter_upwards [hs, eventually_ge_atTop (3 : ℝ),
      (tendsto_log_pow_div_atTop 2).eventually_lt_const zero_lt_one,
      tendsto_sq_div_exp.eventually_lt_const (show (0 : ℝ) < 1 / (2 * Real.log 4) by
        exact div_pos one_pos (mul_pos two_pos (Real.log_pos (by norm_num)))),
      tendsto_sq_div_exp.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
      with t hsub ht hlog hcut hexp
    have ht₀ : 0 < t := by linarith
    have hH : 0 < Real.log t + 2 := by
      have := Real.log_nonneg (show 1 ≤ t by linarith)
      linarith
    have hX : 0 < fullScale t := Real.exp_pos _
    have hD := cutoffDensity_pos t
    have hs' : ∀ p ∈ s t, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hsub hp)
    have hA := sifted_card_estimate hs' hX.le
    have hB := moduli_le_exp (show 0 ≤ upperCutoff t by dsimp [upperCutoff]; positivity) hsub
    have hB' : Real.exp (Real.log 4 * upperCutoff t) ≤ halfScale t := by
      apply Real.exp_le_exp.mpr
      have hl : Real.log t ^ 2 ≤ t := by
        simpa using ((div_lt_iff₀ ht₀).mp hlog).le
      have hm : Real.log 4 * upperCutoff t ≤ Real.log 4 * t ^ 2 := by
        unfold upperCutoff
        simpa only [pow_two] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl ht₀.le) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
      have hlt := (div_lt_iff₀ (Real.exp_pos _)).mp hcut
      have h₄ := Real.log_pos (by norm_num : (1 : ℝ) < 4)
      rw [one_div_mul_eq_div] at hlt
      have hlt' := (lt_div_iff₀ (mul_pos two_pos h₄)).mp hlt
      linarith only [hm, hlt']
    have hT : t ^ 2 ≤ halfScale t := by
      have hb := (div_lt_iff₀ (Real.exp_pos _)).mp hexp
      dsimp [halfScale]
      linarith only [hb, Real.add_one_le_exp (Real.exp t / 2)]
    have hT2 : halfScale t ^ 2 = fullScale t := by
      rw [halfScale, fullScale, pow_two, ← Real.exp_add]
      ring_nf
    have hle : |((siftedNaturals ⌊fullScale t⌋₊ (s t)).card : ℝ) -
          fullScale t * siftDensity (s t)| ≤ fullScale t * (2 / t ^ 2) := calc
      _ ≤ _ := hA
      _ ≤ halfScale t + 1 := add_le_add (hB.trans hB') (le_refl _)
      _ ≤ 2 * halfScale t := by nlinarith only [hT, ht, sq_nonneg (t - 3)]
      _ ≤ _ := by
        rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ht₀), ← hT2]
        nlinarith only [mul_le_mul_of_nonneg_left hT (show 0 ≤ halfScale t from
          (Real.exp_pos _).le)]
    have he :
        ((siftedNaturals ⌊fullScale t⌋₊ (s t)).card : ℝ) / (fullScale t * cutoffDensity t) -
          siftDensity (s t) / cutoffDensity t =
        (((siftedNaturals ⌊fullScale t⌋₊ (s t)).card : ℝ) -
          fullScale t * siftDensity (s t)) / (fullScale t * cutoffDensity t) := by
      field_simp
    dsimp only [Function.comp_apply]
    rw [he, abs_div, abs_of_pos (mul_pos hX hD)]
    refine (scale_normalize hX hD hc hH (hdensity t ht) (by positivity) hle).trans_eq ?_
    ring
  have ht := herr.add hd
  simp only [zero_add] at ht
  simpa only [sub_add_cancel] using ht

private lemma log_natLog_fullScale :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop,
      Real.log (Nat.log 2 ⌊fullScale t⌋₊ + 1 : ℕ) ≤ t + K := by
  let K := Real.log (1 / Real.log 2 + 1)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, Real.log_nonneg (by linarith only [div_nonneg zero_le_one h₂.le]), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let N := ⌊fullScale t⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by
    simpa [fullScale] using (Real.exp_nonneg t))
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hp : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hNX : Real.log (N : ℝ) ≤ Real.exp t := by
    rw [← Real.log_exp (Real.exp t)]
    exact Real.log_le_log hN₀ (Nat.floor_le (Real.exp_nonneg _))
  have hb := (le_div_iff₀ h₂).mpr (hl.trans hNX)
  have he : 1 ≤ Real.exp t := by simpa using ht
  change Real.log (Nat.log 2 N + 1 : ℕ) ≤ _
  push_cast
  calc
    _ ≤ Real.log (Real.exp t * (1 / Real.log 2 + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add hb he
    _ = _ := by rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]

private lemma cyclic_normalized_lower :
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧ ∀ᶠ t : ℝ in atTop,
      ((siftedNaturals ⌊fullScale t⌋₊ ⌊upperCutoff t⌋₊.primesLE).card : ℝ) /
          (fullScale t * cutoffDensity t) - error t
        ≤ cyclicCount (fullScale t) / (fullScale t * cutoffDensity t) := by
  obtain ⟨c, hc, hD⟩ := siftDensity_primesLE_lower
  obtain ⟨K, hK, hlog⟩ := log_natLog_fullScale
  let L := 1 + 8 / Real.log 2 * (2 + K)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨fun t => (2 * L / c) * ((Real.log t + 2) / Real.log t ^ 2), ?_, ?_⟩
  · simpa using tendsto_log_add_div_log_sq.const_mul (2 * L / c)
  filter_upwards [hlog, cutoffs_order, eventually_ge_atTop (3 : ℝ)] with t hlog hz ht
  let Z := ⌊upperCutoff t⌋₊
  let N := ⌊fullScale t⌋₊
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hZ : upperCutoff t / 2 ≤ (Z : ℝ) :=
    half_le_floor (by linarith only [hz.2, ht])
  have hZ₀ : 0 < (Z : ℝ) := by
    have := hz.2
    linarith
  have hZn : 0 < Z := by exact_mod_cast hZ₀
  have hB : 0 ≤ 1 + 8 / Real.log 2 * (1 + Real.log (Nat.log 2 N + 1 : ℕ)) := by
    have hn : (1 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 N + 1)
    have hl := Real.log_nonneg hn
    positivity
  have hU : 1 + 8 / Real.log 2 * (1 + Real.log (Nat.log 2 N + 1 : ℕ)) ≤ t * L := by
    have h₁ : 1 + Real.log (Nat.log 2 N + 1 : ℕ) ≤ t * (2 + K) := by
      nlinarith only [hlog, ht, mul_nonneg hK (by linarith : 0 ≤ t - 1)]
    unfold L
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8 / Real.log 2), ht]
  have hX : 0 < fullScale t := Real.exp_pos _
  have hN : (N : ℝ) ≤ fullScale t := Nat.floor_le hX.le
  have herr : (N : ℝ) * (1 + 8 / Real.log 2 * (1 + Real.log (Nat.log 2 N + 1 : ℕ))) / Z ≤
      fullScale t * (2 * L / Real.log t ^ 2) := calc
    _ ≤ fullScale t * (t * L) / (Z : ℝ) := by gcongr
    _ ≤ fullScale t * (t * L) / (upperCutoff t / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by dsimp [upperCutoff]; positivity) hZ
    _ = _ := by rw [upperCutoff]; field_simp
  have hpos := cutoffDensity_pos t
  have hn := sifted_le_cyclic_add_error N Z hZn
  have he : cyclicCount (N : ℝ) = cyclicCount (fullScale t) := by
    simp [cyclicCount, N]
  rw [he] at hn
  have hbound := scale_normalize hX hpos hc (by positivity : 0 < Real.log t + 2)
    (hD t ht) (by positivity) herr
  rw [sub_le_iff_le_add]
  refine (div_le_div_of_nonneg_right hn (mul_pos hX hpos).le).trans ?_
  rw [add_div]
  refine add_le_add (le_refl _) (hbound.trans_eq ?_)
  ring

private lemma cyclic_normalized_upper :
    ∃ error : ℝ → ℝ, Tendsto error atTop (𝓝 0) ∧ ∀ᶠ t : ℝ in atTop,
      cyclicCount (fullScale t) / (fullScale t * cutoffDensity t) ≤
        ((siftedNaturals ⌊fullScale t⌋₊ (goodPrimes t)).card : ℝ) /
          (fullScale t * cutoffDensity t) + error t := by
  obtain ⟨c, hc, hD⟩ := siftDensity_primesLE_lower
  obtain ⟨C, hC, hS⟩ := cyclic_le_sifted_add_error
  refine ⟨fun t => (C / c) * ((Real.log t + 2) / t ^ 2),
    by simpa using tendsto_log_add_div_sq.const_mul (C / c), ?_⟩
  filter_upwards [goodPrimes_reciprocals, cutoffs_order,
    eventually_ge_atTop (3 : ℝ)] with t hg hy ht
  have ht₀ : 0 < t := by linarith
  have hH := Real.log_pos (show 1 < t by linarith)
  have hX : 0 < fullScale t := Real.exp_pos _
  have hpos := cutoffDensity_pos t
  have hcard : ((goodPrimes t).card : ℝ) ≤ t := calc
    _ ≤ (⌊lowerCutoff t⌋₊ : ℝ) := by
      let N := ⌊lowerCutoff t⌋₊
      have hsub : goodPrimes t ⊆ Icc 1 N := fun p hp => by
        have hmem := goodPrimes_subset t hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hmem).one_le, Nat.le_of_mem_primesLE hmem⟩
      simpa only [Nat.card_Icc, Nat.add_sub_cancel, N] using
        (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
    _ ≤ _ := (Nat.floor_le (by dsimp [lowerCutoff]; positivity)).trans hy.1
  have he : Real.exp (-(3 * Real.log t)) = (t ^ 3)⁻¹ := by
    rw [Real.exp_neg, show 3 * Real.log t = (3 : ℕ) * Real.log t by norm_num,
      Real.exp_nat_mul, Real.exp_log ht₀]
  have herr : ((goodPrimes t).card : ℝ) * (C * fullScale t * Real.exp (-(3 * Real.log t))) ≤
      fullScale t * (C / t ^ 2) := calc
    _ ≤ t * (C * fullScale t * Real.exp (-(3 * Real.log t))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [he]; field_simp
  have hbound := scale_normalize hX hpos hc (by positivity : 0 < Real.log t + 2)
    (hD t ht) (by positivity) herr
  refine (div_le_div_of_nonneg_right (hS hg) (mul_pos hX hpos).le).trans ?_
  rw [add_div]
  refine add_le_add (le_refl _) (hbound.trans_eq ?_)
  ring

private lemma tendsto_cyclic_normalized :
    Tendsto (fun t => cyclicCount (fullScale t) / (fullScale t * cutoffDensity t))
      atTop (𝓝 1) := by
  have hupper : Tendsto (fun t => cutoffDensity (upperCutoff t) / cutoffDensity t) atTop (𝓝 1) := by
    apply tendsto_cutoffDensity_ratio (u := upperCutoff) (v := id)
    filter_upwards [cutoffs_order] with t h
    exact ⟨h.1.trans h.2, le_rfl, h.1, h.2⟩
  have hlower : Tendsto (fun t => cutoffDensity (lowerCutoff t) / cutoffDensity t) atTop (𝓝 1) := by
    apply tendsto_cutoffDensity_ratio (u := lowerCutoff) (v := id)
    filter_upwards [cutoffs_order] with t h
    exact ⟨le_rfl, h.1.trans h.2, h.1, h.2⟩
  have hgood : Tendsto (fun t => siftDensity (goodPrimes t) / cutoffDensity t) atTop (𝓝 1) := by
    have h := tendsto_goodPrimes_density_ratio.mul hlower
    rw [one_mul] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    field_simp [(cutoffDensity_pos (lowerCutoff t)).ne', (cutoffDensity_pos t).ne']
  have h₁ := sifted_normalized
    (s := fun t => ⌊upperCutoff t⌋₊.primesLE) (.of_forall fun _ => subset_rfl) hupper
  have h₂ := sifted_normalized (s := goodPrimes) (cutoffs_order.mono fun t h =>
    (goodPrimes_subset t).trans (Nat.primesLE_mono (Nat.floor_mono (h.1.trans h.2)))) hgood
  obtain ⟨error₁, herr₁, hle₁⟩ := cyclic_normalized_lower
  obtain ⟨error₂, herr₂, hle₂⟩ := cyclic_normalized_upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h₁.sub herr₁) (by simpa using h₂.add herr₂) hle₁ hle₂

private lemma logLog_scale_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop,
      lowerCutoff t ≤ Real.log (Real.log (a * fullScale t)) ∧
      Real.log (Real.log (a * fullScale t)) ≤ upperCutoff t := by
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 * |Real.log a|),
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (2 * Real.log 2),
    eventually_ge_atTop (0 : ℝ)] with t he hl ht ht₀
  rw [fullScale, Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hhalf : Real.exp t / 2 ≤ Real.log a + Real.exp t := by
    linarith only [he, neg_abs_le (Real.log a)]
  have hdouble : Real.log a + Real.exp t ≤ Real.exp t * 2 := by
    linarith only [he, le_abs_self (Real.log a), abs_nonneg (Real.log a)]
  have h₁ := Real.log_le_log (by positivity) hhalf
  have h₂ := Real.log_le_log ((by positivity : 0 < Real.exp t / 2).trans_le hhalf) hdouble
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h₂
  have hsq : 2 ≤ Real.log t ^ 2 := by nlinarith only [hl, sq_nonneg (Real.log t - 2)]
  constructor
  · calc
      lowerCutoff t ≤ t / 2 := div_le_div_of_nonneg_left ht₀ (by norm_num) hsq
      _ ≤ _ := by linarith
  · calc
      _ ≤ t * 2 := by linarith
      _ ≤ upperCutoff t := mul_le_mul_of_nonneg_left hsq ht₀

private lemma fullScale_logLog : ∀ᶠ x : ℝ in atTop, fullScale (Real.log (Real.log x)) = x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [fullScale, Real.exp_log (Real.log_pos hx), Real.exp_log (zero_lt_one.trans hx)]

private noncomputable def mainTerm (x : ℝ) := x * cutoffDensity (Real.log (Real.log x))

private lemma cyclicCount_equiv : cyclicCount ~[atTop] mainTerm := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    refine (tendsto_cyclic_normalized.comp hlog).congr' ?_
    filter_upwards [fullScale_logLog] with x hx
    simp only [Function.comp_apply, hx, Pi.div_apply, mainTerm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (mul_pos hx (cutoffDensity_pos _)).ne'

private lemma compositeCount_equiv : compositeCount ~[atTop] cyclicCount := by
  obtain ⟨c, hc, hD⟩ := siftDensity_primesLE_lower
  have hsmall : Tendsto (fun t => (Real.exp t)⁻¹ / cutoffDensity t) atTop (𝓝 0) := by
    have hu := (tendsto_log_add_div_sq.mul tendsto_sq_div_exp).div_const c
    simp only [mul_zero, zero_div] at hu
    refine squeeze_zero' (.of_forall fun t => div_nonneg (by positivity) (cutoffDensity_pos t).le)
      ?_ hu
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have ht₀ : 0 < t := by linarith
    have hH : 0 < Real.log t + 2 := by have := Real.log_pos (show 1 < t by linarith); linarith
    refine (div_le_div_of_nonneg_left (by positivity) (div_pos hc hH) (hD t ht)).trans_eq ?_
    change (Real.exp t)⁻¹ / (c / (Real.log t + 2)) =
      (Real.log t + 2) / t ^ 2 * (t ^ 2 / Real.exp t) / c
    field_simp
  have hlim : Tendsto (fun x => (x / Real.log x) / mainTerm x) atTop (𝓝 0) := by
    apply (hsmall.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply, Real.exp_log (Real.log_pos hx), mainTerm]
    field_simp [(zero_lt_one.trans hx).ne']
  have hp := (Nat.isEquivalent_primeCounting.div cyclicCount_equiv).symm.tendsto_nhds hlim
  have hpos : ∀ᶠ x : ℝ in atTop, cyclicCount x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [cyclicCount_eq x hx]
    have : 0 ≤ compositeCount x := Nat.cast_nonneg _
    positivity
  have hi := tendsto_inv_atTop_zero.comp primeCount_tendsto_atTop
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).sub (hi.mul hp)
  simp only [zero_mul, sub_zero] at h
  apply (isEquivalent_iff_tendsto_one hpos).mpr
  refine h.congr' ?_
  filter_upwards [hpos, eventually_ge_atTop (1 : ℝ),
    primeCount_tendsto_atTop.eventually_ne_atTop 0] with x hx hx' hp'
  change 1 - (Nat.primeCounting ⌊x⌋₊ : ℝ) / cyclicCount x -
    (Nat.primeCounting ⌊x⌋₊ : ℝ)⁻¹ * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / cyclicCount x) =
    compositeCount x / cyclicCount x
  field_simp [hx, hp']
  linarith only [cyclicCount_eq x hx']

private lemma cyclic_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => cyclicCount (a * x) / cyclicCount x) atTop (𝓝 a) := by
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  apply scaling_of_equivalent cyclicCount_equiv ha
  have hD := tendsto_cutoffDensity_ratio (u := fun t => Real.log (Real.log (a * fullScale t)))
    (v := id) (by
      filter_upwards [logLog_scale_bounds ha, cutoffs_order] with t h h'
      exact ⟨h.1, h.2, h'.1, h'.2⟩)
  have h := (hD.comp hlog).const_mul a
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [fullScale_logLog, eventually_gt_atTop (0 : ℝ)] with x hx hx₀
  change a * (cutoffDensity (Real.log (Real.log (a * fullScale _))) /
    cutoffDensity (Real.log (Real.log x))) = mainTerm (a * x) / mainTerm x
  simp only [Function.comp_apply, hx, mainTerm]
  field_simp [hx₀.ne', (cutoffDensity_pos _).ne']

end ArithmeticEstimates

@[expose] public section

open Classical in
/-- **The cyclic counting functions vary regularly with index one.** For real $x$, let $A(x)$ be
the number of cyclic numbers $m$ with $1 \le m \le x$, let $\pi(x)$ be the number of primes
$p \le x$, and let $cc(x)$ be the number of composite cyclic numbers $m \le x$, that is, cyclic
numbers $m > 1$ that are not prime. Then for every real $\lambda > 0$, each of
$A(\lambda x) / A(x)$, $\pi(\lambda x) / \pi(x)$ and $cc(\lambda x) / cc(x)$ tends to $\lambda$
as $x \to \infty$.

Every prime is cyclic, so $\pi(x)$ is also the number of prime cyclic numbers $\le x$.

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1 (`integers-2025-A23-thm-1`). -/
public theorem cyclicCountingFunctions_regularlyVarying_index_one :
    let A : ℝ → ℝ := fun x => (((Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card : ℝ)
    let piFun : ℝ → ℝ := fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ)
    let cc : ℝ → ℝ := fun x =>
      (((Finset.Icc 1 ⌊x⌋₊).filter fun m => IsCyclicNumber m ∧ 1 < m ∧ ¬m.Prime).card : ℝ)
    ∀ lam : ℝ, 0 < lam →
      Tendsto (fun x => A (lam * x) / A x) atTop (𝓝 lam) ∧
      Tendsto (fun x => piFun (lam * x) / piFun x) atTop (𝓝 lam) ∧
      Tendsto (fun x => cc (lam * x) / cc x) atTop (𝓝 lam)
    := by
  intro A piFun cc lam hlam
  have hA := cyclic_ratio hlam
  exact ⟨hA, prime_ratio hlam, scaling_of_equivalent compositeCount_equiv hlam hA⟩

end

end MetaMathlibExt
