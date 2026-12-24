/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Nonincreasing runs of Euler's totient function

This module proves `MetaMathlibExt.totient_nonincreasing_run_length_isEquivalent`, the
Pollack–Pomerance–Treviño asymptotic for the longest run `φ(n + 1) ≥ ⋯ ≥ φ(n + k)` with
`n + k ≤ x`. Both sides compare `log (n / φ(n)) = ∑_{p ∣ n} -log (1 - 1/p)` along the run.

* Upper bound: a run of length `k` contains a multiple of a primorial `P(z)`. Every later term
  must then lose at least as much as that multiple does, and by Mertens' theorem the total loss
  over the run is at most about `log₃ x`.
* Lower bound: the Chinese remainder theorem assigns disjoint blocks of primes to the positions
  of the run, so that `log (m / φ(m))` increases by a fixed margin from one position to the next.
-/

open Filter

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset

private noncomputable def weight (p : ℕ) : ℝ := -Real.log (1 - (p : ℝ)⁻¹)

private lemma factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private lemma weight_lower {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ) ≤ weight p := by
  unfold weight
  rw [one_div]
  linarith [Real.log_le_sub_one_of_pos (factor_pos hp)]

private lemma weight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ weight p :=
  le_trans (by positivity) (weight_lower hp)

private lemma weight_upper {p y : ℕ} (hp : p.Prime) (hy : 0 < y) (h : y < p) :
    weight p ≤ 1 / (y : ℝ) := by
  have h₁ : (y : ℝ) ≤ p - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  have h₂ : 0 < (p : ℝ) - 1 := by exact sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have h₃ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have he : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + 1 / (p - 1 : ℝ) := by
    have heq : 1 - (p : ℝ)⁻¹ = (p - 1 : ℝ) / p := by field_simp
    rw [heq, inv_div]
    field_simp
    ring
  have hl := Real.one_sub_inv_le_log_of_pos (factor_pos hp)
  rw [he] at hl
  unfold weight
  linarith [one_div_le_one_div_of_le (show 0 < (y : ℝ) by positivity) h₁]

private noncomputable def score (y : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ p ∈ y.primesLE with p ∣ a p + i, weight p

private lemma log_totient (m : ℕ) (hm : 0 < m) :
    Real.log m.totient = Real.log m - ∑ p ∈ m.primeFactors, weight p := by
  have he : (m.totient : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at h
    exact h
  have hpos : ∀ p ∈ m.primeFactors, 0 < 1 - (p : ℝ)⁻¹ :=
    fun _ hp => factor_pos (Nat.prime_of_mem_primeFactors hp)
  rw [he, Real.log_mul (by positivity) (prod_pos hpos).ne',
    Real.log_prod (fun p hp => (hpos p hp).ne')]
  simp [weight, sum_neg_distrib]

private lemma card_bound {m y : ℕ} (hm : 0 < m) (h : m ≤ 2 ^ (4 * y)) :
    m.primeFactors.card ≤ 4 * y := by
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hpow.trans h)

private lemma score_bounds {y n i : ℕ} {a : ℕ → ℕ} (hy : 0 < y)
    (hc : ∀ p ∈ y.primesLE, n ≡ a p [MOD p])
    (hi : 0 < n + i) (hs : n + i ≤ 2 ^ (4 * y)) :
    score y a i ≤ ∑ p ∈ (n + i).primeFactors, weight p ∧
    ∑ p ∈ (n + i).primeFactors, weight p ≤ score y a i + 4 := by
  let s := y.primesLE.filter fun p => p ∣ a p + i
  have sub : s ⊆ (n + i).primeFactors := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE h,
      ((hc p h |>.add_right i).dvd_iff dvd_rfl).mpr hd, hi.ne'⟩
  have tail : ∑ p ∈ (n + i).primeFactors \ s, weight p ≤ 4 := by
    calc
      _ ≤ ∑ _p ∈ (n + i).primeFactors \ s, 1 / (y : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h, hn⟩ := mem_sdiff.mp hp
        obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
        apply weight_upper hpr hy
        by_contra! hle
        have hpy := Nat.mem_primesLE.mpr ⟨hle, hpr⟩
        exact hn (mem_filter.mpr ⟨hpy, ((hc p hpy |>.add_right i).dvd_iff dvd_rfl).mp hd⟩)
      _ ≤ 4 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        exact_mod_cast (card_le_card sdiff_subset).trans (card_bound hi hs)
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (fun _ hp _ =>
    weight_nonneg (Nat.prime_of_mem_primeFactors hp)), ?_⟩
  rw [← sum_sdiff sub, add_comm]
  exact add_le_add_right tail _

private lemma multiples_bound (n k p : ℕ) (hp : 0 < p) :
    (((Ioc 0 k).filter fun i => p ∣ n + i).card : ℝ) ≤ k / (p : ℝ) + 1 := by
  have hcard : ((Ioc 0 k).filter fun i => p ∣ n + i).card ≤
      (Ioc (n / p) ((n + k) / p)).card := by
    apply card_le_card_of_injOn (fun i => (n + i) / p)
    · intro i hi
      obtain ⟨h, hd⟩ := mem_filter.mp hi
      obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp h
      refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,
        Nat.div_le_div_right (by omega)⟩
      rw [Nat.div_mul_cancel hd]
      omega
    · intro i hi j hj h
      have he := congrArg (fun q => q * p) h
      dsimp at he
      rw [Nat.div_mul_cancel (mem_filter.mp hi).2, Nat.div_mul_cancel (mem_filter.mp hj).2] at he
      omega
  rw [Nat.card_Ioc] at hcard
  have hu : ((n + k) / p - n / p) * p ≤ k + p := by
    rw [Nat.sub_mul]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    have := Nat.div_mul_le_self (n + k) p
    rw [Nat.mul_comm p] at *
    omega
  rw [← div_self (show (p : ℝ) ≠ 0 by positivity), ← add_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right p hcard).trans hu

private noncomputable def mass (y : ℕ) : ℝ := ∑ p ∈ y.primesLE, weight p

private noncomputable def repeatCost : ℝ := 2 * ∑' i : ℕ, 1 / (i : ℝ) ^ 2

private lemma repeat_bound (y : ℕ) :
    ∑ p ∈ y.primesLE, weight p / p ≤ repeatCost := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  unfold repeatCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum y.primesLE (fun i _ => by positivity)) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := Nat.prime_of_mem_primesLE hp
  have hw := weight_upper (y := p - 1) h (by have := h.two_le; omega)
    (by have := h.two_le; omega)
  rw [Nat.cast_sub h.one_lt.le, Nat.cast_one] at hw
  have ht : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  refine (div_le_div_of_nonneg_right hw (by positivity)).trans ?_
  field_simp
  linarith

private lemma score_sum_bound (n k y : ℕ) :
    ∑ i ∈ Ioc 0 k, score y (fun _ => n) i ≤ mass y + k * repeatCost := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (repeat_bound y)
    (Nat.cast_nonneg k)) (mass y))
  unfold mass score
  simp only [sum_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := Nat.prime_of_mem_primesLE hp
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (multiples_bound n k p h.pos) (weight_nonneg h)).trans ?_
  exact le_of_eq (by ring)

private lemma mass_lower {z m : ℕ} (hm : 0 < m) (hd : primorial z ∣ m) :
    mass z ≤ ∑ p ∈ m.primeFactors, weight p := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, (hpr.dvd_primorial_iff.mpr hle).trans hd, hm.ne'⟩
  · exact fun _ hp _ => weight_nonneg (Nat.prime_of_mem_primeFactors hp)

private lemma run_mass_lower {n k : ℕ} (z : ℕ)
    (hr : ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)) :
    ((k - primorial z : ℕ) : ℝ) * mass z ≤
      ∑ i ∈ Ioc 0 k, ∑ p ∈ (n + i).primeFactors, weight p := by
  let q := primorial z
  let j := q - n % q
  have hmod := Nat.mod_lt n (primorial_pos z)
  have hj : 0 < j := Nat.sub_pos_of_lt hmod
  have hjq : j ≤ q := Nat.sub_le _ _
  have hd : primorial z ∣ n + j := by
    refine ⟨n / q + 1, ?_⟩
    change n + j = q * _
    rw [Nat.mul_add, Nat.mul_one]
    have he := Nat.div_add_mod n q
    change n % q < q at hmod
    unfold j
    omega
  have mono (i : ℕ) (hji : j ≤ i) (hik : i ≤ k) :
      Nat.totient (n + i) ≤ Nat.totient (n + j) := by
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [← Nat.add_assoc]
      exact (hr i (mem_Ico.mpr ⟨by omega, hik⟩)).trans (ih (by omega))
  have hsub : Ioc q k ⊆ Ioc 0 k := Ioc_subset_Ioc (Nat.zero_le _) le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i =>
    ∑ p ∈ (n + i).primeFactors, weight p) hsub
    (fun _ _ _ => sum_nonneg fun _ hp => weight_nonneg (Nat.prime_of_mem_primeFactors hp)))
  rw [← Nat.card_Ioc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hqi, hik⟩ := mem_Ioc.mp hi
  have hji := hjq.trans hqi.le
  have h₁ : 0 < n + j := by omega
  have h₂ : 0 < n + i := by omega
  have hlog := Real.log_le_log (by exact_mod_cast Nat.totient_pos.mpr h₂ :
    (0 : ℝ) < (Nat.totient (n + i) : ℝ)) (Nat.cast_le.mpr (mono i hji hik))
  rw [log_totient _ h₂, log_totient _ h₁] at hlog
  have hn := Real.log_le_log (by positivity : (0 : ℝ) < ↑(n + j))
    (Nat.cast_le.mpr (Nat.add_le_add_left hji n))
  linarith [mass_lower h₁ hd]

private lemma run_bound {n k y : ℕ} (hy : 0 < y) (hn : n + k ≤ 2 ^ (4 * y))
    (hr : ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)) (z : ℕ) :
    ((k - primorial z : ℕ) : ℝ) * mass z ≤ mass y + k * (repeatCost + 4) := by
  refine (run_mass_lower z hr).trans ?_
  calc
    _ ≤ ∑ i ∈ Ioc 0 k, (score y (fun _ => n) i + 4) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
      exact (score_bounds hy (fun _ _ => Nat.ModEq.refl n)
        (show 0 < n + i by omega) (by omega)).2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      linarith [score_sum_bound n k y]

open ArithmeticFunction
open scoped Topology

private lemma prime_sum_bound (y : ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ p ∈ y.primesLE, 1 / (p : ℝ) ^ s ≤ Real.log (riemannZeta s).re := by
  rw [log_riemannZeta_eq hs]
  have hsum : Summable (fun n : ℕ => Λ n / ((n : ℝ) ^ s * Real.log n)) := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le
      (fun n => div_nonneg vonMangoldt_nonneg
        (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))) ?_
    intro n
    rw [mul_comm, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases (Real.log_natCast_nonneg n).eq_or_lt with h | h
    · simp [← h]
    exact (div_le_one h).mpr vonMangoldt_le_log
  refine le_trans ?_ (hsum.sum_le_tsum y.primesLE fun n _ =>
    div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))
  refine sum_le_sum fun p hp => ?_
  have h := Nat.prime_of_mem_primesLE hp
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast h.one_lt)
  rw [vonMangoldt_apply_prime h, mul_comm, ← div_div, div_self hl.ne']

private lemma log_cutoff {x : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x) :
    x ≤ ((2 ^ (4 * ⌊Real.log x⌋₊) : ℕ) : ℝ) := by
  push_cast
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have ht : 1 ≤ (⌊Real.log x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hl
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlog
  nlinarith [Nat.lt_floor_add_one (Real.log x)]

private lemma log_log_le_mass {t : ℝ} (ht : 1 < t) :
    Real.log (Real.log t) ≤ mass ⌊t⌋₊ := by
  let y := ⌊t⌋₊
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, by simp [mul_comm]⟩
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hf (y + 1)).2
  have hs' := (hasSum_subtype_iff_indicator (f := (f : ℕ → ℝ))
    (s := (y + 1).smoothNumbers)).mp hs
  have h : Real.log t ≤ ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine (log_le_harmonic_floor t (by linarith)).trans ?_
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine le_trans ?_ (sum_le_hasSum (Icc 1 y) ?_ hs')
    · apply sum_le_sum
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
      rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hi₁ (Nat.lt_succ_of_le hi₂))]
      rw [Rat.cast_inv, Rat.cast_natCast]
      exact le_rfl
    · intro i _
      simp only [Set.indicator]
      split
      · exact inv_nonneg.mpr (Nat.cast_nonneg i)
      · exact le_rfl
  have hl := Real.log_le_log (Real.log_pos ht) h
  rw [Real.log_prod (fun p hp => inv_ne_zero
    (factor_pos (Nat.prime_of_mem_primesLE hp)).ne')] at hl
  simpa only [Real.log_inv, mass, weight, y] using hl

private lemma mass_upper_eventually {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, mass ⌊t⌋₊ ≤ (1 + d) * Real.log (Real.log t) := by
  let b := Real.log (1 + d / 2)
  have hb : 0 < b := Real.log_pos (by linarith)
  have hs : Tendsto (fun t => 1 + b / Real.log t) atTop (𝓝[>] (1 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := b)).div_atTop Real.tendsto_log_atTop)
    · filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with t ht
      exact Set.mem_Ioi.mpr (lt_add_of_pos_right _ (by positivity))
  have hbig := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hs.eventually (log_riemannZeta_add_log_sub_isLittleO_ofReal.bound
    (by norm_num : (0 : ℝ) < 1)), eventually_gt_atTop (1 : ℝ),
    hbig.eventually (eventually_ge_atTop
      (((1 + d / 2) * (1 - Real.log b) + repeatCost) / (d / 2)))] with t h ht hc
  have hp := Real.log_pos ht
  simp only [Real.norm_eq_abs, abs_one, mul_one, add_sub_cancel_left] at h
  rw [Real.log_div hb.ne' hp.ne'] at h
  rw [Function.comp_apply, div_le_iff₀ (by positivity)] at hc
  let s := 1 + b / Real.log t
  have hs' : 1 < s := lt_add_of_pos_right _ (by positivity)
  have hsum : mass ⌊t⌋₊ ≤ (1 + d / 2) * Real.log (riemannZeta s).re + repeatCost := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (prime_sum_bound ⌊t⌋₊ hs')
      (by positivity : 0 ≤ 1 + d / 2)) (repeat_bound ⌊t⌋₊))
    unfold mass
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp' => ?_
    have hpr := Nat.prime_of_mem_primesLE hp'
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog := Real.log_le_log hpos
      ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp')).trans (Nat.floor_le (by linarith)))
    have hpow : (p : ℝ) ^ s ≤ p * (1 + d / 2) := by
      rw [show s = 1 + b / Real.log t from rfl, Real.rpow_add hpos, Real.rpow_one,
        Real.rpow_def_of_pos hpos]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      apply le_trans _ (Real.exp_log (show 0 < 1 + d / 2 by positivity)).le
      rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hp]
      exact (mul_le_mul_of_nonneg_right hlog hb.le).trans_eq (mul_comm _ _)
    have hrec : 1 / (p : ℝ) ≤ (1 + d / 2) * (1 / (p : ℝ) ^ s) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hpos (by positivity), one_mul, mul_comm]
      exact hpow
    have hw := weight_upper (y := p - 1) hpr (by have := hpr.two_le; omega)
      (by have := hpr.two_le; omega)
    rw [Nat.cast_sub hpr.one_lt.le, Nat.cast_one, le_div_iff₀
      (sub_pos.mpr (by exact_mod_cast hpr.one_lt))] at hw
    refine le_trans ?_ (add_le_add_left hrec (weight p / p))
    rw [← add_div, le_div_iff₀ hpos]
    linarith
  unfold s at hsum
  linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (by positivity : 0 ≤ 1 + d / 2)]

private noncomputable def depth (t : ℝ) := Real.log (Real.log (Real.log t))

private lemma depth_top : Tendsto depth atTop atTop := Real.tendsto_log_atTop.iterate 3

private lemma depth_small {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, depth t ≤ d * t := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hd,
    eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0),
    (Real.tendsto_log_atTop.iterate 2).eventually (eventually_ge_atTop 0)] with t h ht h₁ h₂
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg ht] at h
  exact (Real.log_le_self h₂).trans ((Real.log_le_self h₁).trans ((le_abs_self _).trans h))

private lemma primorial_cutoff {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, ∃ z : ℕ, (1 - d) * depth t + (repeatCost + 4) ≤ mass z ∧
      (primorial z : ℝ) * depth t ≤ d * t := by
  have hhalf : Tendsto (fun t => Real.log t / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop 8),
    (Real.tendsto_log_atTop.iterate 2).eventually (eventually_ge_atTop (2 * Real.log 8)),
    depth_top.eventually (eventually_ge_atTop ((repeatCost + 4 + Real.log 2) / d)),
    hhalf.eventually ((Real.isLittleO_pow_exp_atTop (n := 1)).bound
      (show 0 < d / 2 by positivity)), eventually_gt_atTop (0 : ℝ)] with t h h₂ hc he ht
  let z := ⌊Real.log t / 8⌋₊
  refine ⟨z, ?_, ?_⟩
  · have hp : 0 < Real.log 8 := Real.log_pos (by norm_num)
    change 2 * Real.log 8 ≤ Real.log (Real.log t) at h₂
    have hl := Real.log_le_log (by linarith : 0 < Real.log (Real.log t) / 2)
      (show Real.log (Real.log t) / 2 ≤ Real.log (Real.log t / 8) by
        rw [Real.log_div (by linarith) (by norm_num)]
        linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hl
    rw [div_le_iff₀ hd] at hc
    apply le_trans _ (log_log_le_mass (show 1 < Real.log t / 8 by linarith))
    unfold depth at *
    linarith
  · have hq : (primorial z : ℝ) ≤ Real.exp (Real.log t / 2) := by
      apply le_trans (Nat.cast_le.mpr (primorial_le_four_pow z))
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
      have hz : (z : ℝ) ≤ Real.log t / 8 := Nat.floor_le (by linarith)
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ)), Nat.cast_nonneg (α := ℝ) z]
    rw [pow_one, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log t / 2),
      Real.norm_of_nonneg (Real.exp_pos _).le] at he
    have ht' : depth t ≤ Real.log t :=
      (Real.log_le_self (Real.log_nonneg (by linarith : 1 ≤ Real.log t))).trans
        (Real.log_le_self (by linarith))
    calc
      _ ≤ Real.exp (Real.log t / 2) * Real.log t :=
        (mul_le_mul_of_nonneg_left ht' (by positivity)).trans
          (mul_le_mul_of_nonneg_right hq (by linarith))
      _ ≤ Real.exp (Real.log t / 2) * (d * Real.exp (Real.log t / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = d * t := by
        rw [mul_left_comm, ← Real.exp_add, add_halves, Real.exp_log ht]

private def lengths (x : ℝ) : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, ((n + k : ℕ) : ℝ) ≤ x ∧
    ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)}

private lemma lengths_bdd (x : ℝ) : BddAbove (lengths x) := by
  refine ⟨⌊x⌋₊, ?_⟩
  rintro k ⟨n, hn, _⟩
  exact (Nat.le_add_left k n).trans (Nat.le_floor hn)

private lemma sharp_upper {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ x : ℝ in atTop, (1 - d) * ((sSup (lengths x) : ℕ) : ℝ) * Real.log^[6] x ≤
      (1 + 3 * d) * Real.log^[3] x := by
  have ht := Real.tendsto_log_atTop.iterate 3
  filter_upwards [Real.tendsto_log_atTop.eventually (mass_upper_eventually hd),
    ht.eventually (primorial_cutoff hd), eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ht.eventually (depth_top.eventually (eventually_ge_atTop (repeatCost + 4))),
    ht.eventually (depth_top.eventually (eventually_ge_atTop 0))] with x hm hz hx hl hc h₀
  let t := Real.log^[3] x
  let k := sSup (lengths x)
  change (1 - d) * (k : ℝ) * depth t ≤ (1 + 3 * d) * t
  change mass ⌊Real.log x⌋₊ ≤ (1 + d) * t at hm
  obtain ⟨z, hz₁, hz₂⟩ := hz
  have hne : (lengths x).Nonempty := ⟨0, 0, by simpa using hx.le, by simp⟩
  obtain ⟨n, hn, hr⟩ := Nat.sSup_mem hne (lengths_bdd x)
  have h := run_bound (Nat.floor_pos.mpr hl) (Nat.cast_le.mp
    (hn.trans (log_cutoff hx hl))) hr z
  let q := primorial z
  let A := (1 - d) * depth t + (repeatCost + 4)
  have hA : 0 ≤ A := by
    have hC : 0 ≤ repeatCost := by unfold repeatCost; positivity
    exact add_nonneg (mul_nonneg (by linarith) h₀) (by linarith)
  have hk : (k : ℝ) ≤ ((k - q : ℕ) : ℝ) + q := by
    exact_mod_cast (show k ≤ k - q + q by omega)
  have hsub := (mul_le_mul_of_nonneg_left hz₁ (Nat.cast_nonneg (k - q))).trans h
  have hq : (q : ℝ) * A ≤ 2 * (d * t) := by
    calc
      _ ≤ q * (2 * depth t) := mul_le_mul_of_nonneg_left
        (by unfold A; nlinarith [mul_nonneg hd.le h₀]) (by positivity)
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hz₂ (by norm_num)
  have hs := mul_le_mul_of_nonneg_right hk hA
  change ((k - q : ℕ) : ℝ) * A ≤ mass ⌊Real.log x⌋₊ + k * (repeatCost + 4) at hsub
  unfold A at *
  linarith

private lemma mass_step {k y : ℕ} (hk : 0 < k) (hy : k ≤ y) :
    mass (y + 1) ≤ mass y + 1 / (k : ℝ) := by
  unfold mass
  rw [Nat.primesLE_succ]
  split
  next h =>
    rw [sum_insert (by simp [Nat.mem_primesLE]), add_comm]
    exact add_le_add_right (weight_upper h hk (by omega)) _
  next => exact le_add_of_nonneg_right (by positivity)

private lemma next_block {k y Y : ℕ} (hk : 0 < k) (hy : k ≤ y) (hyY : y ≤ Y)
    {b : ℝ} (hb : 0 ≤ b) (h : mass y + b ≤ mass Y) :
    ∃ z, y ≤ z ∧ z ≤ Y ∧ mass y + b ≤ mass z ∧ mass z ≤ mass y + b + 1 / k := by
  have H : ∃ z, y ≤ z ∧ mass y + b ≤ mass z := ⟨Y, hyY, h⟩
  let z := Nat.find H
  obtain ⟨hz, hz'⟩ := Nat.find_spec H
  refine ⟨z, hz, Nat.find_min' H ⟨hyY, h⟩, hz', ?_⟩
  by_cases he : y = z
  · rw [← he]
    linarith [show 0 ≤ 1 / (k : ℝ) by positivity]
  have hl : y ≤ z - 1 := by change y ≤ z at hz; omega
  have hu : mass (z - 1) < mass y + b := by
    by_contra! hg
    have hi : z ≤ z - 1 := Nat.find_min' H ⟨hl, hg⟩
    omega
  have hs := mass_step hk (hy.trans hl)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at hs
  linarith

private lemma extend_score {k y z : ℕ} (hy : k ≤ y) (hz : y ≤ z)
    (a : ℕ → ℕ) (j : ℕ) (hj : j ≤ k) (i : ℕ) (hi : i ≤ k) :
    score z (fun p => if p ≤ y then a p else p - j) i =
      score y a i + if i = j then mass z - mass y else 0 := by
  have hs : y.primesLE ⊆ z.primesLE := Nat.primesLE_mono hz
  unfold score mass
  simp only [sum_filter]
  rw [← sum_sdiff hs, add_comm]
  have ho : (∑ p ∈ y.primesLE, if p ∣ (if p ≤ y then a p else p - j) + i
      then weight p else 0) = ∑ p ∈ y.primesLE, if p ∣ a p + i then weight p else 0 := by
    exact sum_congr rfl fun p hp => by simp [Nat.le_of_mem_primesLE hp]
  rw [ho]
  congr 1
  rw [← sum_sdiff hs, add_sub_cancel_right, ite_sum_zero]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
  have hpy : ¬p ≤ y := fun h =>
    h₂ (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE h₁⟩)
  rw [ite_eq_right hpy]
  have he : p ∣ p - j + i ↔ i = j := by
    constructor
    · intro hd
      rcases lt_trichotomy i j with h | h | h
      · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd).elim
      · exact h
      · have hsub := Nat.dvd_sub hd (dvd_refl p)
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub).elim
    · rintro rfl
      rw [Nat.sub_add_cancel (by omega)]
  simp [he]

private lemma allocate {k Y : ℕ} (hk : 0 < k) (hY : k ≤ Y) {B : ℝ} (hB : 0 ≤ B)
    (hbase : ∀ i ∈ Icc 1 k, score k (fun _ => 0) i ≤ B)
    (hbudget : mass k + k * (B + 8) ≤ mass Y) :
    ∃ a : ℕ → ℕ, ∀ i ∈ Ico 1 k, score Y a i + 5 / k ≤ score Y a (i + 1) := by
  let target := fun i : ℕ => B + 6 * i / (k : ℝ)
  have step (j : ℕ) (hj : j ≤ k) :
      ∃ y, k ≤ y ∧ y ≤ Y ∧ mass y ≤ mass k + j * (B + 8) ∧
        ∃ a : ℕ → ℕ, ∀ i ∈ Icc 1 k,
          (i ≤ j → target i ≤ score y a i ∧ score y a i ≤ target i + 1 / k) ∧
          (j < i → score y a i = score k (fun _ => 0) i) := by
    induction j with
    | zero =>
      refine ⟨k, le_rfl, hY, by simp, fun _ => 0, fun i hi => ?_⟩
      have := (mem_Icc.mp hi).1
      exact ⟨by omega, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨y, hy, hyY, hm, a, ha⟩ := ih (by omega)
      have hj' : j + 1 ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, hj⟩
      have he := (ha _ hj').2 (by omega)
      let b := target (j + 1) - score y a (j + 1)
      have hb : 0 ≤ b := sub_nonneg.mpr (he.le.trans
        ((hbase _ hj').trans (le_add_of_nonneg_right (by positivity))))
      have hnn : 0 ≤ score y a (j + 1) := sum_nonneg fun _ hp =>
        weight_nonneg (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      have ht : 6 * ((j + 1 : ℕ) : ℝ) / k ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num)
      have hu : b ≤ B + 6 := by unfold b target; linarith
      have hstep : mass y + b + 1 / k ≤ mass k + ((j + 1 : ℕ) : ℝ) * (B + 8) := by
        have h₁ : 1 / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
        rw [Nat.cast_succ]
        linarith
      have htot : mass y + b ≤ mass Y := by
        refine (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / k)).trans
          (hstep.trans (le_trans ?_ hbudget))
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
          (by positivity)) _
      obtain ⟨z, hz, hzY, hl, hh⟩ := next_block hk hy hyY hb htot
      refine ⟨z, hy.trans hz, hzY, hh.trans hstep,
        fun p => if p ≤ y then a p else p - (j + 1), fun i hi => ?_⟩
      rw [extend_score hy hz a _ hj i (mem_Icc.mp hi).2]
      by_cases hi' : i = j + 1
      · subst i
        rw [ite_eq_left rfl]
        unfold b at hl hh
        exact ⟨fun _ => ⟨by linarith, by linarith⟩, by omega⟩
      rw [ite_eq_right hi', add_zero]
      exact ⟨fun h => (ha i hi).1 (by omega), fun h => (ha i hi).2 (by omega)⟩
  obtain ⟨y, hy, hyY, _, a, ha⟩ := step k le_rfl
  refine ⟨fun p => if p ≤ y then a p else p - 0, fun i hi => ?_⟩
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  rw [extend_score hy hyY a 0 (by omega) i hi₂.le,
    extend_score hy hyY a 0 (by omega) (i + 1) hi₂, ite_eq_right (by omega : i ≠ 0),
    ite_eq_right (by omega : i + 1 ≠ 0), add_zero, add_zero]
  have h₁ := ((ha i (mem_Icc.mpr ⟨hi₁, hi₂.le⟩)).1 hi₂.le).2
  have h₂ := ((ha (i + 1) (mem_Icc.mpr ⟨by omega, hi₂⟩)).1 hi₂).1
  refine (add_le_add_left h₁ _).trans (le_trans ?_ h₂)
  unfold target
  rw [Nat.cast_succ]
  exact le_of_eq (by ring)

private lemma fine_score {k y n i : ℕ} {a : ℕ → ℕ} (hk : 0 < k) (hy : 0 < y)
    (hy' : (k : ℝ) ≤ Real.log y) (hc : ∀ p ∈ y.primesLE, n ≡ a p [MOD p])
    (hi : 0 < n + i) (hs : n + i ≤ 2 ^ (4 * y)) :
    ∑ p ∈ (n + i).primeFactors, weight p ≤ score y a i + 4 / k := by
  let s := y.primesLE.filter fun p => p ∣ a p + i
  have sub : s ⊆ (n + i).primeFactors := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE h,
      ((hc p h |>.add_right i).dvd_iff dvd_rfl).mpr hd, hi.ne'⟩
  have hlog : ∑ p ∈ (n + i).primeFactors, Real.log p ≤ 4 * (y : ℝ) := by
    rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
    have hprod := Nat.le_of_dvd hi (Nat.prod_primeFactors_dvd (n + i))
    have hpos : 0 < ∏ p ∈ (n + i).primeFactors, p :=
      prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    apply le_trans (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (hprod.trans hs)))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  rw [← sum_sdiff sub, add_comm]
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity), sum_mul]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < y by positivity)
  rw [sum_mul]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := s))
    (fun p _ _ => Real.log_natCast_nonneg p)).trans hlog)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h, hn⟩ := mem_sdiff.mp hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
  have hpy : y < p := by
    by_contra! hle
    have hmem := Nat.mem_primesLE.mpr ⟨hle, hpr⟩
    exact hn (mem_filter.mpr ⟨hmem, ((hc p hmem |>.add_right i).dvd_iff dvd_rfl).mp hd⟩)
  rw [mul_right_comm]
  have hw := (le_div_iff₀ (by positivity : (0 : ℝ) < y)).mp (weight_upper hpr hy hpy)
  exact (mul_le_of_le_one_left (by positivity) hw).trans
    (hy'.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hpy.le)))

private lemma realize {k y : ℕ} (hk : 0 < k) (hky : k ≤ y) (hy : (k : ℝ) ≤ Real.log y)
    (a : ℕ → ℕ) (ha : ∀ i ∈ Ico 1 k, score y a i + 5 / k ≤ score y a (i + 1)) :
    k ∈ lengths ((2 ^ (4 * y) : ℕ) : ℝ) := by
  have hnz : ∀ p ∈ y.primesLE, p ≠ 0 := fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hco : Set.Pairwise (↑y.primesLE : Set ℕ) Nat.Coprime :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr h
  let r := Nat.chineseRemainderOfFinset a (fun p => p) y.primesLE hnz hco
  let n := r.val + primorial y
  have hr : r.val < primorial y :=
    Nat.chineseRemainderOfFinset_lt_prod a (fun p => p) hnz hco
  have hc : ∀ p ∈ y.primesLE, n ≡ a p [MOD p] := by
    intro p hp
    have hd := (Nat.prime_of_mem_primesLE hp).dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hp)
    simpa [n] using (r.property p hp).add (Nat.modEq_zero_iff_dvd.mpr hd)
  have hkp : k ≤ primorial y := hky.trans le_primorial_self
  have hkn : k ≤ n := hkp.trans (Nat.le_add_left _ _)
  have hs : n + k ≤ 2 ^ (4 * y) := by
    calc
      _ ≤ 4 * primorial y := by unfold n; omega
      _ ≤ 4 * 4 ^ y := Nat.mul_le_mul_left _ (primorial_le_four_pow _)
      _ = 2 ^ (2 * y + 2) := by rw [pow_add, pow_mul, Nat.mul_comm]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨n, Nat.cast_le.mpr hs, fun i hi => ?_⟩
  have hg := ha i hi
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  have h₁ : 0 < n + i := by omega
  have h₂ : 0 < n + (i + 1) := by omega
  have hu := fine_score hk (hk.trans_le hky) hy hc h₁ (by omega)
  have hl := (score_bounds (hk.trans_le hky) hc h₂ (by omega)).1
  have step : Real.log ↑(n + (i + 1)) ≤ Real.log ↑(n + i) + 1 / (k : ℝ) := by
    have he : ((n + (i + 1) : ℕ) : ℝ) = ↑(n + i) * (1 + 1 / ((n + i : ℕ) : ℝ)) := by
      rw [mul_add, mul_one, mul_one_div_cancel (by positivity)]
      push_cast
      ring
    rw [he, Real.log_mul (by positivity) (by positivity)]
    have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k)
      (Nat.cast_le.mpr (show k ≤ n + i by omega))
    linarith [Real.log_le_sub_one_of_pos
      (by positivity : 0 < 1 + 1 / ((n + i : ℕ) : ℝ))]
  rw [Nat.add_assoc, ← Nat.cast_le (α := ℝ),
    ← Real.log_le_log_iff (by exact_mod_cast Nat.totient_pos.mpr h₂)
      (by exact_mod_cast Nat.totient_pos.mpr h₁), log_totient _ h₂, log_totient _ h₁]
  have he : 5 / (k : ℝ) = 4 / k + 1 / k := by ring
  linarith

private lemma construction_cutoff {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∃ y : ℕ, Real.log^[3] x ≤ Real.log y ∧
      (1 - d) * Real.log^[3] x ≤ mass y ∧ ((2 ^ (4 * y) : ℕ) : ℝ) ≤ x := by
  have h₂ := Real.tendsto_log_atTop.iterate 2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 16),
    h₂.eventually (eventually_ge_atTop (2 * Real.log 16)),
    h₂.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 2)),
    (Real.tendsto_log_atTop.iterate 3).eventually (eventually_ge_atTop (Real.log 2 / d))]
    with x hx hl h₂' hsmall hc
  let y := ⌊Real.log x / 8⌋₊
  change 2 * Real.log 16 ≤ Real.log (Real.log x) at h₂'
  change ‖Real.log (Real.log (Real.log x))‖ ≤ 1 / (2 : ℝ) * ‖Real.log (Real.log x)‖ at hsmall
  have hpos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hpos.le, Real.norm_eq_abs] at hsmall
  have hlower : Real.log (Real.log x) / 2 ≤ Real.log y := by
    have hf : Real.log x / 16 ≤ (y : ℝ) := by
      unfold y
      linarith [Nat.lt_floor_add_one (Real.log x / 8)]
    have h := Real.log_le_log (by linarith : 0 < Real.log x / 16) hf
    rw [Real.log_div (by linarith) (by norm_num)] at h
    linarith
  refine ⟨y, ?_, ?_, ?_⟩
  · change Real.log (Real.log (Real.log x)) ≤ _
    linarith [le_abs_self (Real.log (Real.log (Real.log x)))]
  · have h := Real.log_le_log (half_pos hpos) hlower
    rw [Real.log_div hpos.ne' (by norm_num)] at h
    have hy : 1 < (y : ℝ) := by
      have : 0 < Real.log y := by linarith
      exact (Real.log_pos_iff (Nat.cast_nonneg y)).mp this
    have hm := log_log_le_mass hy
    rw [Nat.floor_natCast] at hm
    rw [div_le_iff₀ hd] at hc
    change Real.log 2 ≤ Real.log (Real.log (Real.log x)) * d at hc
    change (1 - d) * Real.log (Real.log (Real.log x)) ≤ mass y
    linarith
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.log_le_log_iff (by positivity) hx,
      Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hf : (y : ℝ) ≤ Real.log x / 8 := Nat.floor_le (by linarith)
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      Nat.cast_nonneg (α := ℝ) y]

private lemma base_bound {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ t →
      mass k ≤ d * t ∧
      ∀ i ∈ Icc 1 k, score k (fun _ => 0) i ≤ (1 + d) * depth t + 4 := by
  filter_upwards [mass_upper_eventually (by norm_num : (0 : ℝ) < 1),
    Real.tendsto_log_atTop.eventually (mass_upper_eventually hd),
    Real.isLittleO_log_id_atTop.bound (show 0 < d / 2 by positivity),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with t hm hb hs hl ht
  intro k hk
  constructor
  · have hsub := Nat.primesLE_mono (Nat.le_floor hk)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ hp _ =>
      weight_nonneg (Nat.prime_of_mem_primesLE hp))).trans (hm.trans ?_)
    rw [id_eq, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log t)] at hs
    linarith [Real.log_le_self (by linarith : 0 ≤ Real.log t)]
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
  have hsub : (k.primesLE.filter fun p => p ∣ 0 + i) ⊆ i.primeFactors := by
    intro p hp
    obtain ⟨hp, hdv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, by simpa using hdv, by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ hp _ =>
    weight_nonneg (Nat.prime_of_mem_primeFactors hp))).trans ?_
  have hu := (score_bounds (n := i) (i := 0) (a := fun _ => i) (Nat.floor_pos.mpr hl)
    (fun _ _ => Nat.ModEq.refl i) (by omega) (Nat.cast_le.mp (by
      rw [Nat.add_zero]
      exact (Nat.cast_le.mpr hi₂).trans (hk.trans (log_cutoff ht hl))))).2
  rw [Nat.add_zero] at hu
  refine hu.trans (add_le_add_left (le_trans ?_ hb) _)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ hp _ => weight_nonneg (Nat.prime_of_mem_primesLE hp))

private lemma sharp_lower {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 8) :
    ∀ᶠ x : ℝ in atTop, (1 - 6 * d) * Real.log^[3] x ≤
      ((sSup (lengths x) : ℕ) : ℝ) * Real.log^[6] x := by
  have ht := Real.tendsto_log_atTop.iterate 3
  filter_upwards [construction_cutoff hd, ht.eventually (base_bound hd),
    ht.eventually (depth_top.eventually (eventually_ge_atTop (12 / d))),
    ht.eventually (depth_small hd), ht.eventually (eventually_gt_atTop 0)]
    with x hy hb hD hs ht0
  obtain ⟨y, hty, hmy, hyx⟩ := hy
  change (1 - 6 * d) * Real.log^[3] x ≤
    ((sSup (lengths x) : ℕ) : ℝ) * depth (Real.log^[3] x)
  generalize Real.log^[3] x = t at *
  generalize depth t = D at *
  have hdD : 12 ≤ d * D := by rw [div_le_iff₀ hd] at hD; linarith
  have hD0 : 0 < D := by nlinarith
  have hD1 : 1 ≤ D := by nlinarith
  have hpos : 0 < (1 + 2 * d) * D := by positivity
  let q : ℝ := (1 - 3 * d) * t / ((1 + 2 * d) * D)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by linarith) ht0.le) hpos.le
  let k := ⌊q⌋₊
  have hkq : (k : ℝ) ≤ q := Nat.floor_le hq0
  have hqk : q < k + 1 := Nat.lt_floor_add_one q
  have hqD : q * ((1 + 2 * d) * D) = (1 - 3 * d) * t := div_mul_cancel₀ _ hpos.ne'
  have hmain : (1 - 6 * d) * t ≤ (k : ℝ) * D := by
    have h1 : (1 - 5 * d) * t * (1 + 2 * d) ≤ (1 - 3 * d) * t := by nlinarith
    have h2 : (1 - 5 * d) * t ≤ q * D := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < 1 + 2 * d)
      rw [show q * D * (1 + 2 * d) = q * ((1 + 2 * d) * D) by ring, hqD]
      exact h1
    nlinarith [mul_le_mul_of_nonneg_right hqk.le hD0.le]
  refine hmain.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hD0.le)
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · rw [h0]
    exact Nat.zero_le _
  have hkt : (k : ℝ) ≤ t := hkq.trans (by
    rw [div_le_iff₀ hpos]
    nlinarith)
  obtain ⟨hmk, hsc⟩ := hb k hkt
  have hky : (k : ℝ) ≤ Real.log y := hkt.trans hty
  have hky' : k ≤ y := Nat.cast_le.mp (hky.trans (Real.log_le_self (Nat.cast_nonneg y)))
  have hbudget : mass k + k * ((1 + d) * D + 4 + 8) ≤ mass y := by
    have h₁ : (k : ℝ) * ((1 + d) * D + 4 + 8) ≤ k * ((1 + 2 * d) * D) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    have h₂ : (k : ℝ) * ((1 + 2 * d) * D) ≤ (1 - 3 * d) * t := by
      rw [← hqD]
      exact mul_le_mul_of_nonneg_right hkq hpos.le
    linarith
  obtain ⟨a, ha⟩ := allocate hk hky' (add_nonneg (mul_nonneg (by linarith) hD0.le)
    (by norm_num)) hsc hbudget
  obtain ⟨n, hn, hr⟩ := realize hk hky' hky a ha
  exact le_csSup (lengths_bdd x) ⟨n, hn.trans hyx, hr⟩

end Helpers

/-- **Pollack–Pomerance–Treviño: nonincreasing runs of Euler's function.** For real $x$, let
$G_\varphi(x)$ be the largest natural number $k$ for which there is a natural number $n \ge 0$ with
$n + k \le x$ and $\varphi(n + 1) \ge \varphi(n + 2) \ge \cdots \ge \varphi(n + k)$ (and $0$ if
there is no such $k$), where $\varphi$ is Euler's totient function. Then
$G_\varphi(x) \sim \log_3 x / \log_6 x$ as $x \to \infty$, where $\log_j$ denotes the $j$-fold
iterate of the natural logarithm.

This follows the definition of $G_f(x)$ in the paper (arXiv:2402.06832v4, Section 1): $G_f(x)$ is
the largest $k$ for which $f(n+1) \ge f(n+2) \ge \cdots \ge f(n+k)$ has a solution with
$n + k \le x$.

Source: Noah Lebowitz-Lockard and J.C. Saunders, *Runs of Integers with Constant Values of the
Carmichael Function*, INTEGERS 24 (2024), Article A91, Theorem 1 (`integers-2024-A91-thm-1`),
quoted there from Pollack, Pomerance, and Treviño. -/
public theorem totient_nonincreasing_run_length_isEquivalent :
    Asymptotics.IsEquivalent atTop
      (fun x : ℝ => ((sSup {k : ℕ | ∃ n : ℕ, ((n + k : ℕ) : ℝ) ≤ x ∧
        ∀ i ∈ Finset.Ico 1 k, Nat.totient (n + i + 1) ≤ Nat.totient (n + i)} : ℕ) : ℝ))
      fun x : ℝ => Real.log^[3] x / Real.log^[6] x
    := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (1 / 16) (ε / 16)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 / 16 := min_le_left _ _
  have hd₂ : d ≤ ε / 16 := min_le_right _ _
  filter_upwards [sharp_upper hd (by linarith), sharp_lower hd (by linarith),
    (Real.tendsto_log_atTop.iterate 3).eventually (eventually_gt_atTop 0)] with x hu hl h3
  change dist (((sSup (lengths x) : ℕ) : ℝ) / (Real.log^[3] x / Real.log^[6] x)) 1 < ε
  rw [Real.dist_eq, div_div_eq_mul_div, abs_sub_lt_iff]
  generalize ((sSup (lengths x) : ℕ) : ℝ) = K at *
  generalize Real.log^[3] x = A at *
  generalize Real.log^[6] x = B at *
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
    have hc : 1 + 3 * d < (1 - d) * (ε + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hd₁ hε.le]
    have h : (1 + 3 * d) * A < (1 - d) * ((ε + 1) * A) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hc h3
    refine lt_of_mul_lt_mul_left ?_ (by linarith : (0 : ℝ) ≤ 1 - d)
    rw [← mul_assoc]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ h3]
    nlinarith

end

end MetaMathlibExt
