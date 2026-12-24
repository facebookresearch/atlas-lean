/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Secondary terms in the rational power-surface count
-/
namespace RationalPowerHeightCounts
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius
private lemma sum_indicator (N a b : ℕ) (ha : a ∈ Ioc 0 N) (hb : b ∈ Ioc 0 N) :
    (if a.Coprime b then (1 : ℝ) else 0) =
      ∑ d ∈ Ioc 0 N, if d ∣ a ∧ d ∣ b then (μ d : ℝ) else 0 := by
  have hpos := Nat.gcd_pos_of_pos_left b (mem_Ioc.mp ha).1
  have he : (Ioc 0 N).filter (fun d ↦ d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d; simp only [mem_filter, mem_Ioc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, H⟩; exact ⟨H, hpos.ne'⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact
        ⟨⟨Nat.pos_of_dvd_of_pos h1 (mem_Ioc.mp ha).1,
            (Nat.le_of_dvd (mem_Ioc.mp hb).1 h2).trans (mem_Ioc.mp hb).2⟩,
          h1, h2⟩
  have H :=
    congrArg (fun f : ArithmeticFunction ℝ ↦ f (a.gcd b))
      (coe_zeta_mul_coe_moebius (R := ℝ))
  rw [← sum_filter, he]; symm
  simpa only [coe_zeta_mul_apply, intCoe_apply, ArithmeticFunction.one_apply,
    Nat.Coprime] using H

private lemma muSeries :
    HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have H := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at H
  have hh := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have ht : LSeries (fun n ↦ (μ n : ℂ)) 2 = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mpr
    linear_combination 6 * H
  rw [ht] at hh
  have hr := Complex.hasSum_re hh
  refine hr.congr_fun (fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [LSeries.term, hn, ite_false]
    rw [show (n : ℂ) ^ (2 : ℂ) = ((n : ℝ) ^ 2 : ℂ) by norm_cast]
    norm_cast

private noncomputable def region (R : ℕ) (c : ℝ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 R) ×ˢ (Ioc 0 R)).filter fun w => (w.2 : ℝ) ≤ c * w.1

private noncomputable def visible (R : ℕ) (c : ℝ) : ℕ :=
  ((region R c).filter fun w => w.1.Coprime w.2).card

private lemma regionMem {R u v : ℕ} {c : ℝ} :
    (u, v) ∈ region R c ↔ (0 < u ∧ u ≤ R) ∧ (0 < v ∧ v ≤ R) ∧ (v : ℝ) ≤ c * u := by
  simp [region, and_assoc]

private lemma scaled {d : ℕ} (hd : 0 < d) (R : ℕ) (c : ℝ) :
    ((region R c).filter fun w => d ∣ w.1 ∧ d ∣ w.2).card = (region (R / d) c).card := by
  symm; apply card_bij fun (w : ℕ × ℕ) _ => (d * w.1, d * w.2)
  · rintro ⟨u, v⟩ h; rcases regionMem.mp h with ⟨hu, hv, h⟩; apply mem_filter.mpr
    refine
      ⟨regionMem.mpr ⟨⟨Nat.mul_pos hd hu.1, ?_⟩, ⟨Nat.mul_pos hd hv.1, ?_⟩, ?_⟩,
        dvd_mul_right .., dvd_mul_right ..⟩
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu.2
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hv.2
    · push_cast; rw [mul_left_comm c]; gcongr
  · rintro ⟨u, v⟩ _ ⟨x, y⟩ _ e; have f := Prod.mk.inj e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd f.1) (Nat.eq_of_mul_eq_mul_left hd f.2)
  · rintro ⟨u, v⟩ h; obtain ⟨r, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := mem_filter.mp h
    obtain ⟨hx, hy, h⟩ := regionMem.mp r
    refine
      ⟨(x, y),
        regionMem.mpr
          ⟨⟨by nlinarith [hx.1],
              (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hx.2)⟩,
            ⟨by nlinarith [hy.1],
              (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hy.2)⟩,
            ?_⟩,
        rfl⟩
    push_cast at h; rw [mul_left_comm c] at h
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hd)).mp h

private lemma inversion (R : ℕ) (c : ℝ) :
    (visible R c : ℝ) = ∑ d ∈ Ioc 0 R, (μ d : ℝ) * (region (R / d) c).card := by
  classical unfold visible; rw [← sum_boole]
  calc
    _ = ∑ w ∈ region R c, ∑ d ∈ Ioc 0 R, if d ∣ w.1 ∧ d ∣ w.2 then (μ d : ℝ) else 0 := by
      apply sum_congr rfl; intro w hw
      obtain ⟨u, v⟩ := mem_product.mp (mem_filter.mp hw).1; exact sum_indicator R _ _ u v
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro d hd
      rw [← sum_filter, sum_const, nsmul_eq_mul, scaled (mem_Ioc.mp hd).1, mul_comm]

private lemma slices (R : ℕ) {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ 1) :
    (region R c).card = ∑ u ∈ Ioc 0 R, ⌊c * u⌋₊ := by
  have e (u : ℕ) (hu : u ∈ Ioc 0 R) :
    ((Ioc 0 R).filter fun v : ℕ => (v : ℝ) ≤ c * u) = Ioc 0 ⌊c * u⌋₊ := by
    have up : c * (u : ℝ) ≤ R :=
      calc
        _ ≤ 1 * (u : ℝ) := by gcongr
        _ ≤ R := by simpa using (show (u : ℝ) ≤ R by exact_mod_cast (mem_Ioc.mp hu).2)
    ext v
    simp only [mem_filter, mem_Ioc, Nat.le_floor_iff (mul_nonneg hc (Nat.cast_nonneg _))]
    constructor
    · rintro ⟨⟨h, _⟩, q⟩; exact ⟨h, q⟩
    · rintro ⟨h, q⟩; exact ⟨⟨h, by exact_mod_cast q.trans up⟩, q⟩
  unfold region; rw [card_eq_sum_ones, sum_filter, Finset.sum_product]
  apply sum_congr rfl; intro u hu; rw [sum_boole, e u hu, Nat.card_Ioc, Nat.sub_zero]; rfl

private lemma rawApprox (R : ℕ) {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ 1) :
    |((region R c).card : ℝ) - c * R ^ 2 / 2| ≤ (R : ℝ) := by
  have sumU : (∑ u ∈ Ioc 0 R, (u : ℝ)) = (R : ℝ) * (R + 1) / 2 := by
    induction R with
    | zero => simp
    | succ R ih => rw [sum_Ioc_succ_top (Nat.zero_le R), ih]; push_cast; ring
  have floors (u : ℕ) : (⌊c * u⌋₊ : ℝ) ≤ c * u ∧ c * u - 1 ≤ ⌊c * u⌋₊ :=
    ⟨Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (c * u)]⟩
  rw [slices R hc ht, Nat.cast_sum]
  have a := sum_le_sum (s := Ioc 0 R) fun u _ => (floors u).1
  have b := sum_le_sum (s := Ioc 0 R) fun u _ => (floors u).2; rw [← mul_sum, sumU] at a
  rw [sum_sub_distrib, ← mul_sum, sumU] at b
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] at b
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg hc (Nat.cast_nonneg R),
      mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (R : ℕ) : 0 ≤ (R : ℝ))]

private noncomputable def muTerm (d : ℕ) : ℝ :=
  (μ d : ℝ) / (d : ℝ) ^ 2

private noncomputable def partialMu (R : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 R, muTerm d

private lemma muBound (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one (n := d)

private lemma stepTail {d : ℕ} (hd : 0 < d) :
    |muTerm (d + 1)| ≤ 1 / (d : ℝ) - 1 / ((d : ℝ) + 1) := by
  have z : (0 : ℝ) < d := by exact_mod_cast hd
  rw [muTerm, abs_div, abs_of_nonneg (sq_nonneg ((d + 1 : ℕ) : ℝ))]; push_cast
  calc
    _ ≤ 1 / ((d : ℝ) + 1) ^ 2 := by gcongr; exact muBound _
    _ ≤ _ := by field_simp; linarith

private lemma muTail {R : ℕ} (hR : 0 < R) :
    |partialMu R - 6 / Real.pi ^ 2| ≤ 1 / (R : ℝ) := by
  have partBound (j : ℕ) :
    |partialMu (R + j) - partialMu R| ≤ 1 / (R : ℝ) - 1 / ((R + j : ℕ) : ℝ) := by
    induction j with
    | zero => simp
    | succ j
      ih =>
      have e : partialMu (R + j + 1) = partialMu (R + j) + muTerm (R + j + 1) :=
        sum_Ioc_succ_top (Nat.zero_le _) _
      rw [show R + (j + 1) = R + j + 1 by
      omega, e, add_sub_right_comm]
      apply (abs_add_le ..).trans; have t := stepTail (d := R + j) (by omega)
      push_cast at t ih ⊢; linarith
  have part (n : ℕ) : partialMu n = ∑ d ∈ range (n + 1), muTerm d := by
    have union : insert 0 (Ioc 0 n) = range (n + 1) := by ext k; simp
    rw [← union, sum_insert (by simp)]; simp [partialMu, muTerm]
  have lim : Tendsto (fun j : ℕ => partialMu (R + j)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
    simp_rw [part]
    exact
      muSeries.tendsto_sum_nat.comp
        (show Tendsto (fun j : ℕ => R + j + 1) atTop atTop by
          apply tendsto_atTop_mono (fun j => show j ≤ R + j + 1 by omega) tendsto_id)
  rw [abs_sub_comm]; apply le_of_tendsto (lim.sub_const (partialMu R)).abs
  filter_upwards with j; apply (partBound j).trans; exact sub_le_self _ (by positivity)

private lemma scaledError {R d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ 1) :
    |((region (R / d) c).card : ℝ) - c * ((R : ℝ) / d) ^ 2 / 2| ≤ 2 * ((R : ℝ) / d) := by
  let x : ℝ := (R : ℝ) / d; let y : ℝ := (R / d : ℕ)
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hxy : y ≤ x := by
    apply (le_div_iff₀ dp).mpr; dsimp [y]
    exact_mod_cast Nat.div_mul_le_self R d
  have hyx : x ≤ y + 1 := by
    apply (div_le_iff₀ dp).mpr; dsimp [y]
    exact_mod_cast
      (show R ≤ (R / d + 1) * d by
        have u := Nat.mod_add_div R d
        have h := Nat.mod_lt R hd; rw [add_mul, one_mul, mul_comm (R / d)]; omega)
  have sqB : 0 ≤ x ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy hxy 2)
  have sqT : x ^ 2 - y ^ 2 ≤ 2 * x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (show 0 ≤ x + y by linarith)]
  have raw := abs_le.mp (rawApprox (R / d) hc ht); change |_ - c * x ^ 2 / 2| ≤ 2 * x
  change -y ≤ _ - c * y ^ 2 / 2 ∧ _ ≤ y at raw; rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hc sqB, mul_nonneg (sub_nonneg.mpr ht) sqB]

private lemma visibleApprox {R : ℕ} (hR : 0 < R) {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ 1) :
    |(visible R c : ℝ) - 3 * c * (R : ℝ) ^ 2 / Real.pi ^ 2| ≤ 3 * R * (1 + Real.log R) := by
  let K : ℝ := c * R ^ 2 / 2; have k0 : 0 ≤ K := by dsimp [K]; positivity
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  have ham : (∑ d ∈ Ioc 0 R, 1 / (d : ℝ)) ≤ 1 + Real.log R := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div, show Ioc 0 R = Icc 1 R by ext; simp; omega] using harmonic_le_one_add_log R
  have s : |(visible R c : ℝ) - K * partialMu R| ≤ 2 * R * (1 + Real.log R) := by
    rw [inversion, partialMu, mul_sum, ← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine
      (sum_le_sum (s := Ioc 0 R) (g := fun d : ℕ => 2 * (R : ℝ) * (1 / (d : ℝ))) ?_).trans
        ?_
    · intro d hd
      have e :
        (μ d : ℝ) * (region (R / d) c).card - K * muTerm d =
          (μ d : ℝ) * ((region (R / d) c).card - c * ((R : ℝ) / d) ^ 2 / 2) :=
        by dsimp [K, muTerm]; ring
      rw [e, abs_mul]
      calc
        _ ≤ 1 * (2 * ((R : ℝ) / d)) :=
          mul_le_mul (muBound _) (scaledError (mem_Ioc.mp hd).1 hc ht) (abs_nonneg _)
            zero_le_one
        _ = _ := by ring
    · rw [← mul_sum]; gcongr
  have t : |K * partialMu R - 3 * c * R ^ 2 / Real.pi ^ 2| ≤ (R : ℝ) := by
    rw [show
        K * partialMu R - 3 * c * R ^ 2 / Real.pi ^ 2 =
          K * (partialMu R - 6 / Real.pi ^ 2)
        by dsimp [K]; ring,
      abs_mul, abs_of_nonneg k0]
    apply le_trans (mul_le_mul_of_nonneg_left (muTail hR) k0); dsimp [K]; field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (R : ℝ))]
  have l : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  calc
    _ ≤
        |(visible R c : ℝ) - K * partialMu R| +
          |K * partialMu R - 3 * c * R ^ 2 / Real.pi ^ 2| :=
      abs_sub_le ..
    _ ≤ _ := by nlinarith [mul_nonneg hp.le l]

private noncomputable def width (n : ℕ) : ℝ :=
  1 - ((2 : ℝ) ^ ((n : ℝ)⁻¹))⁻¹

private lemma wBounds {n : ℕ} (hn : 0 < n) : 0 < width n ∧ width n < 1 := by
  have one : 1 < (2 : ℝ) ^ ((n : ℝ)⁻¹) := Real.one_lt_rpow (by norm_num) (by positivity)
  unfold width
  constructor <;>
    linarith [inv_lt_one_of_one_lt₀ one, inv_pos.mpr (zero_lt_one.trans one)]

private lemma shape {u v n : ℕ} (hn : 0 < n) (h : v ≤ u) :
    u ^ n ≤ 2 * v ^ n ↔ ((u - v : ℕ) : ℝ) ≤ width n * u := by
  let b : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have b0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have bn : b ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) hn.ne'
  rw [show u ^ n ≤ 2 * v ^ n ↔ (u : ℝ) ^ n ≤ 2 * (v : ℝ) ^ n by norm_cast, ← bn, ←
    mul_pow,
    pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (mul_nonneg b0.le (Nat.cast_nonneg _))
      hn.ne',
    Nat.cast_sub h]
  change (u : ℝ) ≤ b * v ↔ (u : ℝ) - v ≤ (1 - b⁻¹) * u
  rw [sub_mul, one_mul, mul_comm b⁻¹, ← div_eq_mul_inv]
  rw [sub_le_sub_iff_left, div_le_iff₀ b0, mul_comm]

private def sl (T m n : ℕ) : Finset (ℕ × ℕ) :=
  let R := Nat.nthRoot m T
  ((Ioc 0 R) ×ˢ (Ioc 0 R)).filter fun w =>
    w.2 < w.1 ∧ w.1.Coprime w.2 ∧ w.1 ^ n ≤ 2 * w.2 ^ n

private lemma slMem {T m n u v : ℕ} (hm : 0 < m) :
    (u, v) ∈ sl T m n ↔ 0 < v ∧ v < u ∧ u.Coprime v ∧ u ^ n ≤ 2 * v ^ n ∧ u ^ m ≤ T := by
  simp only [sl, mem_filter, mem_product, mem_Ioc]; rw [← Nat.le_nthRoot_iff hm.ne']
  omega

private lemma sizeSl (T m n : ℕ) (hn : 0 < n) :
    (sl T m n).card = visible (Nat.nthRoot m T) (width n) := by
  let R := Nat.nthRoot m T; have hw := wBounds hn
  unfold sl visible; apply card_bij (fun (w : ℕ × ℕ) _ => (w.1, w.1 - w.2))
  · rintro ⟨u, v⟩ h
    obtain ⟨⟨hu, hv⟩, lt, co, pow⟩ := mem_filter.mp h |>.imp_left mem_product.mp
    apply mem_filter.mpr
    have e : u.Coprime (u - v) := by rw [Nat.coprime_self_sub_right lt.le]; exact co
    exact
      ⟨regionMem.mpr
          ⟨mem_Ioc.mp hu, ⟨by omega, (Nat.sub_le ..).trans (mem_Ioc.mp hu).2⟩,
            (shape hn lt.le).mp pow⟩,
        e⟩
  · rintro ⟨u, v⟩ h ⟨x, y⟩ g e; have f := Prod.mk.inj e
    obtain ⟨l, _, _⟩ := (mem_filter.mp h).2; obtain ⟨l', _, _⟩ := (mem_filter.mp g).2
    dsimp only at *; exact Prod.ext f.1 (by omega)
  · rintro ⟨u, t⟩ h; obtain ⟨hr, co⟩ := mem_filter.mp h
    obtain ⟨hu, ht, cut⟩ := regionMem.mp hr
    have lt : t < u := by
      exact_mod_cast
        (cut.trans_lt
          (show width n * (u : ℝ) < u by
            simpa using
              mul_lt_mul_of_pos_right hw.2 (show (0 : ℝ) < u by exact_mod_cast hu.1)))
    refine
      ⟨(u, u - t),
        mem_filter.mpr
          ⟨mem_product.mpr
              ⟨mem_Ioc.mpr hu, mem_Ioc.mpr ⟨by omega, (Nat.sub_le ..).trans hu.2⟩⟩,
            by dsimp; omega, ?_, ?_⟩,
        ?_⟩
    · simpa only [Nat.coprime_self_sub_right lt.le] using co
    · apply (shape hn (Nat.sub_le u t)).mpr; simpa only [Nat.sub_sub_self lt.le] using cut
    · simp only [Nat.sub_sub_self lt.le]

private def exps (T : ℕ) : Finset (ℕ × ℕ) :=
  let L := Nat.log 2 T
  ((range (L + 1)) ×ˢ (range (L + 1))).filter fun e =>
    e.2 < e.1 ∧ e.1 < 2 * e.2 ∧ e.1.Coprime e.2

private def params (T : ℕ) :=
  (exps T).sigma (fun e => sl T e.1 e.2)

private abbrev frac (u v : ℕ) : ℚ :=
  (u : ℚ) / v

private abbrev height (x : ℚ) : ℕ :=
  max x.num.natAbs x.den

private lemma fract {u v : ℕ} (hv : 0 < v) (h : u.Coprime v) :
    (frac u v).num.natAbs = u ∧ (frac u v).den = v := by
  have a :=
    Rat.num_div_eq_of_coprime (a := (u : ℤ)) (b := (v : ℤ)) (by exact_mod_cast hv)
      (by simpa using h)
  have b :=
    Rat.den_div_eq_of_coprime (a := (u : ℤ)) (b := (v : ℤ)) (by exact_mod_cast hv)
      (by simpa using h)
  constructor
  · simpa [frac] using congrArg Int.natAbs a
  · apply Int.ofNat_inj.mp; simpa only [Int.cast_natCast] using b

private lemma canonical {x : ℚ} (hx : 0 < x) : x = frac x.num.natAbs x.den := by
  unfold frac; conv_lhs => rw [← x.num_div_den]
  rw [← Int.cast_natCast (R := ℚ) x.num.natAbs,
    Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]

private lemma hpwr {u v : ℕ} (h0 : 0 < v) (h : v ≤ u) (c : u.Coprime v) (n : ℕ) :
    height (frac u v ^ n) = u ^ n := by
  obtain ⟨a, b⟩ := fract h0 c
  rw [height, Rat.num_pow, Int.natAbs_pow, Rat.den_pow, a, b,
    max_eq_left (Nat.pow_le_pow_left h _)]

private lemma powerEq {x z : ℚ} (hx : 0 < x) (hz : 0 < z) {m n : ℕ} (hn : 0 < n) :
    (z : ℝ) = (x : ℝ) ^ ((m : ℝ) / n) ↔ z ^ n = x ^ m := by
  have x0 : (0 : ℝ) < x := by exact_mod_cast hx
  have z0 : (0 : ℝ) < z := by exact_mod_cast hz
  have eq : ((x : ℝ) ^ ((m : ℝ) / n)) ^ n = (x : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le, div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  constructor
  · intro e; rw [← e] at eq; exact_mod_cast eq
  · intro e; have h' : (z : ℝ) ^ n = (x : ℝ) ^ m := by exact_mod_cast e
    exact (pow_left_inj₀ z0.le (Real.rpow_nonneg x0.le _) hn.ne').mp (h'.trans eq.symm)

private lemma rationalBase {x z : ℚ} (hx : 1 < x) (hz : 0 < z) {m n : ℕ}
    (c : n.Coprime m) (e : z ^ n = x ^ m) : ∃ b : ℚ, 1 < b ∧ b ^ n = x ∧ b ^ m = z := by
  let A := Nat.gcdA n m; let B := Nat.gcdB n m
  have bez : (n : ℤ) * A + (m : ℤ) * B = 1 :=
    (Nat.gcd_eq_gcd_ab n m).symm.trans (by rw [c.gcd_eq_one]; rfl)
  have x0 : 0 < x := lt_trans zero_lt_one hx; let b := x ^ A * z ^ B
  have pos : 0 < b := mul_pos (zpow_pos x0 _) (zpow_pos hz _)
  have first : b ^ n = x := by
    change (x ^ A * z ^ B) ^ n = x
    rw [mul_pow, ← zpow_natCast (z ^ B), ← zpow_mul, mul_comm B, zpow_mul, zpow_natCast,
      e, ← zpow_natCast (x ^ A), ← zpow_mul, ← zpow_natCast x m, ← zpow_mul, ←
      zpow_add₀ x0.ne', mul_comm A, bez, zpow_one]
  have last : b ^ m = z := by
    change (x ^ A * z ^ B) ^ m = z
    rw [mul_pow, ← zpow_natCast (x ^ A), ← zpow_mul, mul_comm A, zpow_mul, zpow_natCast, ←
      e, ← zpow_natCast (z ^ B), ← zpow_mul, ← zpow_natCast z n, ← zpow_mul, ←
      zpow_add₀ hz.ne', mul_comm B, bez, zpow_one]
  exact
    ⟨b, by by_contra! le; have y := pow_le_one₀ pos.le le (n := n); linarith [first],
      first, last⟩

private abbrev Param :=
  Σ _ : ℕ × ℕ, ℕ × ℕ

private abbrev mkPt (w : Param) : ℚ × ℚ × ℚ :=
  (frac w.2.1 w.2.2 ^ w.1.2, frac w.1.1 w.1.2, frac w.2.1 w.2.2 ^ w.1.1)

private def points (T : ℕ) : Finset (ℚ × ℚ × ℚ) :=
  (params T).image mkPt

private lemma good {T m n u v : ℕ} :
    (⟨(m, n), (u, v)⟩ : Param) ∈ params T ↔
      n < m ∧
        m < 2 * n ∧
          m.Coprime n ∧ 0 < v ∧ v < u ∧ u.Coprime v ∧ u ^ n ≤ 2 * v ^ n ∧ u ^ m ≤ T := by
  simp only [params, mem_sigma, exps, mem_filter, mem_product, mem_range]; constructor
  · rintro ⟨⟨_, lt, lt', c⟩, h⟩; exact ⟨lt, lt', c, (slMem (by omega)).mp h⟩
  · rintro ⟨l, t, c, z, lt, co, p, h⟩
    have ut : 2 ^ m ≤ T := (Nat.pow_le_pow_left (by omega : 2 ≤ u) m).trans h
    have lg := Nat.le_log_of_pow_le (by decide : 1 < 2) ut
    exact ⟨⟨⟨by omega, by omega⟩, l, t, c⟩, (slMem (by omega)).mpr ⟨z, lt, co, p, h⟩⟩

private abbrev cond (T : ℕ) (w : ℚ × ℚ × ℚ) : Prop :=
  1 < w.1 ∧
    w.1 ≤ 2 ∧
      1 < w.2.1 ∧
        w.2.1 < 2 ∧
          (w.2.2 : ℝ) = (w.1 : ℝ) ^ (w.2.1 : ℝ) ∧
            max (height w.1) (max (height w.2.1) (height w.2.2)) ≤ T

private lemma oneFrac {u v : ℕ} (hv : 0 < v) : 1 < frac u v ↔ v < u := by
  rw [frac, lt_div_iff₀ (by positivity), one_mul, Nat.cast_lt]

private lemma twoFrac {m n : ℕ} (hn : 0 < n) : frac m n < 2 ↔ m < 2 * n := by
  rw [frac, div_lt_iff₀ (by positivity)]; norm_cast

private lemma xBound {u v n : ℕ} (hv : 0 < v) : frac u v ^ n ≤ 2 ↔ u ^ n ≤ 2 * v ^ n := by
  rw [frac, div_pow, div_le_iff₀ (by positivity)]; norm_cast

private lemma condPoint {T : ℕ} {w : Param} (hw : w ∈ params T) : cond T (mkPt w) := by
  obtain ⟨⟨m, n⟩, u, v⟩ := w; obtain ⟨l, t, c, z, lt, co, p, h⟩ := good.mp hw
  have hn : 0 < n := by omega
  have bx := (oneFrac z).mpr lt; have by' := (oneFrac hn).mpr l
  have hx := one_lt_pow₀ bx hn.ne'; have hz := pow_pos (zero_lt_one.trans bx) m
  have eq : ((frac u v ^ m : ℚ) : ℝ) = ((frac u v ^ n : ℚ) : ℝ) ^ ((m : ℝ) / n) :=
    (powerEq (zero_lt_one.trans hx) hz hn).mpr (by rw [← pow_mul, ← pow_mul, mul_comm])
  have f : ((frac m n : ℚ) : ℝ) = (m : ℝ) / n := by simp [frac]
  refine ⟨hx, (xBound z).mpr p, by', (twoFrac hn).mpr t, ?_, ?_⟩
  · change _ = _ ^ ((frac m n : ℚ) : ℝ); rw [f]; exact eq
  · change
      max (height (frac u v ^ n)) (max (height (frac m n)) (height (frac u v ^ m))) ≤ T
    rw [hpwr z lt.le co, hpwr z lt.le co]; obtain ⟨a, b⟩ := fract hn c
    rw [height, a, b, max_eq_left l.le]
    have a' : u ^ n ≤ u ^ m := Nat.pow_le_pow_right (by omega) l.le
    have b' : m ≤ u ^ m :=
      le_trans (Nat.le_of_lt ((Nat.lt_two_pow_self : m < 2 ^ m)))
        (Nat.pow_le_pow_left (by omega) _)
    omega

private lemma allPoints {T : ℕ} {w : ℚ × ℚ × ℚ} (h : cond T w) : w ∈ points T := by
  obtain ⟨x, y, z⟩ := w; obtain ⟨hx, x2, hy, y2, he, hh⟩ := h; dsimp only at *
  let m := y.num.natAbs; let n := y.den; have hn : 0 < n := y.pos
  have fyr : y = frac m n := canonical (zero_lt_one.trans hy)
  have l : n < m := (oneFrac hn).mp (fyr ▸ hy)
  have t : m < 2 * n := (twoFrac hn).mp (fyr ▸ y2); have c : m.Coprime n := y.reduced
  have zx : 0 < z := by
    exact_mod_cast
      (show (0 : ℝ) < z by
        rw [he]
        exact Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans hx)) _)
  have e : z ^ n = x ^ m := by
    apply (powerEq (zero_lt_one.trans hx) zx hn).mp
    convert he using 2; rw [fyr]; simp [frac]
  obtain ⟨b, hb, bx, bz⟩ := rationalBase hx zx c.symm e; let u := b.num.natAbs
  let v := b.den; have z0 : 0 < v := b.pos
  have bfr : b = frac u v := canonical (zero_lt_one.trans hb)
  have co : u.Coprime v := b.reduced; have lt : v < u := (oneFrac z0).mp (bfr ▸ hb)
  rw [bfr] at bx bz
  have p : u ^ n ≤ 2 * v ^ n := (xBound z0).mp (bx ▸ x2)
  have cut : u ^ m ≤ T := by
    rw [← hpwr z0 lt.le co, bz]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  apply mem_image.mpr
  exact
    ⟨⟨(m, n), (u, v)⟩, good.mpr ⟨l, t, c, z0, lt, co, p, cut⟩,
      Prod.ext bx (Prod.ext fyr.symm bz)⟩

private lemma paramInj (T : ℕ) : Set.InjOn mkPt (params T : Set Param) := by
  rintro ⟨⟨m, n⟩, u, v⟩ h ⟨⟨a, b⟩, c, d⟩ g eq
  obtain ⟨l, t, co, z, lt, co', _, _⟩ := good.mp h
  obtain ⟨l', t', ab, d0, cd, cc, _, _⟩ := good.mp g; have nh : 0 < n := by omega
  have bh : 0 < b := by omega
  have y : frac m n = frac a b := congrArg (fun v : ℚ × ℚ × ℚ => v.2.1) eq
  have x : frac u v ^ n = frac c d ^ b := congrArg Prod.fst eq
  obtain ⟨f, j⟩ := fract nh co; obtain ⟨k, hb⟩ := fract bh ab; rw [y, k] at f
  rw [y, hb] at j; subst a; subst b
  have same : frac u v = frac c d :=
    (pow_left_inj₀ (le_of_lt (zero_lt_one.trans ((oneFrac z).mpr lt)))
          (le_of_lt (zero_lt_one.trans ((oneFrac d0).mpr cd))) nh.ne').mp
      x
  obtain ⟨i, j⟩ := fract z co'; obtain ⟨k, e⟩ := fract d0 cc; rw [same, k] at i
  rw [same, e] at j; subst c; subst d; rfl

private lemma formulaCount (T : ℕ) :
    (points T).card = ∑ e ∈ exps T, (sl T e.1 e.2).card := by
  rw [points, card_image_of_injOn (paramInj T), params, card_sigma]

private noncomputable def root (T m : ℕ) : ℝ :=
  (T : ℝ) ^ ((m : ℝ)⁻¹)

private noncomputable def K (n : ℕ) : ℝ :=
  3 * width n / Real.pi ^ 2

private lemma realRoot {T m : ℕ} (hm : 0 < m) :
    ((Nat.nthRoot m T) : ℝ) ≤ root T m ∧ root T m < ((Nat.nthRoot m T) : ℝ) + 1 := by
  have a : 0 ≤ root T m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have b : root T m ^ m = T := Real.rpow_inv_natCast_pow (Nat.cast_nonneg T) hm.ne'
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) a hm.ne').mp; rw [b]
    exact_mod_cast (Nat.pow_nthRoot_le (.inl hm.ne') : (m.nthRoot T) ^ m ≤ T)
  · apply (pow_lt_pow_iff_left₀ a (by positivity) hm.ne').mp; rw [b]
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hm.ne' T

private lemma powerRoot (T m : ℕ) : root T m ^ 2 = (T : ℝ) ^ ((2 : ℝ) / m) := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg T)]; congr 1; ring

private lemma rootBound {T m n : ℕ} (ht : 1 ≤ T) (hn : 0 < n) (h : n ≤ m) :
    root T m ≤ root T n := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht)
  exact inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast h)

private lemma Kbounds {n : ℕ} (hn : 0 < n) : 0 ≤ K n ∧ K n ≤ 1 := by
  obtain ⟨a, b⟩ := wBounds hn; have pi := Real.pi_gt_three; unfold K; constructor
  · positivity
  · apply (div_le_one (sq_pos_of_pos Real.pi_pos)).mpr; nlinarith

private lemma sliceApprox {T m n : ℕ} (hT : 1 ≤ T) (hm : 0 < m) (hn : 0 < n) :
    |((sl T m n).card : ℝ) - K n * (T : ℝ) ^ ((2 : ℝ) / m)| ≤
      5 * root T m * (1 + Real.log T) := by
  let R := Nat.nthRoot m T; let X := root T m
  have R0 : 0 < R := (Nat.le_nthRoot_iff hm.ne').mpr (by simpa using hT : 1 ^ m ≤ T)
  have ⟨h1, h2⟩ := realRoot (T := T) hm
  have X0 : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have xt : X ≤ T := by
    change (T : ℝ) ^ ((m : ℝ)⁻¹) ≤ T
    nth_rw 2 [← Real.rpow_one (T : ℝ)]; apply Real.rpow_le_rpow_of_exponent_le one
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  have lg := Real.log_nonneg one
  have rl : Real.log R ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast R0) (h1.trans xt)
  obtain ⟨cl, cu⟩ := wBounds hn; have H := visibleApprox R0 cl.le cu.le
  rw [sizeSl T m n hn, ← powerRoot]; change |(visible R (width n) : ℝ) - K n * X ^ 2| ≤ _
  have err :
    |(visible R (width n) : ℝ) - K n * (R : ℝ) ^ 2| ≤ 3 * (R : ℝ) * (1 + Real.log R) := by
    convert H using 2; unfold K; ring
  have b2 : 0 ≤ X ^ 2 - (R : ℝ) ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ r0 h1 2)
  have b3 : X ^ 2 - (R : ℝ) ^ 2 ≤ 2 * X := by
    change X < (R : ℝ) + 1 at h2
    change (R : ℝ) ≤ X at h1
    nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) + 1 - X by linarith)
        (show 0 ≤ X + R by linarith)]
  have k' := Kbounds hn
  calc
    _ ≤
        |(visible R (width n) : ℝ) - K n * (R : ℝ) ^ 2| +
          |K n * (R : ℝ) ^ 2 - K n * X ^ 2| :=
      abs_sub_le ..
    _ ≤ 3 * (R : ℝ) * (1 + Real.log R) + 2 * X := by
      apply add_le_add err
      rw [← mul_sub, abs_mul, abs_of_nonneg k'.1,
        abs_of_nonpos (by linarith : (R : ℝ) ^ 2 - X ^ 2 ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr k'.2) b2]
    _ ≤ _ := by
      change _ ≤ 5 * X * (1 + Real.log T)
      nlinarith [mul_nonneg (sub_nonneg.mpr rl) r0, mul_nonneg (sub_nonneg.mpr h1) lg,
        mul_nonneg X0 lg]

private def tops : Finset (ℕ × ℕ) :=
  {(3, 2), (4, 3), (5, 3), (5, 4)}

private lemma firstSlices {T : ℕ} (t : 32 ≤ T) :
    (exps T).filter (fun e => e.1 < 6) = tops := by
  have lg : 5 ≤ Nat.log 2 T :=
    Nat.le_log_of_pow_le (by decide) (by simpa using t : 2 ^ 5 ≤ T)
  have tiny :
    (((range 6) ×ˢ (range 6)).filter
        (fun e : ℕ × ℕ => e.2 < e.1 ∧ e.1 < 2 * e.2 ∧ e.1.Coprime e.2)) =
      tops :=
    by decide +kernel
  rw [← tiny]; ext ⟨a, b⟩; simp only [exps, mem_filter, mem_product, mem_range]; omega

private lemma tailBound {T : ℕ} (t : 32 ≤ T) :
    ((∑ e ∈ (exps T).filter (fun e => ¬(e.1 < 6)), (sl T e.1 e.2).card : ℕ) : ℝ) ≤
      ((Nat.log 2 T : ℝ) + 1) ^ 2 * root T 3 := by
  let f := (exps T).filter (fun e => ¬(e.1 < 6)); have t1 : 1 ≤ T := by omega
  have each (e : ℕ × ℕ) (he : e ∈ f) : ((sl T e.1 e.2).card : ℝ) ≤ root T 3 := by
    have hm : 6 ≤ e.1 := Nat.le_of_not_gt (mem_filter.mp he).2; let R := e.1.nthRoot T
    have b : (sl T e.1 e.2).card ≤ R ^ 2 := by
      apply le_trans (card_filter_le ..)
      rw [card_product, Nat.card_Ioc, Nat.sub_zero, pow_two]
    have x :=
      (realRoot (T := T) (show 0 < e.1 by omega)).1.trans
        (rootBound t1 (by decide : 0 < 6) hm)
    have eq : root T 6 ^ 2 = root T 3 := by rw [powerRoot, root]; norm_num
    exact
      (show ((sl T e.1 e.2).card : ℝ) ≤ (R : ℝ) ^ 2 by exact_mod_cast b).trans
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) x 2).trans_eq eq)
  have b : f.card ≤ (Nat.log 2 T + 1) ^ 2 := by
    apply le_trans (card_filter_le ..)
    apply le_trans (card_filter_le ..); rw [card_product, card_range, pow_two]
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ f, root T 3 := sum_le_sum each
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact
        mul_le_mul_of_nonneg_right (by exact_mod_cast b)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private noncomputable abbrev mainTerm (T : ℕ) : ℝ :=
  K 2 * (T : ℝ) ^ ((2 : ℝ) / 3) + K 3 * (T : ℝ) ^ ((1 : ℝ) / 2) +
    (K 3 + K 4) * (T : ℝ) ^ ((2 : ℝ) / 5)

private noncomputable abbrev predicted (T : ℕ) (e : ℕ × ℕ) : ℝ :=
  K e.2 * (T : ℝ) ^ ((2 : ℝ) / e.1)

private lemma asymp (T : ℕ) (ht : 32 ≤ T) :
    |((points T).card : ℝ) - mainTerm T| ≤ 50 * root T 3 * (Real.log T) ^ 2 := by
  let rem := (exps T).filter (fun e => ¬(e.1 < 6)); let W := root T 3; let L := Real.log T
  have w0 : 0 ≤ W := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have t1 : 1 ≤ T := by omega
  have logT : 1 ≤ L := by
    have h : Real.log (2 ^ 5 : ℝ) ≤ Real.log T :=
      Real.log_le_log (by positivity) (by norm_num; exact_mod_cast ht)
    rw [Real.log_pow] at h; norm_num1 at h; dsimp only [L]; nlinarith [Real.log_two_gt_d9]
  have hlog : ((Nat.log 2 T : ℕ) : ℝ) ≤ 2 * L := by
    have h := Nat.pow_log_le_self 2 (by omega : T ≠ 0)
    have u :=
      Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.log 2 T))
        (show (2 : ℝ) ^ Nat.log 2 T ≤ T by exact_mod_cast h)
    rw [Real.log_pow] at u; dsimp only [L]
    nlinarith [Real.log_two_gt_d9,
      mul_nonneg (Nat.cast_nonneg (Nat.log 2 T) : 0 ≤ ((Nat.log 2 T : ℕ) : ℝ))
        (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  have count :
    (points T).card =
      (∑ e ∈ tops, (sl T e.1 e.2).card) + ∑ e ∈ rem, (sl T e.1 e.2).card :=
    by rw [formulaCount, ← firstSlices ht]; symm; exact sum_filter_add_sum_filter_not ..
  have main : ∑ e ∈ tops, predicted T e = mainTerm T := by
    simp [tops, predicted, mainTerm]; norm_num; ring
  have err :
    |∑ e ∈ tops, (((sl T e.1 e.2).card : ℝ) - predicted T e)| ≤ 20 * W * (1 + L) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ ∈ tops, 5 * W * (1 + L) :=
        sum_le_sum fun e he =>
          by
          have info : 3 ≤ e.1 ∧ 0 < e.2 := by
            simp only [tops, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl <;> decide
          apply (sliceApprox t1 (by omega : 0 < e.1) info.2).trans
          change _ ≤ 5 * root T 3 * (1 + Real.log T); gcongr
          exact rootBound t1 (by decide) info.1
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, show tops.card = 4 by decide]
        push_cast; ring
  have tail := tailBound ht
  change (↑(∑ e ∈ rem, (sl T e.1 e.2).card) : ℝ) ≤ _ * W at tail
  have bound : (((Nat.log 2 T) : ℝ) + 1) ^ 2 ≤ 9 * L ^ 2 := by
    have h : (0 : ℝ) ≤ Nat.log 2 T := Nat.cast_nonneg _
    nlinarith [mul_self_le_mul_self (show 0 ≤ ((Nat.log 2 T) : ℝ) + 1 by positivity)
        (show ((Nat.log 2 T) : ℝ) + 1 ≤ 3 * L by linarith)]
  rw [count, Nat.cast_add, Nat.cast_sum, ← main, add_sub_right_comm, ← sum_sub_distrib]
  apply (abs_add_le ..).trans
  have absTail :
    |((∑ e ∈ rem, (sl T e.1 e.2).card : ℕ) : ℝ)| =
      ((∑ e ∈ rem, (sl T e.1 e.2).card : ℕ) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [absTail]; change _ ≤ 50 * W * L ^ 2
  have tle := tail.trans (mul_le_mul_of_nonneg_right bound w0)
  have h : 1 + L ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h w0]

private def rowCount (R n : ℕ) : ℕ :=
  ∑ u ∈ range (R + 1), u.count (fun v => 0 < v ∧ u.Coprime v ∧ u ^ n ≤ 2 * v ^ n)

private lemma sliceRows (T m n : ℕ) : (sl T m n).card = rowCount (m.nthRoot T) n := by
  let R := m.nthRoot T; unfold sl; rw [card_eq_sum_ones, sum_filter, sum_product]
  unfold rowCount; have r : range (R + 1) = insert 0 (Ioc 0 R) := by ext; simp
  rw [r, sum_insert (by simp)]; simp only [Nat.count_zero, zero_add]; apply sum_congr rfl
  intro u hu; rw [sum_boole, Nat.count_eq_card_filter_range]
  change ((Ioc 0 R).filter _).card = ((range u).filter _).card; congr 1; ext v
  simp only [mem_filter, mem_Ioc, mem_range]; have ub := (mem_Ioc.mp hu).2; omega

private lemma million (m n : ℕ) (he : (m, n) ∈ exps 1000000) :
    (sl 1000000 m n).card =
      (if (m, n) = (3, 2) then 891
      else
        if (m, n) = (4, 3) then 61
        else
          if (m, n) = (5, 3) then 14
          else
            if (m, n) = (5, 4) then 11
            else if (m, n) = (6, 5) then 3 else if (m, n) = (7, 4) then 1 else 0) := by
  rw [sliceRows]
  have table :
    ∀ e ∈ exps 1000000,
      rowCount (e.1.nthRoot 1000000) e.2 =
        (if e = (3, 2) then 891
        else
          if e = (4, 3) then 61
          else
            if e = (5, 3) then 14
            else
              if e = (5, 4) then 11
              else if e = (6, 5) then 3 else if e = (7, 4) then 1 else 0) :=
    by decide +kernel
  exact table _ he

private noncomputable def realMain (t : ℝ) : ℝ :=
  K 2 * t ^ ((2 : ℝ) / 3) + K 3 * t ^ ((1 : ℝ) / 2) + (K 3 + K 4) * t ^ ((2 : ℝ) / 5)

private lemma increment {x y a : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (ha : 0 ≤ a) (hu : a ≤ 1) :
    0 ≤ y ^ a - x ^ a ∧ y ^ a - x ^ a ≤ y - x := by
  have h : 0 < x := zero_lt_one.trans_le hx; have yp : 0 < y := h.trans_le hy; constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow h.le hy ha)
  · have a1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div h).mpr hy) hu
    rw [Real.div_rpow yp.le h.le, Real.rpow_one,
      div_le_div_iff₀ (Real.rpow_pos_of_pos h _) h] at a1
    have b := Real.rpow_le_rpow_of_exponent_le hx hu; rw [Real.rpow_one] at b
    apply (le_of_mul_le_mul_right _ h)
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr b)]

private lemma realErr {t : ℝ} (ht : 32 ≤ t) :
    |((points ⌊t⌋₊).card : ℝ) - realMain t| ≤ 54 * t ^ ((3 : ℝ)⁻¹) * (Real.log t) ^ 2 := by
  let N := ⌊t⌋₊; have hn : 32 ≤ N := Nat.le_floor ht
  have N1 : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have ny : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have delta : t - (N : ℝ) ≤ 1 := by have h := Nat.lt_floor_add_one t; dsimp [N]; linarith
  have a := increment N1 ny (a := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  have b := increment N1 ny (a := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have c := increment N1 ny (a := (2 : ℝ) / 5) (by norm_num) (by norm_num)
  have bd {k j : ℝ} (h : 0 ≤ k ∧ k ≤ 1) (u : 0 ≤ j ∧ j ≤ t - (N : ℝ)) :
    0 ≤ k * j ∧ k * j ≤ 1 :=
    ⟨mul_nonneg h.1 u.1, by simpa using mul_le_mul h.2 (u.2.trans delta) u.1 zero_le_one⟩
  have b1 := bd (Kbounds (by decide : 0 < 2)) a
  have b2 := bd (Kbounds (by decide : 0 < 3)) b
  have b3 := bd (Kbounds (by decide : 0 < 3)) c
  have b4 := bd (Kbounds (by decide : 0 < 4)) c
  have main : |mainTerm N - realMain t| ≤ 4 := by
    unfold mainTerm realMain; rw [abs_le]
    constructor <;> linarith
  have lg : 1 ≤ Real.log t := by
    have v : Real.log ((2 : ℝ) ^ 5) ≤ Real.log t :=
      Real.log_le_log (by positivity) (by norm_num; exact ht)
    rw [Real.log_pow] at v; norm_num1 at v; linarith [Real.log_two_gt_d9]
  have l1 : 0 ≤ Real.log N := Real.log_nonneg N1
  have l2 := Real.log_le_log (zero_lt_one.trans_le N1) ny
  have r0 : 0 ≤ root N 3 := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have r1 : root N 3 ≤ t ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) ny (by norm_num)
  have r2 : 1 ≤ t ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow (by linarith) (by norm_num)
  have lg2 : 1 ≤ (Real.log t) ^ 2 := by nlinarith [sq_nonneg (Real.log t - 1)]
  have z := mul_le_mul r1 (pow_le_pow_left₀ l1 l2 2) (sq_nonneg _) (zero_le_one.trans r2)
  have z' : 1 ≤ t ^ ((3 : ℝ)⁻¹) * (Real.log t) ^ 2 := by
    simpa using mul_le_mul r2 lg2 zero_le_one (zero_le_one.trans r2)
  exact (abs_sub_le _ (mainTerm N) _).trans (by nlinarith [asymp N hn])

private lemma totalMillion : (points 1000000).card = 981 := by
  rw [formulaCount]
  calc
    _ =
        ∑ e ∈ exps 1000000,
          (if e = (3, 2) then 891
          else
            if e = (4, 3) then 61
            else
              if e = (5, 3) then 14
              else
                if e = (5, 4) then 11
                else if e = (6, 5) then 3 else if e = (7, 4) then 1 else 0) :=
      sum_congr rfl fun e he => million _ _ he
    _ = _ := by decide +kernel

/--
**Secondary height terms for rational points on $z=x^y$.** For a reduced rational number
$r=c/d$ with $d>0$ put $H(r)=\max(|c|,d)$. Let $N(T)$ count rational points $(x,y,z)$
satisfying $1<x\le2$, $1<y<2$, $z=x^y$ and $\max(H(x),H(y),H(z))\le T$. Write $y=m/n$ in
lowest terms. On the plane curve $z^n=x^m$, the points in this count are precisely
$$x=(u/v)^n,\qquad z=(u/v)^m,\qquad 1\le v<u,\quad \gcd(u,v)=1,\quad u^n\le2v^n,\quad u^m\le T.$$
Summing over $n<m<2n$ with $\gcd(m,n)=1$ counts every point once. For
$K_j=3(1-2^{-1/j})/\pi^2$ and every real $T\ge32$,
$$\Big|N(T)-\big(K_2T^{2/3}+K_3T^{1/2}+(K_3+K_4)T^{2/5}\big)\Big|\le 54\,T^{1/3}(\log T)^2,$$
so $N(T)=K_2T^{2/3}+K_3T^{1/2}+(K_3+K_4)T^{2/5}+O\big(T^{1/3}(\log T)^2\big)$ as $T\to\infty$.
The four slices responsible for these terms have exponents $3/2,4/3,5/3,5/4$. At $T=10^6$
the exact count is $981$: those slices contribute $891,61,14,11$, and the slices $6/5,7/4$
contribute $3,1$.

Source: Jonathan Pila, [Point-counting and applications](https://swc-math.github.io/aws/2023/2023PilaNotes.pdf#page=2), Lecture 1, Definition 1.1, p. 1, and the power-surface example on p. 2, between Definition 1.5 and Theorem 1.6. The height expansion and exact counts are derived here.
-/
public theorem secondary_height_terms_on_the_rational_power_surface :
    let H (x : ℚ) : ℕ := max x.num.natAbs x.den
    let F (u v : ℕ) : ℚ := (u : ℚ) / v
    let K' (n : ℕ) : ℝ := 3 * (1 - (2 : ℝ) ^ (-((n : ℝ)⁻¹))) / Real.pi ^ 2
    ∃ S : ℝ → Finset (ℚ × ℚ × ℚ),
      (∀ t : ℝ,
          0 ≤ t →
            ∀ x y z : ℚ,
              (x, y, z) ∈ S t ↔
                1 < x ∧
                  x ≤ 2 ∧
                    1 < y ∧
                      y < 2 ∧
                        (z : ℝ) = (x : ℝ) ^ (y : ℝ) ∧
                          ((max (H x) (max (H y) (H z)) : ℕ) : ℝ) ≤ t) ∧
        (∀ t : ℝ,
            0 ≤ t →
              ∀ x y z : ℚ,
                (x, y, z) ∈ S t ↔
                  ∃ m n u v : ℕ,
                    n < m ∧
                      m < 2 * n ∧
                        m.Coprime n ∧
                          0 < v ∧
                            v < u ∧
                              u.Coprime v ∧
                                u ^ n ≤ 2 * v ^ n ∧
                                  (u ^ m : ℕ) ≤ ⌊t⌋₊ ∧
                                    x = F u v ^ n ∧ y = F m n ∧ z = F u v ^ m) ∧
          (∀ t : ℝ,
              32 ≤ t →
                |((S t).card : ℝ) -
                      (K' 2 * t ^ ((2 : ℝ) / 3) + K' 3 * t ^ ((1 : ℝ) / 2) +
                        (K' 3 + K' 4) * t ^ ((2 : ℝ) / 5))| ≤
                  54 * t ^ ((3 : ℝ)⁻¹) * (Real.log t) ^ 2) ∧
            (S 1000000).card = 981 ∧
              (∀ m n : ℕ,
                n < m →
                  m < 2 * n →
                    m.Coprime n →
                      ((S 1000000).filter (fun w => w.2.1 = F m n)).card =
                        (if (m, n) = (3, 2) then 891
                        else
                          if (m, n) = (4, 3) then 61
                          else
                            if (m, n) = (5, 3) then 14
                            else
                              if (m, n) = (5, 4) then 11
                              else
                                if (m, n) = (6, 5) then 3
                                else if (m, n) = (7, 4) then 1 else 0)) := by
  intro H F K'
  have k (n : ℕ) : K' n = K n := by
    dsimp [K', K, width]
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  refine ⟨fun t => points ⌊t⌋₊, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x y z; rw [← Nat.le_floor_iff ht]
    change (x, y, z) ∈ points ⌊t⌋₊ ↔ cond ⌊t⌋₊ (x, y, z); constructor
    · intro hw; obtain ⟨w, h, e⟩ := mem_image.mp hw; exact e ▸ condPoint h
    · exact allPoints
  · intro t _ x y z; constructor
    · intro hw; obtain ⟨⟨⟨m, n⟩, u, v⟩, h, e⟩ := mem_image.mp hw
      obtain ⟨l, t, c, hv, lt, co, p, cut⟩ := good.mp h
      exact
        ⟨m, n, u, v, l, t, c, hv, lt, co, p, cut, (congrArg Prod.fst e).symm,
          (congrArg (fun a : ℚ × ℚ × ℚ => a.2.1) e).symm,
          (congrArg (fun a : ℚ × ℚ × ℚ => a.2.2) e).symm⟩
    · rintro ⟨m, n, u, v, l, t, c, hv, lt, co, p, cut, rfl, rfl, rfl⟩
      exact mem_image.mpr ⟨⟨(m, n), (u, v)⟩, good.mpr ⟨l, t, c, hv, lt, co, p, cut⟩, rfl⟩
  · intro t ht; simp only [k]; exact realErr ht
  · norm_num only [Nat.floor_ofNat]; exact totalMillion
  · intro m n l t co; norm_num only [Nat.floor_ofNat]; let T := 1000000
    have hn : 0 < n := by omega
    have iffEq (w : Param) (hw : w ∈ params T) : (mkPt w).2.1 = F m n ↔ w.1 = (m, n) := by
      obtain ⟨⟨a, b⟩, u, v⟩ := w; obtain ⟨ha, hb, ab, _⟩ := good.mp hw
      obtain ⟨aa, bb⟩ := fract (by omega : 0 < b) ab; obtain ⟨mm, nn⟩ := fract hn co
      change frac a b = frac m n ↔ (a, b) = (m, n); constructor
      · intro e; rw [e, mm] at aa; rw [e, nn] at bb; exact Prod.ext aa.symm bb.symm
      · rintro e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    have img :
      ((points T).filter fun w => w.2.1 = F m n) =
        ((params T).filter fun w => w.1 = (m, n)).image mkPt := by
      ext x; simp only [points, mem_filter, mem_image]; constructor
      · rintro ⟨⟨w, h, rfl⟩, e⟩; exact ⟨w, ⟨h, (iffEq w h).mp e⟩, rfl⟩
      · rintro ⟨w, ⟨h, e⟩, rfl⟩; exact ⟨⟨w, h, rfl⟩, (iffEq w h).mpr e⟩
    rw [img, card_image_of_injOn ((paramInj T).mono (filter_subset ..))]
    by_cases he : (m, n) ∈ exps T
    · rw [← million m n he]; apply card_bij (fun (w : Param) _ => w.2)
      · rintro ⟨e, w⟩ h; obtain ⟨g, rfl⟩ := mem_filter.mp h; exact (mem_sigma.mp g).2
      · rintro ⟨e, v⟩ h ⟨e', w⟩ g eq; obtain ⟨_, rfl⟩ := mem_filter.mp h
        obtain ⟨_, rfl⟩ := mem_filter.mp g; change v = w at eq; subst w; rfl
      · intro w h; exact ⟨⟨(m, n), w⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨he, h⟩, rfl⟩, rfl⟩
    · have empty : ((params T).filter fun w => w.1 = (m, n)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro w h
        obtain ⟨hw, e⟩ := mem_filter.mp h; exact he (e ▸ (mem_sigma.mp hw).1)
      rw [empty, card_empty]
      split_ifs <;>
        first
        | rfl
        | (exfalso; apply he; rename_i H; rw [H]; decide +kernel)


end RationalPowerHeightCounts
