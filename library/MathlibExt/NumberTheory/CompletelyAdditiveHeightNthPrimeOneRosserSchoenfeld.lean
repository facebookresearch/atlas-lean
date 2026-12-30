/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CompletelyAdditiveHeight
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.RectilinearCycle
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.PrimeCounting.AxlerEffectivePrimeEstimates
import MathlibExt.NumberTheory.PrimeCounting.NormalizedThetaError
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# Rosser–Schoenfeld bounds for the one-based prime sequence

`MetaMathlibExt.nthPrimeOne_rosser_schoenfeld` gives eventual upper and lower bounds for
the one-based prime sequence using the first two logarithmic terms. The proof shifts a Gaussian
integral into the classical zero-free region to bound the error in Chebyshev's theta function,
then obtains and inverts a two-term estimate for the prime-counting function.

## References

* Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
  and Inverse Growth*, INTEGERS 26 (2026), Article A116, Lemma 1.
-/

namespace MetaMathlibExt

open Filter MeasureTheory Real Set
open scoped Topology

private lemma hasDerivAt_div_log_sq {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ t / log t ^ 2) (1 / log x ^ 2 - 2 / log x ^ 3) x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := (hasDerivAt_id x).div ((hasDerivAt_log hx₀.ne').pow 2) (pow_ne_zero _ hl.ne')
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    norm_num
    field_simp

private lemma hasDerivAt_div_log_cube {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ t / log t ^ 3) (1 / log x ^ 3 - 3 / log x ^ 4) x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hl := log_pos hx
  have h := (hasDerivAt_id x).div ((hasDerivAt_log hx₀.ne').pow 3) (pow_ne_zero _ hl.ne')
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    norm_num
    field_simp

private lemma primeCounting_two_terms
    (htheta : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ C * x / log x ^ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (x / log x + x / log x ^ 2)| ≤
        D * x / log x ^ 3 := by
  obtain ⟨C, hC, hθ⟩ := htheta
  obtain ⟨b, hb⟩ := eventually_atTop.mp hθ
  let a := max b (exp 6)
  have ha : 1 < a := (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 6)).trans_le (le_max_right _ _)
  have hal : 6 ≤ log a := by simpa using log_le_log (exp_pos 6) (le_max_right b (exp 6))
  let d := (Nat.primeCounting ⌊a⌋₊ : ℝ) - Chebyshev.theta a / log a - a / log a ^ 2
  have ht : Tendsto (fun x : ℝ ↦ x / log x ^ 3) atTop atTop := by
    have h := (tendsto_mul_exp_add_div_pow_atTop 1 0 3 (by norm_num)).comp tendsto_log_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [exp_log hx]
  refine ⟨8 + 4 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop a, ht.eventually_ge_atTop |d|] with x hx hd
  have hlog (t : ℝ) (ht : t ∈ Icc a x) : 6 ≤ log t :=
    hal.trans (log_le_log (zero_lt_one.trans ha) ht.1)
  have hx₁ := ha.trans_le hx
  have hlogx := log_pos hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have hπ := primeCounting_mem_Icc_auxJ 2 (by decide) (C + 1) a (by positivity) ha
    (fun t ht ↦ by
      have ht₁ := ha.trans_le ht
      have ht₀ := zero_lt_one.trans ht₁
      have hlt := log_pos ht₁
      exact (hb t ((le_max_left _ _).trans ht)).trans_lt
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) ht₀) (by positivity))) x hx
  let g (t : ℝ) := 1 / log t ^ 3
  let j (t : ℝ) := 1 / log t ^ 2
  let e (t : ℝ) := (C + 1) / log t ^ 4
  have hcont (n : ℕ) : ContinuousOn (fun t : ℝ ↦ 1 / log t ^ n) (Icc a x) :=
    continuousOn_const.div ((continuousOn_log.mono fun t (ht : t ∈ Icc a x) ↦
      (zero_lt_one.trans (ha.trans_le ht.1)).ne').pow n)
      (fun t ht ↦ pow_ne_zero _ (log_pos (ha.trans_le ht.1)).ne')
  have hg := (hcont 3).intervalIntegrable_of_Icc hx (μ := volume)
  have hj := (hcont 2).intervalIntegrable_of_Icc hx (μ := volume)
  have he : IntervalIntegrable e volume a x := by
    simpa only [e, mul_one_div] using
      ((hcont 4).intervalIntegrable_of_Icc hx (μ := volume)).const_mul (C + 1)
  have hFTC (n : ℕ) (hderiv : ∀ t ∈ Icc a x,
      HasDerivAt (fun t : ℝ ↦ t / log t ^ n)
        (1 / log t ^ n - (n : ℝ) * (1 / log t ^ (n + 1))) t) :
      (∫ t in a..x, (1 / log t ^ n - (n : ℝ) * (1 / log t ^ (n + 1)))) =
        x / log x ^ n - a / log a ^ n := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa [uIcc_of_le hx] using hderiv
    · exact ((hcont n).sub (continuousOn_const.mul (hcont (n + 1)))).intervalIntegrable_of_Icc hx
  have hmain : (∫ t in a..x, j t) =
      x / log x ^ 2 - a / log a ^ 2 + 2 * ∫ t in a..x, g t := by
    have h := hFTC 2 fun t ht ↦ by
      convert hasDerivAt_div_log_sq (ha.trans_le ht.1) using 1; norm_num; ring
    change (∫ t in a..x, j t - 2 * g t) = _ at h
    rw [intervalIntegral.integral_sub hj (hg.const_mul 2), intervalIntegral.integral_const_mul] at h
    linarith only [h]
  have htail : (∫ t in a..x, g t) ≤ 2 * (x / log x ^ 3) := by
    have h := hFTC 3 fun t ht ↦ by
      convert hasDerivAt_div_log_cube (ha.trans_le ht.1) using 1; norm_num; ring
    have hle := intervalIntegral.integral_mono_on hx (hg.const_mul (1 / 2))
      (((hcont 3).sub (continuousOn_const.mul (hcont 4))).intervalIntegrable_of_Icc hx)
      (fun t ht ↦ by
        dsimp [g]
        have hl := hlog t ht
        have hl₀ : 0 < log t := by linarith
        change (1 / 2) * (1 / log t ^ 3) ≤ 1 / log t ^ 3 - 3 * (1 / log t ^ 4)
        apply le_of_mul_le_mul_right _ (pow_pos hl₀ 4)
        calc
          _ = log t / 2 := by field_simp
          _ ≤ log t - 3 := by linarith
          _ = _ := by field_simp)
    rw [intervalIntegral.integral_const_mul] at hle
    change 1 / 2 * (∫ t in a..x, g t) ≤
      ∫ t in a..x, (1 / log t ^ 3 - 3 * (1 / log t ^ 4)) at hle
    change (∫ t in a..x, (1 / log t ^ 3 - 3 * (1 / log t ^ 4))) = _ at h
    rw [h] at hle
    linarith [show 0 ≤ a / log a ^ 3 from div_nonneg (by linarith) (by positivity)]
  have hnonneg : 0 ≤ ∫ t in a..x, g t :=
    intervalIntegral.integral_nonneg hx fun t ht ↦
      one_div_nonneg.mpr (pow_nonneg (log_pos (ha.trans_le ht.1)).le _)
  have hebound : (∫ t in a..x, e t) ≤ (C + 1) * ∫ t in a..x, g t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx he (hg.const_mul _)
    intro t ht
    dsimp [e, g]
    rw [show log t ^ 4 = log t ^ 3 * log t from pow_succ _ _, ← div_div, mul_one_div]
    exact div_le_self (div_nonneg (by positivity) (pow_nonneg (log_pos (ha.trans_le ht.1)).le _))
      (by linarith [hlog t ht])
  have hlow := hπ.1
  have hupp := hπ.2
  dsimp only at hlow hupp
  simp only [neg_div, neg_mul, ← sub_eq_add_neg] at hlow
  rw [intervalIntegral.integral_sub hj he, hmain] at hlow
  rw [intervalIntegral.integral_add hj he, hmain] at hupp
  change |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (x / log x + x / log x ^ 2)| ≤ _
  have hscale := mul_le_mul_of_nonneg_left htail (show 0 ≤ C + 1 by positivity)
  have hab := abs_le.mp hd
  have hn : 0 ≤ x / log x ^ 3 := by positivity
  norm_num only [Nat.reduceAdd] at hlow hupp
  rw [mul_div_assoc] at hlow hupp ⊢
  apply abs_le.mpr
  dsimp [d] at hab
  constructor <;>
    nlinarith only [hab.1, hab.2, hlow, hupp, hebound, htail, hnonneg, hscale, mul_nonneg hC.le hn]

private lemma prime_ratio_bounds {p k D : ℝ} (hp : 0 < p) (hk : 0 < k) (hD : 0 < D)
    (hu : max 1 (2 * D) ≤ log p)
    (h : |k - (p / log p + p / log p ^ 2)| ≤ D * p / log p ^ 3) :
    |p / k - (log p - 1)| ≤ 2 * (1 + D) / log p := by
  let u := log p
  have hu₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have hu₂ : 2 * D ≤ u := (le_max_right _ _).trans hu
  have hu₀ : 0 < u := by positivity
  let r := p / k
  have hr : 0 < r := by positivity
  let e := k * u / p - 1 - 1 / u
  have he : |e| ≤ D / u ^ 2 := by
    change |k - (p / u + p / u ^ 2)| ≤ D * p / u ^ 3 at h
    have eq : e = (k - (p / u + p / u ^ 2)) * (u / p) := by
      dsimp [e]
      field_simp
      ring
    rw [eq, abs_mul, abs_of_nonneg (show 0 ≤ u / p by positivity)]
    calc
      _ ≤ (D * p / u ^ 3) * (u / p) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = D / u ^ 2 := by field_simp
  have hhalf : D / u ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hu₂, mul_le_mul_of_nonneg_right hu₁ hu₀.le]
  have her : r * (1 + 1 / u + e) = u := by
    dsimp [r, e]
    field_simp
    ring
  have hr₂ : r ≤ 2 * u := by
    have he₀ := (abs_le.mp (he.trans hhalf)).1
    have hq : 1 / 2 ≤ 1 + 1 / u + e := by linarith [show 0 ≤ 1 / u by positivity]
    nlinarith only [her, mul_le_mul_of_nonneg_left hq hr.le]
  have hrec : r - (u - 1) = r / u ^ 2 - (1 - 1 / u) * r * e := by
    calc
      _ = r - (1 - 1 / u) * (r * (1 + 1 / u + e)) := by
        rw [her]
        field_simp
      _ = _ := by field_simp; ring
  have hi : 1 / u ≤ 1 := (div_le_one₀ hu₀).mpr hu₁
  have hj : 0 ≤ 1 - 1 / u := sub_nonneg.mpr hi
  change |r - (u - 1)| ≤ _
  rw [hrec]
  calc
    _ ≤ |r / u ^ 2| + |(1 - 1 / u) * r * e| := abs_sub _ _
    _ ≤ 2 * u / u ^ 2 + 1 * (2 * u) * (D / u ^ 2) := by
      rw [abs_of_nonneg (by positivity : 0 ≤ r / u ^ 2), abs_mul, abs_mul,
        abs_of_nonneg hj, abs_of_pos hr]
      gcongr
      linarith [show 0 ≤ 1 / u by positivity]
    _ = 2 * (1 + D) / u := by field_simp

private lemma invert_prime_ratio {k p A : ℝ} (hk : 0 < k) (hkp : k ≤ p) (hA : 0 < A)
    (hL : max (4 * A + 4) 4 ≤ log k) (hLL : 2 * A + 4 ≤ log (log k))
    (hsmall : log (log k) ≤ log k / 4)
    (h : |p / k - (log p - 1)| ≤ A / log p) :
    k * (log k + log (log k) - 1) ≤ p ∧ p ≤ k * (log k + log (log k)) := by
  let r := p / k
  let L := log k
  have hp := hk.trans_le hkp
  have hL₁ : 4 ≤ L := (le_max_right _ _).trans hL
  have hLA : 4 * A + 4 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by positivity
  have hr : 0 < r := by positivity
  have hW : L ≤ log p := log_le_log hk hkp
  have hlog : log p = L + log r := by
    dsimp [L, r]
    rw [log_div hp.ne' hk.ne']
    ring
  have hA' : A / log p ≤ A / L := div_le_div_of_nonneg_left hA.le hL₀ hW
  have hquarter : A / L ≤ 1 / 4 := (div_le_iff₀ hL₀).mpr (by linarith)
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans hA')
  change -(A / L) ≤ r - (log p - 1) at hl
  change r - (log p - 1) ≤ A / L at hu
  have hr₀ : L / 2 ≤ r := by linarith
  have hloglow : log L - 1 ≤ log r := by
    have hm := log_le_log (show 0 < L / 2 by positivity) hr₀
    rw [log_div hL₀.ne' (by norm_num)] at hm
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hrA : L + 2 * A ≤ r := by linarith
  have hinv : (r / L)⁻¹ ≤ (L + 2 * A)⁻¹ * L := by
    rw [inv_div, mul_comm _ L, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hL₀.le (by positivity) hrA
  have hloglow' : log L + A / L ≤ log r := by
    have hh := one_sub_inv_le_log_of_pos (div_pos hr hL₀)
    rw [log_div hr.ne' hL₀.ne'] at hh
    have hle : A / L ≤ 1 - (L + 2 * A)⁻¹ * L := by
      have hpos : 0 < L + 2 * A := by positivity
      rw [mul_comm, ← div_eq_mul_inv, sub_div' hpos.ne']
      apply (div_le_div_iff₀ hL₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (show 2 * A ≤ L by linarith) hA.le]
    linarith
  have hrhalf : log r ≤ r / 2 := by
    have hh := log_le_sub_one_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 2))
    rw [log_div hr.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hr₂ : r ≤ 2 * L := by linarith
  have hrlog : log r ≤ log L + 1 := by
    have hh := log_le_log hr hr₂
    rw [mul_comm, log_mul hL₀.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hr₃ : r ≤ (3 / 2) * L := by linarith
  have hrlog' : log r ≤ log L + 1 / 2 := by
    have hh := log_le_log hr hr₃
    rw [mul_comm, log_mul hL₀.ne' (by norm_num)] at hh
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ) / 2)]
  constructor
  · rw [mul_comm, ← le_div_iff₀ hk]
    change L + log L - 1 ≤ r
    linarith
  · rw [mul_comm k, ← div_le_iff₀ hk]
    change r ≤ L + log L
    linarith

private lemma rosser_schoenfeld_of_theta
    (htheta : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ C * x / log x ^ 2) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (k : ℝ) * (log k + log (log k) - 1) ≤ nthPrimeOne k ∧
        (nthPrimeOne k : ℝ) ≤ k * (log k + log (log k)) := by
  obtain ⟨D, hD, hπ⟩ := primeCounting_two_terms htheta
  let A := 2 * (1 + D)
  have hA : 0 < A := by positivity
  have hle : ∀ k : ℕ, 6 ≤ k → (k : ℝ) ≤ nthPrimeOne k := by
    intro k hk
    exact_mod_cast (by have := two_mul_lt_nthPrimeOne hk; omega : k ≤ nthPrimeOne k)
  have hp : Tendsto (fun k : ℕ ↦ (nthPrimeOne k : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop 6).mono hle) tendsto_natCast_atTop_atTop
  have hklog : Tendsto (fun k : ℕ ↦ log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) * (log k + log (log k) - 1) ≤ nthPrimeOne k ∧
        (nthPrimeOne k : ℝ) ≤ k * (log k + log (log k)) := by
    filter_upwards [hp.eventually hπ,
      (tendsto_log_atTop.comp hp).eventually_ge_atTop (max 1 (2 * D)),
      hklog.eventually_ge_atTop (max (4 * A + 4) 4),
      (tendsto_log_atTop.comp hklog).eventually_ge_atTop (2 * A + 4),
      hklog.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop (6 : ℕ)] with k hcount hlog hL hLL hsmall hk
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hcount' : Nat.primeCounting (nthPrimeOne k) = k := by
      change Nat.primeCounting (Nat.nth Nat.Prime (k - 1)) = k
      rw [Nat.primeCounting, Nat.primeCounting',
        Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
      omega
    simp only [Nat.floor_natCast, hcount'] at hcount
    have hsmall' : log (log k) ≤ log k / 4 := by
      change ‖log (log k)‖ ≤ (1 / 4) * ‖(log k : ℝ)‖ at hsmall
      have hL' : (4 : ℝ) ≤ log k := (le_max_right _ _).trans hL
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ log k)] at hsmall
      linarith only [hsmall, le_abs_self (log (log k))]
    have hk' := hle k hk
    exact invert_prime_ratio hk₀ hk' hA hL hLL hsmall'
      (prime_ratio_bounds (hk₀.trans_le hk') hk₀ hD hlog hcount)
  exact eventually_atTop.mp hev

open Complex Metric Chebyshev Nat.Primes in
private lemma norm_logDeriv_le_in_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c z : ℂ} {d M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hz : ‖z - c‖ ≤ 3 * d)
    (hnz : ∀ w ∈ ball 0 (4 * d), f (c + w) ≠ 0)
    (hb : ∀ w ∈ ball 0 (4 * d), ‖f (c + w)‖ ≤ Real.exp M * ‖f c‖) :
    ‖deriv f z / f z‖ ≤ 56 * M / d := by
  let g := fun w : ℂ ↦ f (c + w)
  have hg (w : ℂ) : HasDerivAt g (deriv f (c + w)) w := by
    exact HasDerivAt.comp_const_add c w (hf (c + w)).hasDerivAt
  let U := ball (0 : ℂ) (4 * d)
  have hzero : (0 : ℂ) ∈ U := mem_ball_self (by positivity)
  have hq : DifferentiableOn ℂ (fun w ↦ deriv f (c + w) / g w) U :=
    (hf.deriv.comp ((differentiable_const c).add differentiable_id)).differentiableOn.div
      (fun w _ ↦ (hg w).differentiableAt.differentiableWithinAt) hnz
  obtain ⟨P, hP⟩ := hq.isExactOn_ball
  let L := fun w : ℂ ↦ P w - P 0
  have hL (w : ℂ) (hw : w ∈ U) :
      HasDerivAt L (deriv f (c + w) / g w) w := (hP w hw).sub_const _
  have hL0 : L 0 = 0 := sub_self _
  have hconst (w : ℂ) (hw : w ∈ U) :
      g w * Complex.exp (-L w) = f c := by
    let F := fun v ↦ g v * Complex.exp (-L v)
    have hF (v : ℂ) (hv : v ∈ U) : HasDerivAt F 0 v := by
      convert (hg v).mul ((hL v hv).neg.cexp) using 1
      have hgv : g v ≠ 0 := hnz v hv
      field_simp
      ring
    have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun v hv ↦ (hF v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hF v hv).deriv) hw hzero
    simpa [F, g, hL0] using hh
  have hLre : MapsTo L U {w | w.re ≤ M} := by
    intro w hw
    have hval : g w = f c * Complex.exp (L w) := by
      have hh := hconst w hw
      rw [Complex.exp_neg, ← div_eq_mul_inv] at hh
      exact (div_eq_iff (Complex.exp_ne_zero _)).mp hh
    have hc : 0 < ‖f c‖ := norm_pos_iff.mpr (by simpa using hnz 0 hzero)
    have hg' : ‖g w‖ ≤ Real.exp M * ‖f c‖ := hb w hw
    rw [hval, norm_mul, Complex.norm_exp, mul_comm (Real.exp M)] at hg'
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left hg' hc)
  let v := z - c
  have hv : ‖v‖ ≤ 3 * d := hz
  have hnear : closedBall v (d / 2) ⊆ U := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    apply mem_ball_zero_iff.mpr
    linarith [norm_le_norm_sub_add w v]
  have hdiff : DifferentiableOn ℂ L U :=
    fun w hw ↦ (hL w hw).differentiableAt.differentiableWithinAt
  have hcl : DiffContOnCl ℂ L (ball v (d / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hdiff.mono hnear
  have hnorm : ∀ w ∈ sphere v (d / 2), ‖L w‖ ≤ 14 * M := by
    intro w hw
    have hwU := hnear (sphere_subset_closedBall hw)
    have hh := Complex.borelCaratheodory_zero hM hdiff hLre (by positivity) hwU hL0
    have hw' : ‖w‖ ≤ 7 * d / 2 := by
      rw [mem_sphere, dist_eq_norm] at hw
      linarith [norm_le_norm_sub_add w v]
    have hh' : 2 * M * ‖w‖ / (4 * d - ‖w‖) ≤ 14 * M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hw' hM.le]
    exact hh.trans hh'
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hcl hnorm
  have hvU := hnear (mem_closedBall_self (by positivity))
  rw [(hL v hvU).deriv] at hcauchy
  have heq : c + v = z := by dsimp [v]; ring
  dsimp only [g] at hcauchy
  rw [heq] at hcauchy
  exact hcauchy.trans (by
    rw [div_div_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le)

private lemma zeta₁_product {w : ℂ} (hw : w ≠ 1) :
    riemannZeta₁ w = (w - 1) * riemannZeta w := by
  rw [riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]

open Complex in
private lemma zeta₁_norm_le {w : ℂ} {R : ℝ} (hR : 4 ≤ R)
    (h₁ : 1 / 2 ≤ w.re) (h₂ : w.re ≤ 2) (hi : |w.im| ≤ R + 1) :
    ‖riemannZeta₁ w‖ ≤ 20 * R ^ 2 := by
  by_cases hw : w = 1
  · simpa [hw] using (show (1 : ℝ) ≤ 20 * R ^ 2 by nlinarith)
  have hre : 0 < w.re := by linarith
  have hnorm : ‖w‖ ≤ R + 3 :=
    (norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_pos hre]; linarith)
  have hsub : ‖w - 1‖ ≤ R + 4 := by
    have hh := norm_sub_le w (1 : ℂ)
    rw [norm_one] at hh
    linarith
  have hdiv : ‖w‖ / w.re ≤ 2 * (R + 3) := by
    apply (div_le_iff₀ hre).mpr
    nlinarith only [hnorm, mul_le_mul_of_nonneg_right h₁ (show 0 ≤ R + 3 by linarith)]
  rw [zeta₁_product hw, norm_mul]
  calc
    _ ≤ ‖w - 1‖ * (1 / ‖w - 1‖ + 1 + ‖w‖ / w.re) :=
      mul_le_mul_of_nonneg_left (norm_riemannZeta_le_of_re_pos hre hw) (norm_nonneg _)
    _ = 1 + ‖w - 1‖ * (1 + ‖w‖ / w.re) := by
      field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)]
      ring
    _ ≤ 1 + (R + 4) * (1 + 2 * (R + 3)) := by gcongr
    _ ≤ _ := by nlinarith

open Complex Nat.Primes in
private lemma zeta₁_inv_norm_le :
    ∃ m : ℕ, ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → |w.im| ≤ R →
      ‖(riemannZeta₁ w)⁻¹‖ ≤ R ^ m := by
  obtain ⟨C, A, hC, hA, hζ⟩ := exists_norm_inv_riemannZeta_le_rpow 2
  obtain ⟨m, hm⟩ := exists_nat_ge (A + 1)
  let K := Icc (1 : ℝ) 2 ×ℂ Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀
      fun w hw ↦ riemannZeta₁_ne_zero_of_one_le_re hw.1.1)
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop C, eventually_ge_atTop B]
    with R hR hRC hRB w hw₁ hw₂ hwi
  have hR₀ : 0 < R := by linarith
  have hp : R ^ (A + 1) ≤ R ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm
  have hpower : R ≤ R ^ (A + 1) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R) (show 1 ≤ A + 1 by linarith))
  rcases le_total |w.im| 2 with hi | hi
  · exact (hB w ⟨⟨hw₁, hw₂⟩, abs_le.mp hi⟩).trans (hRB.trans (hpower.trans hp))
  have hw : w ≠ 1 := by
    intro h
    norm_num [h] at hi
  have hdist : 1 ≤ ‖w - 1‖ := by
    have h := Complex.abs_im_le_norm (w - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith
  rw [zeta₁_product hw, mul_inv_rev, norm_mul, norm_inv (w - 1)]
  calc
    _ ≤ C * |w.im| ^ A * 1 :=
      mul_le_mul (hζ w hw₁ hw₂ hi) (inv_le_one_of_one_le₀ hdist)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ ≤ R ^ (A + 1) := by
      rw [mul_one, Real.rpow_add hR₀, Real.rpow_one, mul_comm (R ^ A)]
      exact mul_le_mul hRC (Real.rpow_le_rpow (abs_nonneg _) hwi hA) (by positivity) hR₀.le
    _ ≤ _ := hp

open Complex Metric Chebyshev Nat.Primes
  MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted in
private lemma thetaContinuation_polynomial_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n : ℕ, ∀ᶠ R : ℝ in atTop, ∀ d : ℝ,
      0 < d → d ≤ 1 / 16 → 4 * d * Real.log (R + 3) ≤ c →
      ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R →
        AnalyticAt ℂ normalizedThetaErrorContinuation z ∧
          ‖normalizedThetaErrorContinuation z‖ ≤ C * R ^ n / d := by
  obtain ⟨c, hc, hζ⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  obtain ⟨m, hm⟩ := zeta₁_inv_norm_le
  obtain ⟨B, hB⟩ := logDirichletCorrection_bounded (σ := 3 / 4) (by norm_num)
  refine ⟨c, 3000 + 2 * |B|, hc, by positivity, m + 2, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (4 : ℝ)]
    with R hmi hR d hd hd' hwidth z hz hi
  let v : ℂ := z + 1
  let u : ℂ := (1 + 2 * d : ℝ) + (z.im : ℂ) * Complex.I
  have hu₁ : 1 ≤ u.re := by simp [u]; linarith
  have hu₂ : u.re ≤ 2 := by simp [u]; linarith
  have hui : u.im = z.im := by simp [u]
  have hvr : 3 / 4 ≤ v.re := by simp [v]; linarith [(abs_le.mp hz).1]
  have hgeom (w : ℂ) (hw : w ∈ ball (0 : ℂ) (4 * d)) :
      1 - 2 * d < (u + w).re ∧ (u + w).re ≤ 2 ∧ |(u + w).im| ≤ R + 1 := by
    have hw' := mem_ball_zero_iff.mp hw
    have hrw := abs_le.mp (Complex.abs_re_le_norm w)
    refine ⟨?_, ?_, ?_⟩
    · simp [u]; linarith
    · simp [u]; linarith
    · rw [Complex.add_im, hui]
      linarith [abs_add_le z.im w.im, Complex.abs_im_le_norm w]
  have hnonzero {w : ℂ} (hw : 1 - 2 * d < w.re) (hiw : |w.im| ≤ R + 1) :
      riemannZeta₁ w ≠ 0 := by
    by_cases hw₁ : w = 1
    · simp [hw₁]
    have hlog : 0 < Real.log (2 + |w.im|) := log_pos (by linarith [abs_nonneg w.im])
    have hh := log_le_log (by linarith [abs_nonneg w.im] : 0 < 2 + |w.im|)
      (show 2 + |w.im| ≤ R + 3 by linarith)
    have hlt : 2 * d ≤ c / Real.log (2 + |w.im|) := by
      rw [le_div_iff₀ hlog]
      nlinarith only [hwidth, mul_le_mul_of_nonneg_left hh hd.le, mul_nonneg hd.le hlog.le]
    rw [zeta₁_product hw₁]
    exact mul_ne_zero (sub_ne_zero.mpr hw₁) (hζ w hw₁ (by linarith))
  have hvnz : riemannZeta₁ v ≠ 0 := by
    apply hnonzero
    · simp [v]; linarith [(abs_le.mp hz).1]
    · simpa [v] using hi.trans (le_add_of_nonneg_right zero_le_one)
  have huv : ‖v - u‖ ≤ 3 * d := by
    have heq : v - u = ((z.re - 2 * d : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [v, u]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩
  have hRpow : 1 ≤ R ^ (m + 2) := one_le_pow₀ (by linarith)
  have hnum : ‖deriv riemannZeta₁ v / riemannZeta₁ v‖ ≤ 1120 * R ^ (m + 2) / d := by
    convert norm_logDeriv_le_in_ball differentiable_riemannZeta₁ hd
      (by positivity : 0 < 20 * R ^ (m + 2)) huv
      (fun w hw ↦ hnonzero (hgeom w hw).1 (hgeom w hw).2.2) ?_ using 1
    · ring
    intro w hw
    have hgeo := hgeom w hw
    have hh := zeta₁_norm_le hR (by linarith [hgeo.1]) hgeo.2.1 hgeo.2.2
    have hbound := hmi u hu₁ hu₂ (hui ▸ hi)
    have huc : riemannZeta₁ u ≠ 0 := riemannZeta₁_ne_zero_of_one_le_re hu₁
    have hpos : 0 < ‖riemannZeta₁ u‖ := norm_pos_iff.mpr huc
    rw [norm_inv, inv_le_iff_one_le_mul₀ hpos] at hbound
    refine hh.trans ?_
    have hpow : 20 * R ^ 2 ≤ 20 * R ^ (m + 2) * ‖riemannZeta₁ u‖ := by
      rw [pow_add]
      nlinarith only [mul_le_mul_of_nonneg_right hbound (show 0 ≤ R ^ 2 by positivity)]
    exact hpow.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hpos.le)
  have hv₀ : v ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hvr; norm_num at hvr
  have hcorr := logDirichletCorrection_analyticOn v (by linarith : 1 / 2 < v.re)
  have ha : AnalyticAt ℂ riemannZeta₁ v :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ _ (mem_univ _)
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w + 1) z := analyticAt_id.add analyticAt_const
  unfold normalizedThetaErrorContinuation shiftedLogDirichletContinuation logDirichletContinuation
  constructor
  · have hf := ((ha.deriv.div ha hvnz).neg.sub hcorr).comp
      (f := fun w : ℂ ↦ w + 1) hshift
    exact (hf.sub analyticAt_const).div hshift hv₀
  have hden : (3 / 4 : ℝ) ≤ ‖v‖ := hvr.trans (Complex.re_le_norm _)
  have hden' : 0 < ‖v‖ := by linarith
  change ‖(-(deriv riemannZeta₁ v / riemannZeta₁ v) - logDirichletCorrection v - 1) / v‖ ≤ _
  rw [norm_div, div_le_iff₀ hden']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_neg]
  have hbnd := (hB v hvr).trans (le_abs_self B)
  have hs : 1 ≤ R ^ (m + 2) / d := (le_div_iff₀ hd).mpr (by linarith)
  have hs' : 0 ≤ R ^ (m + 2) / d := by positivity
  rw [mul_div_assoc] at hnum ⊢
  nlinarith only [hnum, hbnd, hs, abs_nonneg B, mul_le_mul_of_nonneg_left hden
    (show 0 ≤ (3000 + 2 * |B|) * (R ^ (m + 2) / d) by positivity),
    mul_le_mul_of_nonneg_left hs (abs_nonneg B)]

open Complex Chebyshev in
private lemma laplace_theta_norm_le {z : ℂ} (hz : 0 < z.re) :
    ‖normalizedThetaErrorContinuation z‖ ≤ (Real.log 4 + 1) / z.re := by
  have hB : 0 ≤ Real.log 4 + 1 := by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  rw [← (hasLaplace_normalizedThetaError z hz).2, laplace]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, (Real.log 4 + 1) * Real.exp (-z.re * t) := by
      apply setIntegral_mono_on (hasLaplace_normalizedThetaError z hz).1.norm
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _) measurableSet_Ioi
      intro t _
      rw [smul_eq_mul, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, mul_comm]
      simpa only [neg_mul] using
        mul_le_mul_of_nonneg_right (abs_normalizedThetaError_le t) (Real.exp_pos (-z.re * t)).le
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hz)]
      simp [div_eq_mul_inv]

open Complex in
private lemma gaussian_line_integral (a b q : ℝ) :
    (∫ y : ℝ, Complex.exp
      ((q * a : ℝ) * ((b : ℂ) + y * Complex.I) + ((b : ℂ) + y * Complex.I) ^ 2)) =
      (√Real.pi : ℂ) * (Real.exp (-(q * a) ^ 2 / 4) : ℂ) := by
  let w := q * a + 2 * b
  have hexp (y : ℝ) :
      (q * a : ℝ) * ((b : ℂ) + y * Complex.I) + ((b : ℂ) + y * Complex.I) ^ 2 =
        Complex.I * (w : ℂ) * y + (-(1 : ℂ) * (y : ℂ) ^ 2) + (q * a * b + b ^ 2 : ℝ) := by
    dsimp [w]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [hexp, Complex.exp_add, integral_mul_const]
  rw [fourierIntegral_gaussian (b := 1) (by simp)]
  have hpi : (↑Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (√Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [div_one, hpi, mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  dsimp [w]
  push_cast
  ring

open Complex Chebyshev in
private lemma theta_gaussian_identity {s c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    (∫ y : ℝ, normalizedThetaErrorContinuation ((q : ℂ) * ((c / q : ℝ) + y * I)) *
      Complex.exp ((q * s : ℝ) * ((c / q : ℝ) + y * I) + ((c / q : ℝ) + y * I) ^ 2)) =
      (√Real.pi : ℂ) *
        ((∫ t in Ioi 0, Real.exp (-(q * (s - t)) ^ 2 / 4) * normalizedThetaError t : ℝ) : ℂ) := by
  let z := fun y : ℝ ↦ ((c / q : ℝ) : ℂ) + (y : ℂ) * I
  let E := fun y t : ℝ ↦ Complex.exp ((q * (s - t) : ℝ) * z y + z y ^ 2)
  let H := fun t : ℝ ↦ (normalizedThetaError t : ℂ)
  have hz (y : ℝ) : ((q : ℂ) * z y).re = c := by
    simp [z, Complex.mul_re, mul_div_cancel₀, hq.ne']
  have hnorm (y t : ℝ) :
      ‖E y t‖ = Real.exp (c * s + (c / q) ^ 2) * Real.exp (-y ^ 2) * Real.exp (-c * t) := by
    rw [← Real.exp_add, ← Real.exp_add, Complex.norm_exp]
    congr 1
    dsimp [E, z]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      mul_one, sub_zero, zero_add, add_zero, pow_two]
    field_simp
    ring
  have hint : Integrable (fun p : ℝ × ℝ ↦ E p.1 p.2 * H p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hmeas : Measurable H := Complex.measurable_ofReal.comp measurable_normalizedThetaError
    have hh : Measurable (fun p : ℝ × ℝ ↦ E p.1 p.2) := by
      dsimp [E, z]
      fun_prop
    have hprod := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (Real.exp (c * s + (c / q) ^ 2) * (Real.log 4 + 1))).mul_prod
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)
    apply hprod.mono' (hh.mul (hmeas.comp measurable_snd)).aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖E p.1 p.2 * H p.2‖ ≤ _
    rw [norm_mul, hnorm]
    have hp : ‖H p.2‖ ≤ Real.log 4 + 1 := by simpa [H] using abs_normalizedThetaError_le p.2
    change _ ≤ Real.exp (c * s + (c / q) ^ 2) * (Real.log 4 + 1) *
      Real.exp (-1 * p.1 ^ 2) * Real.exp (-c * p.2)
    rw [neg_one_mul]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hp (show
        0 ≤ Real.exp (c * s + (c / q) ^ 2) * Real.exp (-p.1 ^ 2) * Real.exp (-c * p.2)
          by positivity)
  have hchange (y : ℝ) :
      normalizedThetaErrorContinuation ((q : ℂ) * z y) *
          Complex.exp ((q * s : ℝ) * z y + z y ^ 2) =
        ∫ t in Ioi 0, E y t * H t := by
    rw [← (hasLaplace_normalizedThetaError _ ((hz y).symm ▸ hc)).2, laplace, ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    have heq : ((q * (s - t) : ℝ) : ℂ) * z y + z y ^ 2 =
        -((q : ℂ) * z y) * t + (((q * s : ℝ) : ℂ) * z y + z y ^ 2) := by
      push_cast
      ring
    change (Complex.exp _ * H t) * _ =
      Complex.exp (((q * (s - t) : ℝ) : ℂ) * z y + z y ^ 2) * H t
    rw [heq, Complex.exp_add (-((q : ℂ) * z y) * t)]
    ring
  change (∫ y : ℝ, normalizedThetaErrorContinuation ((q : ℂ) * z y) *
    Complex.exp ((q * s : ℝ) * z y + z y ^ 2)) = _
  simp_rw [hchange]
  rw [integral_integral_swap hint]
  simp_rw [integral_mul_const, E, z, gaussian_line_integral (s - _) (c / q) q]
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ ↦ mul_assoc _ _ _

open Complex Chebyshev in
private lemma theta_gaussian_contour {c d q Y M s : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hdq : d ≤ q) (hY : 0 < Y) (hs : 0 ≤ s) (hcs : c * s ≤ 2)
    (hM : 0 ≤ M)
    (hF : ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ q * Y →
      AnalyticAt ℂ normalizedThetaErrorContinuation z ∧ ‖normalizedThetaErrorContinuation z‖ ≤ M) :
    |∫ t in Ioi 0, Real.exp (-(q * (s - t)) ^ 2 / 4) * normalizedThetaError t| ≤
      2 * Y * M * Real.exp (1 - d * s) + 4 * M * Real.exp (3 - Y ^ 2) +
        ((Real.log 4 + 1) / c * √(Real.pi / (1 / 2))) * Real.exp (3 - Y ^ 2 / 2) := by
  have hq : 0 < q := hc.trans_le (hcd.trans hdq)
  have hd : 0 < d := hc.trans_le hcd
  let a := -d / q
  let b := c / q
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hq.le
  have hay : -Y ≤ Y := by linarith
  let Φ := fun w : ℂ ↦ normalizedThetaErrorContinuation ((q : ℂ) * w) *
    Complex.exp ((q * s : ℝ) * w + w ^ 2)
  have hw (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc (-Y) Y) :
      AnalyticAt ℂ normalizedThetaErrorContinuation ((q : ℂ) * ((x : ℂ) + y * I)) ∧
        ‖normalizedThetaErrorContinuation ((q : ℂ) * ((x : ℂ) + y * I))‖ ≤ M := by
    refine hF _ ?_ ?_
    · have hcoord : ((q : ℂ) * ((x : ℂ) + y * I)).re = q * x := by simp [Complex.mul_re]
      rw [hcoord]
      have hlow : -d ≤ q * x := by
        have hh := (div_le_iff₀ hq).mp hx.1
        linarith
      have hupp : q * x ≤ d := by
        have hh := (le_div_iff₀ hq).mp hx.2
        linarith
      exact abs_le.mpr ⟨hlow, hupp⟩
    · simpa [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos hq] using
        mul_le_mul_of_nonneg_left (abs_le.mpr hy) hq.le
  have hrect := RectilinearRectangle.boundaryIntegral_eq_zero
    (RectilinearRectangle.ofBounds a b (-Y) Y) (f := Φ) (by
      intro w hw'
      have hw'' : w.re ∈ Icc a b ∧ w.im ∈ Icc (-Y) Y := by
        simpa only [RectilinearRectangle.carrier, Complex.Rectangle,
          RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
          RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im,
          uIcc_of_le hab, uIcc_of_le hay, Complex.mem_reProdIm] using hw'
      have hval : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      have hfa := (hw w.re w.im hw''.1 hw''.2).1
      rw [hval] at hfa
      have hmul : AnalyticAt ℂ (fun v : ℂ ↦ (q : ℂ) * v) w :=
        analyticAt_const.mul analyticAt_id
      have hexp : AnalyticAt ℂ (fun v : ℂ ↦ Complex.exp ((q * s : ℝ) * v + v ^ 2)) w := by
        fun_prop
      exact ((hfa.comp hmul).mul hexp).differentiableAt.differentiableWithinAt)
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
    RectilinearRectangle.ofBounds_second_im, smul_eq_mul] at hrect
  have hnorm (x y : ℝ) : ‖Φ (x + y * I)‖ =
      ‖normalizedThetaErrorContinuation ((q : ℂ) * ((x : ℂ) + y * I))‖ *
        Real.exp ((q * s) * x + x ^ 2 - y ^ 2) := by
    dsimp [Φ]
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hx₁ (x : ℝ) (hx : x ∈ Icc a b) : |x| ≤ 1 := by
    have ha : -1 ≤ a := (le_div_iff₀ hq).mpr (by linarith)
    have hb : b ≤ 1 := (div_le_one₀ hq).mpr (hcd.trans hdq)
    exact abs_le.mpr ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hx₂ (x : ℝ) (hx : x ∈ Icc a b) : q * s * x ≤ 2 := by
    have hq' : q * x ≤ c := by
      have h := (le_div_iff₀ hq).mp hx.2
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hq' hs, hcs]
  have hh (y : ℝ) (hy : |y| = Y) :
      ‖∫ x in a..b, Φ ((x : ℂ) + y * I)‖ ≤ 2 * M * Real.exp (3 - Y ^ 2) := by
    have hy' : y ∈ Icc (-Y) Y := abs_le.mp hy.le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := M * Real.exp (3 - Y ^ 2))
      (f := fun x : ℝ ↦ Φ ((x : ℂ) + y * I)) (fun x hx ↦ by
        rw [uIoc_of_le hab] at hx
        have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
        rw [hnorm]
        apply mul_le_mul (hw x y hx' hy').2 _ (Real.exp_pos _).le hM
        have hsq := mul_self_le_mul_self (abs_nonneg x) (hx₁ x hx')
        rw [← sq, sq_abs] at hsq
        apply Real.exp_le_exp.mpr
        rw [← hy, sq_abs]
        linarith [hx₂ x hx'])
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hwidth : b - a ≤ 2 := by
      dsimp [a, b]
      rw [neg_div, sub_neg_eq_add, ← add_div, div_le_iff₀ hq]
      linarith
    exact h.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hwidth
        (show 0 ≤ M * Real.exp (3 - Y ^ 2) by positivity)])
  have hv : ‖∫ y in -Y..Y, Φ ((a : ℂ) + y * I)‖ ≤ 2 * Y * M * Real.exp (1 - d * s) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -Y) (b := Y) (C := M * Real.exp (1 - d * s))
      (f := fun y : ℝ ↦ Φ ((a : ℂ) + y * I)) (fun y hy ↦ by
        rw [uIoc_of_le hay] at hy
        have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
        rw [hnorm]
        apply mul_le_mul (hw a y ha ⟨hy.1.le, hy.2⟩).2 _ (Real.exp_pos _).le hM
        have hsq := mul_self_le_mul_self (abs_nonneg a) (hx₁ a ha)
        rw [← sq, sq_abs] at hsq
        have heq : q * s * a = -d * s := by dsimp [a]; field_simp
        exact Real.exp_le_exp.mpr (by linarith [sq_nonneg y]))
    rw [abs_of_nonneg (sub_nonneg.mpr hay)] at h
    convert h using 1
    ring
  have hr : ‖∫ y in -Y..Y, Φ ((b : ℂ) + y * I)‖ ≤
      2 * Y * M * Real.exp (1 - d * s) + 4 * M * Real.exp (3 - Y ^ 2) := by
    let R := ∫ y in -Y..Y, Φ ((b : ℂ) + y * I)
    let L := ∫ y in -Y..Y, Φ ((a : ℂ) + y * I)
    let S := ∫ x in a..b, Φ ((x : ℂ) + (-Y : ℝ) * I)
    let N := ∫ x in a..b, Φ ((x : ℂ) + (Y : ℝ) * I)
    have h : I * R = I * L + N - S := by
      change S - N + I * R - I * L = 0 at hrect
      linear_combination hrect
    calc
      ‖R‖ = ‖I * R‖ := by rw [norm_mul, norm_I, one_mul]
      _ ≤ ‖L‖ + ‖N‖ + ‖S‖ := by
        rw [h]
        exact (norm_sub_le _ _).trans (by gcongr; simpa using norm_add_le (I * L) N)
      _ ≤ _ := by
        linarith only [hv, hh Y (abs_of_pos hY), hh (-Y) (by simp [hY.le])]
  have hglobal (y : ℝ) :
      ‖Φ ((b : ℂ) + y * I)‖ ≤ ((Real.log 4 + 1) / c) * Real.exp 3 * Real.exp (-y ^ 2) := by
    have hz : ((q : ℂ) * ((b : ℂ) + y * I)).re = c := by
      simp [b, Complex.mul_re]
      field_simp
    rw [hnorm, mul_assoc ((Real.log 4 + 1) / c), ← Real.exp_add]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · have ht := laplace_theta_norm_le (z := (q : ℂ) * ((b : ℂ) + (y : ℂ) * I))
        (by rw [hz]; exact hc)
      rw [hz] at ht
      exact ht
    · apply Real.exp_le_exp.mpr
      have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
      have hsq := mul_self_le_mul_self (abs_nonneg b) (hx₁ b hb)
      rw [← sq, sq_abs] at hsq
      linarith [hx₂ b hb]
  have hint : Integrable (fun y : ℝ ↦ Φ ((b : ℂ) + y * I)) := by
    have hcont : Continuous (fun y : ℝ ↦ Φ ((b : ℂ) + y * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hz : ((q : ℂ) * ((b : ℂ) + y * I)).re = c := by
        simp [b, Complex.mul_re]
        field_simp
      have h₁ := normalizedThetaErrorContinuation_analyticOn _ (hz.symm ▸ hc.le)
      change ContinuousAt (fun y : ℝ ↦ normalizedThetaErrorContinuation
        ((q : ℂ) * (b + y * I)) * Complex.exp ((q * s : ℝ) * (b + y * I) + (b + y * I) ^ 2)) y
      apply ContinuousAt.mul _ (by fun_prop)
      have ht : ContinuousAt (fun t : ℝ ↦ (q : ℂ) * (b + t * I)) y := by fun_prop
      exact h₁.continuousAt.comp (f := fun t : ℝ ↦ (q : ℂ) * (b + t * I)) ht
    have hgauss := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (((Real.log 4 + 1) / c) * Real.exp 3)
    exact hgauss.mono' hcont.aestronglyMeasurable (ae_of_all _ (by simpa using hglobal))
  have htail : ‖∫ y in (Ioc (-Y) Y)ᶜ, Φ ((b : ℂ) + y * I)‖ ≤
      ((Real.log 4 + 1) / c * √(Real.pi / (1 / 2))) * Real.exp (3 - Y ^ 2 / 2) := by
    let D := ((Real.log 4 + 1) / c) * Real.exp (3 - Y ^ 2 / 2)
    let g := fun y : ℝ ↦ D * Real.exp (-(1 / 2) * y ^ 2)
    have hg : Integrable g := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y in (Ioc (-Y) Y)ᶜ, g y := by
        apply setIntegral_mono_on hint.norm.integrableOn hg.integrableOn measurableSet_Ioc.compl
        intro y hy
        have hYy : Y ≤ |y| := by
          by_contra! hh
          exact hy ⟨by linarith [(abs_lt.mp hh).1], (abs_lt.mp hh).2.le⟩
        have hsq := mul_self_le_mul_self hY.le hYy
        rw [← sq, ← sq, sq_abs] at hsq
        apply (hglobal y).trans
        have hp : 0 ≤ (Real.log 4 + 1) / c := by positivity
        dsimp only [g, D]
        simp only [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsq])) hp
      _ ≤ ∫ y, g y := setIntegral_le_integral hg (ae_of_all _ (by
        intro y
        have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
        dsimp [g, D]
        positivity))
      _ = _ := by
        dsimp [g, D]
        rw [integral_const_mul, integral_gaussian]
        ring
  have htotal : ‖∫ y : ℝ, Φ ((b : ℂ) + y * I)‖ ≤
      2 * Y * M * Real.exp (1 - d * s) + 4 * M * Real.exp (3 - Y ^ 2) +
        ((Real.log 4 + 1) / c * √(Real.pi / (1 / 2))) * Real.exp (3 - Y ^ 2 / 2) := by
    rw [← integral_add_compl measurableSet_Ioc hint, ← intervalIntegral.integral_of_le hay]
    exact (norm_add_le _ _).trans (add_le_add hr htail)
  change ‖∫ y : ℝ, normalizedThetaErrorContinuation ((q : ℂ) * ((c / q : ℝ) + y * I)) *
    Complex.exp ((q * s : ℝ) * ((c / q : ℝ) + y * I) + ((c / q : ℝ) + y * I) ^ 2)‖ ≤ _
    at htotal
  rw [theta_gaussian_identity hc hq] at htotal
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at htotal
  exact (le_mul_of_one_le_left (abs_nonneg _) ((Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr
    (by linarith [Real.two_le_pi]))).trans htotal

open Chebyshev in
private lemma theta_gaussian_small :
    ∀ᶠ u : ℝ in atTop, ∀ s : ℝ, |s - u ^ 2| ≤ 1 →
      |∫ t in Ioi 0, Real.exp (-(u ^ 8 * (s - t)) ^ 2 / 4) * normalizedThetaError t| ≤
        1 / u ^ 12 := by
  obtain ⟨c, C, hc, hC, n, hF⟩ := thetaContinuation_polynomial_bound
  let b := min (1 / 16 : ℝ) (c / 40)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hb₁ : b ≤ 1 / 16 := min_le_left _ _
  have hb₂ : 40 * b ≤ c := by
    have := min_le_right (1 / 16 : ℝ) (c / 40)
    linarith
  let N : ℕ := 10 * n + 3
  let K := 6 * (C / b) + (Real.log 4 + 1) * √(Real.pi / (1 / 2))
  have hK : 0 ≤ K := by
    have := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  have hexp : Tendsto (fun u : ℝ ↦ K * (u ^ (N + 12) * Real.exp (-(b / 4) * u))) atTop (𝓝 0) := by
    have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 12)).comp
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < b / 4)).mpr tendsto_id)
    have hh := ht.const_mul (K / (b / 4) ^ (N + 12))
    simpa only [mul_zero] using hh.congr (fun u ↦ by
      dsimp
      rw [mul_pow, neg_mul]
      field_simp)
  have hR : Tendsto (fun u : ℝ ↦ u ^ 10) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [hR.eventually hF, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (4 / b), hexp.eventually_lt_const zero_lt_one]
    with u hstrip hu hub hdec s hsu
  have hu₀ : 0 < u := by positivity
  have hu₁ : 1 ≤ u := by linarith
  let d := b / u
  let r := 1 / u ^ 2
  let q := u ^ 8
  let Y := u ^ 2
  have hd : 0 < d := by positivity
  have hd' : d ≤ 1 / 16 := (div_le_self hb.le hu₁).trans hb₁
  have hbu : 4 ≤ b * u := by
    have := (div_le_iff₀ hb).mp hub
    linarith
  have hlog : log (u ^ 10 + 3) ≤ 10 * u := by
    have hbase : u ^ 10 + 3 ≤ (2 * u) ^ 10 := by
      rw [mul_pow]
      have hp : 1 ≤ u ^ (10 : ℕ) := one_le_pow₀ hu₁
      norm_num
      linarith
    refine (log_le_log (by positivity) hbase).trans ?_
    rw [log_pow, log_mul (by norm_num) hu₀.ne']
    norm_num
    linarith [log_le_sub_one_of_pos hu₀, log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hwidth : 4 * d * log (u ^ 10 + 3) ≤ c := by
    calc
      _ ≤ 4 * d * (10 * u) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 40 * b := by dsimp [d]; field_simp; ring
      _ ≤ c := hb₂
  let M := C * (u ^ 10) ^ n / d
  have hM : 0 ≤ M := by positivity
  have hM' : M = (C / b) * u ^ (10 * n + 1) := by
    dsimp [M, d]
    rw [pow_succ u (10 * n), pow_mul]
    field_simp
  have hsu' := abs_le.mp hsu
  have hu₂ : 4 ≤ u ^ 2 := by
    exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hu 2)
  have hs : 0 ≤ s := by linarith [hsu'.1]
  have hr : 0 < r := by positivity
  have hrd : r ≤ d := by
    dsimp [r, d]
    rw [div_le_div_iff₀ (by positivity) hu₀]
    nlinarith only [mul_le_mul_of_nonneg_right hbu hu₀.le, hu₀.le]
  have hdq : d ≤ q := hd'.trans ((by norm_num : (1 : ℝ) / 16 ≤ 1).trans (one_le_pow₀ hu₁))
  have hrs : r * s ≤ 2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hEq : q * Y = u ^ 10 := by dsimp [q, Y]; ring
  have hmain := theta_gaussian_contour hr hrd hdq (by positivity : 0 < Y) hs hrs hM
    (fun z hz hi ↦ hstrip d hd hd' hwidth z hz (hEq ▸ hi))
  have hv : 1 - d * s ≤ -(b / 4) * u := by
    have hds := mul_le_mul_of_nonneg_left (show u ^ 2 - 1 ≤ s by linarith) hd.le
    have he : d * (u ^ 2 - 1) = b * u - d := by dsimp [d]; field_simp
    rw [he] at hds
    linarith
  have hh : 3 - Y ^ 2 / 2 ≤ -(b / 4) * u := by
    have hY₄ : 4 * u ≤ Y ^ 2 := by
      dsimp [Y]
      have hu₃ : 4 ≤ u ^ 3 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hu 3)
      calc 4 * u ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right hu₃ hu₀.le
           _ = (u ^ 2) ^ 2 := by ring
    nlinarith only [hY₄, mul_le_mul_of_nonneg_right hb₁ hu₀.le, hu]
  have hh' : 3 - Y ^ 2 ≤ -(b / 4) * u := by linarith [sq_nonneg Y]
  have hpow (i : ℕ) (hi : i ≤ N) : u ^ i ≤ u ^ N := pow_le_pow_right₀ hu₁ hi
  have hcoef : 2 * Y * M + 4 * M + (Real.log 4 + 1) / r * √(Real.pi / (1 / 2)) ≤ K * u ^ N := by
    rw [hM']
    have h₁ : 2 * Y * ((C / b) * u ^ (10 * n + 1)) = 2 * (C / b) * u ^ N := by
      dsimp [Y, N]
      rw [show 10 * n + 3 = 2 + (10 * n + 1) by omega, pow_add]
      ring
    have h₂ : (Real.log 4 + 1) / r * √(Real.pi / (1 / 2)) =
        ((Real.log 4 + 1) * √(Real.pi / (1 / 2))) * u ^ 2 := by
      dsimp [r]
      field_simp
    rw [h₁, h₂]
    unfold K
    have hb₀ : 0 ≤ Real.log 4 + 1 := by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    nlinarith only
      [mul_le_mul_of_nonneg_left (hpow (10 * n + 1) (by unfold N; omega))
        (show 0 ≤ 4 * (C / b) by positivity),
       mul_le_mul_of_nonneg_left (hpow 2 (by unfold N; omega))
        (show 0 ≤ (Real.log 4 + 1) * √(Real.pi / (1 / 2)) by positivity)]
  refine hmain.trans ?_
  calc
    _ ≤ (2 * Y * M + 4 * M + (Real.log 4 + 1) / r * √(Real.pi / (1 / 2))) *
        Real.exp (-(b / 4) * u) := by
      rw [add_mul, add_mul]
      have hB : 0 ≤ Real.log 4 + 1 := by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh') (by positivity)))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by positivity))
    _ ≤ (K * u ^ N) * Real.exp (-(b / 4) * u) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [pow_add] at hdec
      nlinarith only [hdec.le]

open Chebyshev in
private lemma theta_error_one_sided {x y : ℝ} (hxy : x ≤ y) :
    normalizedThetaError x ≤ normalizedThetaError y + Real.log 4 * (y - x) := by
  let S := fun t : ℝ ↦ theta (Real.exp t) * Real.exp (-t)
  have hS : 0 ≤ S x := mul_nonneg (theta_nonneg _) (Real.exp_pos _).le
  have hS' : S x ≤ Real.log 4 := by
    dsimp [S]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact theta_le_log4_mul_x (Real.exp_pos _).le
  have hmono : S x * Real.exp (x - y) ≤ S y := by
    dsimp [S]
    rw [mul_assoc, ← Real.exp_add, show -x + (x - y) = -y by ring]
    exact mul_le_mul_of_nonneg_right (theta_mono (Real.exp_le_exp.mpr hxy)) (Real.exp_pos _).le
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) hS
  have hstep := mul_le_mul_of_nonneg_right hS' (sub_nonneg.mpr hxy)
  change S x - 1 ≤ S y - 1 + _
  linarith only [hlin, hmono, hstep]

open Chebyshev in
private lemma theta_error_on_square_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, |normalizedThetaError (u ^ 2)| ≤ C / u ^ 4 := by
  let B := Real.log 4 + 1
  have hlog4 : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  have hB : 0 < B := by dsimp [B]; linarith
  let g := fun w : ℝ ↦ Real.exp (-(1 / 4) * w ^ 2)
  let P := ∫ w, g w
  let Q := ∫ w, |w| * g w
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hQint : Integrable (fun w ↦ |w| * g w) := by
    simpa [abs_mul, abs_of_pos (Real.exp_pos _), g, Real.norm_eq_abs] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).norm
  have hP : 0 < P := by
    dsimp [P, g]
    rw [integral_gaussian]
    positivity
  have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ by positivity
  let E := (Real.log 4 * P + (Real.log 4 + 2 * B) * Q + 1)
  have hE : 0 < E := by positivity
  refine ⟨E / P, div_pos hE hP, ?_⟩
  filter_upwards [theta_gaussian_small, eventually_ge_atTop (2 : ℝ)] with u hsmall hu
  have hu₀ : 0 < u := by positivity
  let q := u ^ 8
  let ε := 1 / u ^ 4
  let T := u ^ 2
  have hq : 0 < q := by positivity
  have he : 0 < ε := by positivity
  have he₁ : ε ≤ 1 := (div_le_one₀ (by positivity)).mpr (one_le_pow₀ (by linarith))
  have hT : 2 * ε < T := by dsimp [T]; nlinarith
  let H := fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator normalizedThetaError t
  have hH : Measurable H := measurable_normalizedThetaError.indicator measurableSet_Ioi
  have hHb (t : ℝ) : |H t| ≤ B := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simpa [H, ht, B] using abs_normalizedThetaError_le t
    · simp [H, ht, hB.le]
  let A := fun s : ℝ ↦ ∫ w, g w * H (s + q⁻¹ * w)
  have hAi (s : ℝ) : Integrable (fun w ↦ g w * H (s + q⁻¹ * w)) := by
    have hm : Measurable (fun w : ℝ ↦ g w * H (s + q⁻¹ * w)) :=
      (by dsimp [g]; fun_prop : Measurable g).mul (hH.comp (by fun_prop))
    apply (hg.const_mul B).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hHb _) (Real.exp_pos _).le
  have hAm (s : ℝ) (hs : |s - T| ≤ 1) : |A s| ≤ ε := by
    let f := fun t ↦ Real.exp (-(q * (s - t)) ^ 2 / 4) * H t
    have heq (w : ℝ) : f (s + q⁻¹ * w) = g w * H (s + q⁻¹ * w) := by
      have hw : q * (s - (s + q⁻¹ * w)) = -w := by
        field_simp
        ring
      dsimp [f, g]
      rw [hw, neg_sq]
      congr 2
      ring
    have hfun : (fun w ↦ g w * H (s + q⁻¹ * w)) = (fun w ↦ f (s + q⁻¹ * w)) :=
      funext fun w ↦ (heq w).symm
    have hset : (∫ t, f t) = ∫ t in Ioi 0,
        Real.exp (-(q * (s - t)) ^ 2 / 4) * normalizedThetaError t := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [H, f, ht]
    dsimp only [A]
    rw [hfun, Measure.integral_comp_inv_mul_left (fun w ↦ f (s + w)),
      integral_add_left_eq_self, hset, smul_eq_mul, abs_mul, abs_of_pos (abs_pos.mpr hq.ne')]
    refine (mul_le_mul_of_nonneg_left (hsmall s hs) (abs_nonneg q)).trans_eq ?_
    rw [abs_of_pos hq]
    dsimp [q, ε]
    field_simp
  let D := Real.log 4 / q + 2 * B / (ε * q)
  have hD : 0 ≤ D := by positivity
  have hD' : D ≤ (Real.log 4 + 2 * B) * ε := by
    have hd : 1 / q ≤ ε := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide)
    have heq : 1 / (ε * q) = ε := by
      dsimp [ε, q]
      field_simp
    dsimp [D]
    rw [div_eq_mul_one_div (Real.log 4), div_eq_mul_one_div (2 * B), heq]
    nlinarith only [mul_le_mul_of_nonneg_left hd hlog4]
  have hfar (w : ℝ) (hw : ε * q ≤ |w|) : 2 * B ≤ D * |w| := by
    have hpos : 0 < ε * q := by positivity
    have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * B / (ε * q) by positivity)
    have heq : (2 * B / (ε * q)) * (ε * q) = 2 * B :=
      div_mul_cancel₀ _ hpos.ne'
    rw [heq] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (div_nonneg hlog4 hq.le)) (abs_nonneg w))
  have habs (w : ℝ) : |q⁻¹ * w| = |w| / q := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hq), div_eq_inv_mul]
  have hnear (w : ℝ) : Real.log 4 * (ε + |w| / q) ≤ Real.log 4 * ε + D * |w| := by
    dsimp [D]
    have hh := mul_nonneg (show 0 ≤ 2 * B / (ε * q) by positivity) (abs_nonneg w)
    rw [div_eq_inv_mul |w|]
    rw [div_eq_mul_inv (Real.log 4)]
    linarith only [hh]
  have hright (w : ℝ) : normalizedThetaError T ≤ H (T + ε + q⁻¹ * w) +
      (Real.log 4 * ε + D * |w|) := by
    let t := T + ε + q⁻¹ * w
    by_cases ht : T ≤ t
    · have ht₀ : t ∈ Ioi (0 : ℝ) := by exact lt_of_lt_of_le (by positivity : 0 < T) ht
      change normalizedThetaError T ≤ H t + _
      rw [show H t = normalizedThetaError t by simp [H, ht₀]]
      have hdif : t - T ≤ ε + |w| / q := by
        have := le_abs_self (q⁻¹ * w)
        rw [habs] at this
        dsimp [t]
        linarith
      exact (theta_error_one_sided ht).trans (add_le_add_right
        ((mul_le_mul_of_nonneg_left hdif hlog4).trans (hnear w)) _)
    · have hw : ε * q ≤ |w| := by
        have hh := neg_abs_le (q⁻¹ * w)
        rw [habs] at hh
        dsimp [t] at ht
        apply (le_div_iff₀ hq).mp
        linarith
      have hh := hfar w hw
      have habs₁ := (abs_le.mp (abs_normalizedThetaError_le T)).2
      have habs₂ := (abs_le.mp (hHb t)).1
      change normalizedThetaError T ≤ H t + _
      linarith [mul_nonneg hlog4 he.le]
  have hleft (w : ℝ) : H (T - ε + q⁻¹ * w) ≤ normalizedThetaError T +
      (Real.log 4 * ε + D * |w|) := by
    let t := T - ε + q⁻¹ * w
    by_cases ht : 0 < t ∧ t ≤ T
    · change H t ≤ normalizedThetaError T + _
      rw [show H t = normalizedThetaError t by simp [H, ht.1]]
      have hdif : T - t ≤ ε + |w| / q := by
        have := neg_abs_le (q⁻¹ * w)
        rw [habs] at this
        dsimp [t]
        linarith
      exact (theta_error_one_sided ht.2).trans (add_le_add_right
        ((mul_le_mul_of_nonneg_left hdif hlog4).trans (hnear w)) _)
    · have hw : ε * q ≤ |w| := by
        apply (le_div_iff₀ hq).mp
        simp only [not_and_or, not_lt, not_le] at ht
        rcases ht with ht | ht
        · have hh := neg_abs_le (q⁻¹ * w)
          rw [habs] at hh
          dsimp [t] at ht
          linarith
        · have hh := le_abs_self (q⁻¹ * w)
          rw [habs] at hh
          dsimp [t] at ht
          linarith
      have hh := hfar w hw
      have habs₁ := (abs_le.mp (abs_normalizedThetaError_le T)).1
      have habs₂ := (abs_le.mp (hHb t)).2
      change H t ≤ normalizedThetaError T + _
      linarith [mul_nonneg hlog4 he.le]
  let W := fun w ↦ (Real.log 4 * ε) * g w + D * (|w| * g w)
  have hW : Integrable W := (hg.const_mul _).add (hQint.const_mul D)
  have hWi : (∫ w, W w) ≤ (Real.log 4 * P + (Real.log 4 + 2 * B) * Q) * ε := by
    dsimp [W]
    rw [integral_add (hg.const_mul _) (hQint.const_mul _), integral_const_mul, integral_const_mul]
    change Real.log 4 * ε * P + D * Q ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hD' hQ]
  have hupper := integral_mono (hg.const_mul (normalizedThetaError T))
    ((hAi (T + ε)).add hW) (fun w ↦ by
      have h := mul_le_mul_of_nonneg_right (hright w) (show 0 ≤ g w by positivity)
      dsimp [W]
      linarith only [h])
  have hlower := integral_mono (hAi (T - ε))
    ((hg.const_mul (normalizedThetaError T)).add hW) (fun w ↦ by
      have h := mul_le_mul_of_nonneg_right (hleft w) (show 0 ≤ g w by positivity)
      dsimp [W]
      linarith only [h])
  simp only [Pi.add_apply] at hupper hlower
  rw [integral_add (hAi _) hW, integral_const_mul] at hupper
  rw [integral_add (hg.const_mul _) hW, integral_const_mul] at hlower
  change normalizedThetaError T * P ≤ A (T + ε) + _ at hupper
  change A (T - ε) ≤ normalizedThetaError T * P + _ at hlower
  have hupp := (abs_le.mp (hAm (T + ε) (by simpa [abs_of_pos he] using he₁))).2
  have hlow := (abs_le.mp (hAm (T - ε)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos he]; exact he₁))).1
  have hEq : E / P / u ^ 4 = E * ε / P := by
    dsimp [ε]
    ring
  rw [hEq]
  change |normalizedThetaError T| ≤ E * ε / P
  rw [le_div_iff₀ hP, ← abs_of_pos hP, ← abs_mul, abs_le]
  dsimp [E]
  constructor <;> linarith only [hupper, hlower, hWi, hupp, hlow]

open Chebyshev in
private lemma theta_error_div_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ C * x / log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := theta_error_on_square_scale
  refine ⟨C, hC, ?_⟩
  filter_upwards [(Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually h,
    eventually_gt_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ := zero_lt_one.trans hx₁
  have hlog := log_pos hx₁
  change |normalizedThetaError ((√(log x)) ^ 2)| ≤ C / (√(log x)) ^ 4 at hx
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hlog.le,
    normalizedThetaError, Real.exp_neg, Real.exp_log hx₀, ← div_eq_mul_inv,
    div_sub_one hx₀.ne', abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀] at hx
  exact hx.trans_eq (by ring)

@[expose] public section

/-- **Rosser–Schoenfeld bounds for the $k$-th prime.** Write $p_k$ for the $k$-th prime, indexed
from one ($p_1 = 2$). There is a natural number $k_0$ such that every $k \ge k_0$ satisfies
$k (\log k + \log \log k - 1) \le p_k \le k (\log k + \log \log k)$.

Source: Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds,
and Inverse Growth*, INTEGERS 26 (2026), Article A116, Lemma 1 (`integers-2026-A116-lem-1`),
quoting Rosser and Schoenfeld. -/
public theorem nthPrimeOne_rosser_schoenfeld :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) ≤ nthPrimeOne k ∧
        (nthPrimeOne k : ℝ) ≤ k * (Real.log k + Real.log (Real.log k))
    := by
  exact rosser_schoenfeld_of_theta theta_error_div_log_sq

end

end MetaMathlibExt
