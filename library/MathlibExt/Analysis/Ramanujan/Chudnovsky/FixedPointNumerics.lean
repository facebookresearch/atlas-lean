/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Points
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weber values at the fixed point

By the transformation laws of Weber's functions, `𝔣(τ*)² = e^{-πi/12} 𝔣₂(τ')²` and
`𝔣(41 τ*)² = e^{2πi/3} 𝔣(τ')²`, where `q' = e^{2πiτ'} = -e^{-π√163}` is tiny. The product
formulas then give enclosures: `𝔣(τ*)² = 2 e^{-π√163/12} ∏ (1 + q'ⁿ)² ≈ 0.0707018420449904`
(real) and `𝔣(41 τ*)² ≈ -2.0353509210224952 + 4.9137717434717495 i`.

The transformation laws are the translation and inversion laws of `Weber.lean` applied to
`τ* = 1 - 1/τ'` and `41 τ* = τ' + 40`. For the enclosures, every exponential is a power of
`E = e^{π√163/24}`, which is enclosed from Mathlib's twenty-digit bounds on `π`, rational bounds
on `√163` and a Taylor bound for `exp`. The tails of the infinite products are bounded by
`|∏ (1 + aₙ) - 1| ≤ exp (∑ |aₙ|) - 1`; only the first factor `(1 + i e^{-π√163/2})²` of the
product for `𝔣(τ')²` is kept exactly.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex
open scoped Real

noncomputable section

/-! ### Transformation laws at the fixed point -/

private lemma im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 hne)

/-- **$\mathfrak f(\tau^*)^2$ through $\mathfrak f_2(\tau')$.**
$\mathfrak f(\tau^*)^2 = e^{-\pi i/12}\,\mathfrak f_2(\tau')^2$. -/
theorem weberF_tauStar_sq : weberF tauStar ^ 2 = cexp (-(π * I / 12)) * weberF2 tauP ^ 2 := by
  have hP := tauP_im_pos
  have hne : tauP ≠ 0 := fun h => by simp [h] at hP
  have h1 : tauStar = -1 / tauP + 1 := by
    rw [tauStar_eq]; push_cast
    rw [add_zero, neg_one_mul, div_add_one hne, ← neg_div_neg_eq]
    ring_nf
  rw [h1, weberF_add_one (im_neg_one_div_pos hP), weberF1_neg_inv hP, mul_pow,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

/-- Two translations multiply `weberF` by `e^{-πi/12}`. -/
private lemma weberF_add_two {z : ℂ} (hz : 0 < z.im) :
    weberF (z + 2) = cexp (-(π * I / 12)) * weberF z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  rw [show z + 2 = z + 1 + 1 by ring, weberF_add_one hz1, weberF1_add_one hz, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

private lemma weberF_add_two_mul {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    weberF (z + 2 * k) = cexp (-(π * I / 12)) ^ k * weberF z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (z + 2 * k).im := by simpa using hz
    rw [show z + 2 * ((k + 1 : ℕ) : ℂ) = z + 2 * k + 2 by push_cast; ring, weberF_add_two hk, ih,
      pow_succ]
    ring

/-- **$\mathfrak f(41\tau^*)^2$ through $\mathfrak f(\tau')$.**
$\mathfrak f(41\tau^*)^2 = e^{2\pi i/3}\,\mathfrak f(\tau')^2$. -/
theorem weberF_forty_one_tauStar_sq :
    weberF (41 * tauStar) ^ 2 = cexp (2 * π * I / 3) * weberF tauP ^ 2 := by
  rw [forty_one_mul_tauStar, show tauP + 40 = tauP + 2 * ((20 : ℕ) : ℂ) by push_cast; ring,
    weberF_add_two_mul tauP_im_pos, mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
  congr 1
  rw [show ((20 * 2 : ℕ) : ℂ) * -(π * I / 12) = 2 * π * I / 3 + ((-2 : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]


/-! ### Numerical enclosures -/

/-- A tail bound for products of squares: if $\|x_n\| \le a r^n$ with $0 \le r < 1$ and
$a/(1-r) \le 1/6$, then $\prod_n (1 + x_n)^2$ converges and lies within $6a/(1-r)$ of $1$. -/
private lemma tprod_one_add_sq_aux {x : ℕ → ℂ} {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : ∀ n, ‖x n‖ ≤ a * r ^ n) (hs : a / (1 - r) ≤ 1 / 6) :
    Multipliable (fun n => (1 + x n) ^ 2) ∧ ‖∏' n, (1 + x n) ^ 2 - 1‖ ≤ 6 * a / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hx1 : ∀ n, ‖x n‖ ≤ 1 := fun n => by
    have h1 : a * r ^ n ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hr0 hr1.le)
    have h2 : a ≤ a / (1 - r) := le_div_self ha h1r (by linarith)
    linarith [hx n]
  set f : ℕ → ℂ := fun n => 2 * x n + x n ^ 2 with hf
  have hfx : (fun n => (1 + x n) ^ 2) = fun n => 1 + f n := by
    funext n; simp only [hf]; ring
  have hfn : ∀ n, ‖f n‖ ≤ 3 * a * r ^ n := fun n => by
    calc ‖f n‖ ≤ ‖2 * x n‖ + ‖x n ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖x n‖ + ‖x n‖ ^ 2 := by simp [norm_pow]
      _ ≤ 3 * ‖x n‖ := by nlinarith [hx1 n, norm_nonneg (x n)]
      _ ≤ 3 * (a * r ^ n) := by linarith [hx n]
      _ = 3 * a * r ^ n := by ring
  have hg : Summable (fun n : ℕ => 3 * a * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsum : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hfn hg
  have hmul : Multipliable (fun n => 1 + f n) := multipliable_one_add_of_summable hsum
  have htsum : ∑' n, ‖f n‖ ≤ 3 * a / (1 - r) := by
    calc ∑' n, ‖f n‖ ≤ ∑' n : ℕ, 3 * a * r ^ n := hsum.tsum_le_tsum hfn hg
      _ = 3 * a / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; field_simp
  have hbound : ‖∏' n, (1 + f n) - 1‖ ≤ Real.exp (∑' n, ‖f n‖) - 1 := by
    have key : ∀ k : ℕ, ‖∏ i ∈ Finset.range k, (1 + f i) - 1‖ ≤ Real.exp (∑' n, ‖f n‖) - 1 :=
      fun k => ((Finset.range k).norm_prod_one_add_sub_one_le f).trans (by
        gcongr
        exact hsum.sum_le_tsum _ (fun i _ => norm_nonneg _))
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp
      (hmul.hasProd.tendsto_prod_nat.sub_const 1)) key
  have hS0 : 0 ≤ ∑' n, ‖f n‖ := tsum_nonneg fun n => norm_nonneg _
  have hS1 : ∑' n, ‖f n‖ ≤ 1 / 2 := by
    have : 3 * a / (1 - r) = 3 * (a / (1 - r)) := by ring
    linarith
  have hexp : Real.exp (∑' n, ‖f n‖) - 1 ≤ 2 * ∑' n, ‖f n‖ := by
    have h := Real.exp_bound_div_one_sub_of_interval hS0 (by linarith)
    have h' : 1 / (1 - ∑' n, ‖f n‖) ≤ 1 + 2 * ∑' n, ‖f n‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨hfx ▸ hmul, ?_⟩
  rw [hfx]
  calc ‖∏' n, (1 + f n) - 1‖ ≤ 2 * ∑' n, ‖f n‖ := hbound.trans hexp
    _ ≤ 2 * (3 * a / (1 - r)) := by linarith
    _ = 6 * a / (1 - r) := by ring


-- Rational bounds on `√163`, `π √163 / 48` and its exponential.
private lemma sqrt163_bounds : 12.76714533480370466 < √163 ∧ √163 < 12.76714533480370467 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma h_bounds : 0.8356077081485941614 < π * √163 / 48 ∧
    π * √163 / 48 < 0.8356077081485941622 := by
  obtain ⟨hs1, hs2⟩ := sqrt163_bounds
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  constructor
  · have : (3.14159265358979323846 : ℝ) * 12.76714533480370466 < π * √163 :=
      mul_lt_mul'' hp1 hs1 (by norm_num) (by norm_num)
    linarith
  · have : π * √163 < (3.14159265358979323847 : ℝ) * 12.76714533480370467 :=
      mul_lt_mul'' hp2 hs2 (by positivity) (by positivity)
    linarith

private lemma expH_bounds : 2.306215128245885398 < Real.exp (π * √163 / 48) ∧
    Real.exp (π * √163 / 48) < 2.306215128245885401 := by
  obtain ⟨h1, h2⟩ := h_bounds
  constructor
  · refine lt_of_le_of_lt ?_ (Real.exp_lt_exp.2 h1)
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 22)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  · refine lt_of_lt_of_le (Real.exp_lt_exp.2 h2) ?_
    refine le_trans (Real.exp_bound' (by norm_num) (by norm_num) (n := 22) (by norm_num)) ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num

-- The bounds on `E = e^{π√163/24}` used for every exponential below.
private lemma E_bounds : 5.31862821775018563 < Real.exp (π * √163 / 24) ∧
    Real.exp (π * √163 / 24) < 5.31862821775018565 := by
  have he : Real.exp (π * √163 / 24) = Real.exp (π * √163 / 48) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨h1, h2⟩ := expH_bounds
  rw [he]
  constructor
  · refine lt_trans ?_ (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0))
    norm_num
  · refine lt_trans (pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num : (2 : ℕ) ≠ 0)) ?_
    norm_num

-- Bounds on `cos (3π/8) = √(2 - √2)/2` and `sin (3π/8) = √(2 + √2)/2`.
private lemma sqrt_two_bounds : 1.4142135623730950488 < √2 ∧ √2 < 1.4142135623730950489 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma cos_bounds : 0.382683432365089771 < √(2 - √2) / 2 ∧
    √(2 - √2) / 2 < 0.382683432365089772 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; linarith

private lemma sin_bounds : 0.923879532511286756 < √(2 + √2) / 2 ∧
    √(2 + √2) / 2 < 0.923879532511286757 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; linarith

/-! ### The exponentials at `τ'` -/

private lemma cexp_tauP_div_twelve : cexp (2 * π * I * tauP / 12) =
    cexp (π * I / 12) * ((Real.exp (π * √163 / 24))⁻¹ ^ 2 : ℝ) := by
  rw [show 2 * π * I * tauP / 12 = π * I / 12 + ((-(2 * (π * √163 / 24)) : ℝ) : ℂ) by
      unfold tauP; push_cast; linear_combination (π * ((√163 : ℝ) : ℂ) / 12) * I_sq,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 3; push_cast; ring

private lemma cexp_tauP : cexp (2 * π * I * tauP) =
    ((-(Real.exp (π * √163 / 24))⁻¹ ^ 24 : ℝ) : ℂ) := by
  rw [show 2 * π * I * tauP = π * I + ((-(24 * (π * √163 / 24)) : ℝ) : ℂ) by
      unfold tauP; push_cast; linear_combination (π * ((√163 : ℝ) : ℂ)) * I_sq,
    Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, ← Real.exp_neg,
    ← Real.exp_nat_mul]
  push_cast; ring_nf

private lemma cexp_neg_tauP_div : cexp (-(2 * π * I * tauP / 24)) =
    cexp (-(π * I / 24)) * (Real.exp (π * √163 / 24) : ℂ) := by
  rw [show -(2 * π * I * tauP / 24) = -(π * I / 24) + ((π * √163 / 24 : ℝ) : ℂ) by
      unfold tauP; push_cast; linear_combination (-(π * ((√163 : ℝ) : ℂ)) / 24) * I_sq,
    Complex.exp_add, ← Complex.ofReal_exp]

private lemma cexp_half_tauP : cexp (π * I * tauP) =
    I * ((Real.exp (π * √163 / 24))⁻¹ ^ 12 : ℝ) := by
  rw [show π * I * tauP = ((π / 2 : ℝ) : ℂ) * I + ((-(12 * (π * √163 / 24)) : ℝ) : ℂ) by
      unfold tauP; push_cast; linear_combination (π * ((√163 : ℝ) : ℂ) / 2) * I_sq,
    Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, ← Complex.ofReal_exp, ← Real.exp_neg,
    ← Real.exp_nat_mul]
  push_cast; ring_nf

private lemma cexp_five_pi_div_eight : cexp (2 * π * I / 3) * cexp (-(π * I / 24)) =
    ((-(√(2 - √2) / 2) : ℝ) : ℂ) + ((√(2 + √2) / 2 : ℝ) : ℂ) * I := by
  rw [← Complex.exp_add, show 2 * π * I / 3 + -(π * I / 24) = ((π / 8 + π / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi_div_eight,
    Real.cos_pi_div_eight]

private lemma norm_ofReal_add_mul_I_le (x y : ℝ) : ‖(x : ℂ) + y * I‖ ≤ |x| + |y| := by
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_real]

/-! ### The enclosures -/

/-- **Enclosure of $\mathfrak f(\tau^*)^2$.**
$|\mathfrak f(\tau^*)^2 - 0.07070184204499039| < 10^{-14}$. -/
theorem norm_weberF_tauStar_sq_sub_lt :
    ‖weberF tauStar ^ 2 - (7070184204499039 / 10 ^ 17 : ℂ)‖ < 1 / 10 ^ 14 := by
  rw [weberF_tauStar_sq, weberF2_sq_eq_tprod tauP_im_pos, cexp_tauP_div_twelve, cexp_tauP]
  obtain ⟨hE1, hE2⟩ := E_bounds
  set E := Real.exp (π * √163 / 24) with hE
  have hEpos : 0 < E := Real.exp_pos _
  set q : ℝ := E⁻¹ ^ 24 with hq
  set u : ℝ := E⁻¹ ^ 2 with hu
  have hq0 : 0 ≤ q := by positivity
  have hEinv : E⁻¹ ≤ 1 / 5 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hq1 : q ≤ 1 / 10 ^ 16 := by
    calc q ≤ (1 / 5) ^ 24 := pow_le_pow_left₀ (inv_nonneg.2 hEpos.le) hEinv 24
      _ ≤ 1 / 10 ^ 16 := by norm_num
  obtain ⟨-, hP⟩ := tprod_one_add_sq_aux (x := fun n => ((-q : ℝ) : ℂ) ^ (n + 1)) hq0 hq0
    (by linarith) (fun n => by simp [norm_pow, Complex.norm_real, abs_of_nonneg hq0, pow_succ,
      mul_comm]) (by rw [div_le_iff₀ (by linarith)]; linarith)
  set P := ∏' n : ℕ, (1 + ((-q : ℝ) : ℂ) ^ (n + 1)) ^ 2 with hPdef
  have hc : cexp (-(π * I / 12)) * cexp (π * I / 12) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsplit : cexp (-(π * I / 12)) * (2 * (cexp (π * I / 12) * (u : ℂ)) * P) -
      (7070184204499039 / 10 ^ 17 : ℂ) =
      ((2 * u - 7070184204499039 / 10 ^ 17 : ℝ) : ℂ) + ((2 * u : ℝ) : ℂ) * (P - 1) := by
    push_cast; linear_combination (2 * (u : ℂ) * P) * hc
  rw [hsplit]
  have hu1 : (5.31862821775018565 : ℝ)⁻¹ ^ 2 < u :=
    pow_lt_pow_left₀ (inv_strictAnti₀ hEpos hE2) (by norm_num) (by norm_num)
  have hu2 : u < (5.31862821775018563 : ℝ)⁻¹ ^ 2 :=
    pow_lt_pow_left₀ (inv_strictAnti₀ (by norm_num) hE1) (by positivity) (by norm_num)
  have hu0 : 0 ≤ u := by positivity
  have h6 : 6 * q / (1 - q) ≤ 1 / 10 ^ 15 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have habs : |2 * u - 7070184204499039 / 10 ^ 17| < 1 / 10 ^ 17 := by
    rw [abs_sub_lt_iff]; constructor <;> norm_num at hu1 hu2 ⊢ <;> linarith
  calc ‖((2 * u - 7070184204499039 / 10 ^ 17 : ℝ) : ℂ) + ((2 * u : ℝ) : ℂ) * (P - 1)‖
      ≤ |2 * u - 7070184204499039 / 10 ^ 17| + 2 * u * ‖P - 1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u)]
    _ < 1 / 10 ^ 14 := by
        have : 2 * u * ‖P - 1‖ ≤ 1 * (1 / 10 ^ 15) := by
          have hu' : 2 * u ≤ 1 := by norm_num at hu2; linarith
          exact mul_le_mul hu' (hP.trans h6) (norm_nonneg _) (by norm_num)
        linarith

/-- Interval bounds for the real and imaginary parts at `41 τ*`. -/
private lemma re_im_bounds {E a b t : ℝ}
    (hE1 : 5.31862821775018563 < E) (hE2 : E < 5.31862821775018565)
    (ha1 : 0.382683432365089771 < a) (ha2 : a < 0.382683432365089772)
    (hb1 : 0.923879532511286756 < b) (hb2 : b < 0.923879532511286757)
    (ht1 : 1.9516610712e-9 < t) (ht2 : t < 1.9516610713e-9) :
    |E * (-a * (1 - t ^ 2) - 2 * b * t) - -2035350921022495 / 10 ^ 15| < 1 / 10 ^ 15 ∧
    |E * (b * (1 - t ^ 2) - 2 * a * t) - 4913771743471750 / 10 ^ 15| < 1 / 10 ^ 15 := by
  have ht0 : 0 ≤ t := by linarith
  have ht2' : t ^ 2 ≤ (1.9516610713e-9 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht2.le 2
  -- the real part
  have hP1 : a * (1 - t ^ 2) + 2 * b * t ≤
      0.382683432365089772 + 2 * 0.923879532511286757 * 1.9516610713e-9 := by
    have : a * (1 - t ^ 2) ≤ a := by nlinarith
    have : b * t ≤ 0.923879532511286757 * 1.9516610713e-9 :=
      mul_le_mul hb2.le ht2.le ht0 (by norm_num)
    linarith
  have hP2 : 0.382683432365089771 * (1 - (1.9516610713e-9 : ℝ) ^ 2) +
      2 * 0.923879532511286756 * 1.9516610712e-9 ≤ a * (1 - t ^ 2) + 2 * b * t := by
    have : 0.382683432365089771 * (1 - (1.9516610713e-9 : ℝ) ^ 2) ≤ a * (1 - t ^ 2) :=
      mul_le_mul ha1.le (by linarith) (by norm_num) (by linarith)
    have : 0.923879532511286756 * 1.9516610712e-9 ≤ b * t :=
      mul_le_mul hb1.le ht1.le (by norm_num) (by linarith)
    linarith
  have hR1 : E * (a * (1 - t ^ 2) + 2 * b * t) ≤
      5.31862821775018565 * (0.382683432365089772 + 2 * 0.923879532511286757 * 1.9516610713e-9) :=
    mul_le_mul hE2.le hP1 (by nlinarith) (by norm_num)
  have hR2 : 5.31862821775018563 * (0.382683432365089771 * (1 - (1.9516610713e-9 : ℝ) ^ 2) +
      2 * 0.923879532511286756 * 1.9516610712e-9) ≤ E * (a * (1 - t ^ 2) + 2 * b * t) :=
    mul_le_mul hE1.le hP2 (by norm_num) (by linarith)
  -- the imaginary part
  have hQ1 : b * (1 - t ^ 2) - 2 * a * t ≤ 0.923879532511286757 - 2 * 0.382683432365089771 *
      1.9516610712e-9 := by
    have : b * (1 - t ^ 2) ≤ b := by nlinarith
    have : 0.382683432365089771 * 1.9516610712e-9 ≤ a * t :=
      mul_le_mul ha1.le ht1.le (by norm_num) (by linarith)
    linarith
  have hQ2 : 0.923879532511286756 * (1 - (1.9516610713e-9 : ℝ) ^ 2) -
      2 * 0.382683432365089772 * 1.9516610713e-9 ≤ b * (1 - t ^ 2) - 2 * a * t := by
    have : 0.923879532511286756 * (1 - (1.9516610713e-9 : ℝ) ^ 2) ≤ b * (1 - t ^ 2) :=
      mul_le_mul hb1.le (by linarith) (by norm_num) (by linarith)
    have : a * t ≤ 0.382683432365089772 * 1.9516610713e-9 :=
      mul_le_mul ha2.le ht2.le ht0 (by norm_num)
    linarith
  have hQ0 : 0 ≤ b * (1 - t ^ 2) - 2 * a * t := le_trans (by norm_num) hQ2
  have hM1 : E * (b * (1 - t ^ 2) - 2 * a * t) ≤ 5.31862821775018565 *
      (0.923879532511286757 - 2 * 0.382683432365089771 * 1.9516610712e-9) :=
    mul_le_mul hE2.le hQ1 hQ0 (by norm_num)
  have hM2 : 5.31862821775018563 * (0.923879532511286756 * (1 - (1.9516610713e-9 : ℝ) ^ 2) -
      2 * 0.382683432365089772 * 1.9516610713e-9) ≤ E * (b * (1 - t ^ 2) - 2 * a * t) :=
    mul_le_mul hE1.le hQ2 (by norm_num) (by linarith)
  have hR : E * (-a * (1 - t ^ 2) - 2 * b * t) = -(E * (a * (1 - t ^ 2) + 2 * b * t)) := by ring
  rw [hR]
  constructor <;> rw [abs_sub_lt_iff] <;> constructor <;> norm_num at * <;> linarith

/-- **Enclosure of $\mathfrak f(41\tau^*)^2$.**
$|\mathfrak f(41\tau^*)^2 - (-2.035350921022495 + 4.91377174347175\,i)| < 10^{-13}$. -/
theorem norm_weberF_forty_one_tauStar_sq_sub_lt :
    ‖weberF (41 * tauStar) ^ 2 - (-2035350921022495 + 4913771743471750 * I) / 10 ^ 15‖ <
      1 / 10 ^ 13 := by
  rw [weberF_forty_one_tauStar_sq, weberF_sq_eq_tprod tauP_im_pos, cexp_neg_tauP_div,
    cexp_half_tauP]
  obtain ⟨hE1, hE2⟩ := E_bounds
  obtain ⟨ha1, ha2⟩ := cos_bounds
  obtain ⟨hb1, hb2⟩ := sin_bounds
  set E := Real.exp (π * √163 / 24) with hE
  set a := √(2 - √2) / 2 with ha
  set b := √(2 + √2) / 2 with hb
  have hEpos : 0 < E := Real.exp_pos _
  set t : ℝ := E⁻¹ ^ 12 with htdef
  have ht1 : 1.9516610712e-9 < t := by
    refine lt_trans ?_ (pow_lt_pow_left₀ (inv_strictAnti₀ hEpos hE2) (by norm_num)
      (by norm_num : (12 : ℕ) ≠ 0))
    norm_num
  have ht2 : t < 1.9516610713e-9 := by
    refine lt_trans (pow_lt_pow_left₀ (inv_strictAnti₀ (by norm_num) hE1) (by positivity)
      (by norm_num : (12 : ℕ) ≠ 0)) ?_
    norm_num
  have ht0 : 0 ≤ t := by positivity
  -- split off the first factor of the product
  have hx : ∀ n : ℕ, ‖(I * (t : ℂ)) ^ (2 * (n + 1) + 1)‖ ≤ t ^ 3 * (t ^ 2) ^ n := fun n => by
    rw [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0, one_mul]
    exact le_of_eq (by ring)
  obtain ⟨hmul, hT⟩ := tprod_one_add_sq_aux (x := fun n => (I * (t : ℂ)) ^ (2 * (n + 1) + 1))
    (by positivity) (by positivity) (by nlinarith) hx
    (by rw [div_le_iff₀ (by nlinarith)]; nlinarith)
  rw [tprod_eq_zero_mul' (f := fun n => (1 + (I * (t : ℂ)) ^ (2 * n + 1)) ^ 2) hmul]
  set T := ∏' n : ℕ, (1 + (I * (t : ℂ)) ^ (2 * (n + 1) + 1)) ^ 2 with hTdef
  rw [show cexp (2 * π * I / 3) * (cexp (-(π * I / 24)) * (E : ℂ) *
      ((1 + (I * (t : ℂ)) ^ (2 * 0 + 1)) ^ 2 * T)) =
      (cexp (2 * π * I / 3) * cexp (-(π * I / 24))) * (E : ℂ) *
      ((1 + (I * (t : ℂ)) ^ (2 * 0 + 1)) ^ 2 * T) by ring, cexp_five_pi_div_eight]
  obtain ⟨hRb, hMb⟩ := re_im_bounds hE1 hE2 ha1 ha2 hb1 hb2 ht1 ht2
  set R := E * (-a * (1 - t ^ 2) - 2 * b * t) with hR
  set M := E * (b * (1 - t ^ 2) - 2 * a * t) with hM
  have hsplit : ((-a : ℝ) + (b : ℝ) * I) * (E : ℂ) * ((1 + (I * (t : ℂ)) ^ (2 * 0 + 1)) ^ 2 * T) -
      (-2035350921022495 + 4913771743471750 * I) / 10 ^ 15 =
      (((R - -2035350921022495 / 10 ^ 15 : ℝ) : ℂ) + ((M - 4913771743471750 / 10 ^ 15 : ℝ) : ℂ) * I)
        + ((R : ℂ) + (M : ℂ) * I) * (T - 1) := by
    simp only [hR, hM]; push_cast
    linear_combination (T * E * (-a * t ^ 2 + 2 * b * t + b * I * t ^ 2)) * I_sq
  rw [hsplit]
  have hRM : |R| + |M| ≤ 8 := by
    have h1 := abs_sub_abs_le_abs_sub R (-2035350921022495 / 10 ^ 15)
    have h2 := abs_sub_abs_le_abs_sub M (4913771743471750 / 10 ^ 15)
    norm_num at h1 h2 hRb hMb ⊢
    linarith
  have h6 : 6 * t ^ 3 / (1 - t ^ 2) ≤ 1 / 10 ^ 15 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  calc ‖(((R - -2035350921022495 / 10 ^ 15 : ℝ) : ℂ) +
        ((M - 4913771743471750 / 10 ^ 15 : ℝ) : ℂ) * I) + ((R : ℂ) + (M : ℂ) * I) * (T - 1)‖
      ≤ (|R - -2035350921022495 / 10 ^ 15| + |M - 4913771743471750 / 10 ^ 15|) +
          (|R| + |M|) * ‖T - 1‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_ofReal_add_mul_I_le _ _) ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_ofReal_add_mul_I_le _ _) (norm_nonneg _)
    _ < 1 / 10 ^ 13 := by
        have : (|R| + |M|) * ‖T - 1‖ ≤ 8 * (1 / 10 ^ 15) :=
          mul_le_mul hRM (hT.trans h6) (norm_nonneg _) (by norm_num)
        linarith

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
