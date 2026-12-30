/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Complex power series with a singular factor `(1 - x / ρ)^{-a}`

Absolute convergence and values of formal power series over `ℂ`, coefficient bounds
`M (n + 1)ᵏ qⁿ`, and inverse square roots of polynomials. `uniform_expansion` gives, for a family
`H_y(x) (1 - x / ρ(y))^{-a}` with `a ≥ 2`, the behaviour at `ρ(y)` and the asymptotics of the
coefficients, both uniformly in `y`. The series `(1 + X)^r` is Mathlib's
`PowerSeries.binomialSeries`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Polynomial PowerSeries

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-! ### Absolutely convergent evaluation of power series -/

/-- The series `f` converges absolutely at `x`. For several variables see
`MathlibExt.SeveralComplexVariables.absConvergenceSet`. -/
def AbsConv (f : ℂ⟦X⟧) (x : ℂ) : Prop :=
  Summable fun n => ‖PowerSeries.coeff n f * x ^ n‖

/-- The value `∑ₙ fₙ xⁿ` of the series `f` at `x`. Mathlib's `FormalMultilinearSeries.ofScalarsSum`
is this sum for a sequence of coefficients. -/
noncomputable def valueAt (f : ℂ⟦X⟧) (x : ℂ) : ℂ :=
  ∑' n, PowerSeries.coeff n f * x ^ n

private theorem coeff_mul_pow (f g : ℂ⟦X⟧) (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (f * g) * x ^ n =
      ∑ p ∈ antidiagonal n,
        (PowerSeries.coeff p.1 f * x ^ p.1) * (PowerSeries.coeff p.2 g * x ^ p.2) := by
  rw [PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

/-- The product of two absolutely convergent series converges absolutely. -/
theorem AbsConv.mul {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    AbsConv (f * g) x := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => PowerSeries.coeff n f * x ^ n) (g := fun n => PowerSeries.coeff n g * x ^ n)
    hf hg
  refine h.congr fun n => ?_
  rw [coeff_mul_pow]

/-- The value of a product is the product of the values. -/
theorem valueAt_mul {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    valueAt (f * g) x = valueAt f x * valueAt g x := by
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => PowerSeries.coeff n f * x ^ n) (g := fun n => PowerSeries.coeff n g * x ^ n)
    hf hg
  unfold valueAt
  rw [h]
  exact tsum_congr fun n => coeff_mul_pow f g x n

private theorem AbsConv.summable {f : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) :
    Summable fun n => PowerSeries.coeff n f * x ^ n := Summable.of_norm hf

/-- The sum of two absolutely convergent series converges absolutely. -/
theorem AbsConv.add {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    AbsConv (f + g) x := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (Summable.add hf hg)
  rw [map_add, add_mul]
  exact norm_add_le _ _

/-- The value of a sum is the sum of the values. -/
theorem valueAt_add {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    valueAt (f + g) x = valueAt f x + valueAt g x := by
  unfold valueAt
  rw [← hf.summable.tsum_add hg.summable]
  simp only [map_add, add_mul]

/-- A polynomial converges absolutely everywhere. -/
theorem absConv_polynomial (p : ℂ[X]) (x : ℂ) : AbsConv (p : ℂ⟦X⟧) x := by
  refine summable_of_ne_finset_zero (s := range (p.natDegree + 1)) fun n hn => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul,
    norm_zero]

/-- The value of a polynomial as a series is its evaluation. -/
theorem valueAt_polynomial (p : ℂ[X]) (x : ℂ) :
    valueAt (p : ℂ⟦X⟧) x = p.eval x := by
  unfold valueAt
  rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := range (p.natDegree + 1))]
  · simp only [Polynomial.coeff_coe]
  · intro n hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn),
      zero_mul]

/-- The series `1` converges absolutely everywhere. -/
theorem absConv_one (x : ℂ) : AbsConv 1 x := by simpa using absConv_polynomial 1 x

/-- The value of the series `1` is `1`. -/
theorem valueAt_one (x : ℂ) : valueAt 1 x = 1 := by simpa using valueAt_polynomial 1 x

/-- A power of an absolutely convergent series converges absolutely. -/
theorem AbsConv.pow {f : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (m : ℕ) :
    AbsConv (f ^ m) x := by
  induction m with
  | zero => simpa using absConv_one x
  | succ m ih => rw [pow_succ]; exact ih.mul hf

/-- The value of a power is the power of the value. -/
theorem valueAt_pow {f : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (m : ℕ) :
    valueAt (f ^ m) x = valueAt f x ^ m := by
  induction m with
  | zero => simpa using valueAt_one x
  | succ m ih => rw [pow_succ, valueAt_mul (hf.pow m) hf, ih, pow_succ]

/-- The difference of two absolutely convergent series converges absolutely. -/
theorem AbsConv.sub {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    AbsConv (f - g) x := by
  rw [sub_eq_add_neg]; exact hf.add (by simpa [AbsConv] using hg)

/-- The value of a difference is the difference of the values. -/
theorem valueAt_sub {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    valueAt (f - g) x = valueAt f x - valueAt g x := by
  unfold valueAt
  rw [← hf.summable.tsum_sub hg.summable]
  simp only [map_sub, sub_mul]

/-- Absolute convergence at `x` gives absolute convergence at each `z` with `|z| ≤ |x|`. -/
theorem AbsConv.of_norm_le {f : ℂ⟦X⟧} {x z : ℂ} (hf : AbsConv f x) (h : ‖z‖ ≤ ‖x‖) :
    AbsConv f z := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  gcongr

private theorem valueAt_rescale (f : ℂ⟦X⟧) (c x : ℂ) :
    valueAt (PowerSeries.rescale c f) x = valueAt f (c * x) := by
  unfold valueAt
  simp only [PowerSeries.coeff_rescale, mul_pow]
  refine tsum_congr fun n => ?_
  ring

/-! ### Coefficient bounds `M (n + 1)ᵏ qⁿ` -/

/-- The coefficients satisfy `|fₙ| ≤ M (n + 1)ᵏ qⁿ`. -/
def CoeffBound (f : ℂ⟦X⟧) (M : ℝ) (k : ℕ) (q : ℝ) : Prop :=
  ∀ n, ‖PowerSeries.coeff n f‖ ≤ M * ((n : ℝ) + 1) ^ k * q ^ n

/-- Bounds `M (n + 1)ᵏ qⁿ` and `M' (n + 1)ˡ qⁿ` for two series give `M M' (n + 1)^{k+l+1} qⁿ` for
their product. -/
theorem CoeffBound.mul {f g : ℂ⟦X⟧} {M M' q : ℝ} {k l : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hf : CoeffBound f M k q) (hg : CoeffBound g M' l q) :
    CoeffBound (f * g) (M * M') (k + l + 1) q := by
  intro n
  rw [PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ p ∈ antidiagonal n, ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ ≤
      M * M' * ((n : ℝ) + 1) ^ (k + l) * q ^ n := by
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    have h1 : (p.1 : ℝ) ≤ n := by exact_mod_cast (by omega : p.1 ≤ n)
    have h2 : (p.2 : ℝ) ≤ n := by exact_mod_cast (by omega : p.2 ≤ n)
    rw [norm_mul]
    calc ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖
        ≤ (M * ((p.1 : ℝ) + 1) ^ k * q ^ p.1) * (M' * ((p.2 : ℝ) + 1) ^ l * q ^ p.2) :=
          mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)
      _ ≤ (M * ((n : ℝ) + 1) ^ k * q ^ p.1) * (M' * ((n : ℝ) + 1) ^ l * q ^ p.2) := by
          gcongr
      _ = M * M' * ((n : ℝ) + 1) ^ (k + l) * q ^ n := by
          rw [← hp', pow_add, pow_add]; ring
  refine (sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

private theorem CoeffBound.one (q : ℝ) (hq : 0 ≤ q) : CoeffBound 1 1 0 q := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · simp [h]
  · simpa using pow_nonneg hq n

/-- A bound `M (n + 1)ᵏ qⁿ` for `f` gives the bound `Mᵐ (n + 1)^{m(k+1)} qⁿ` for `fᵐ`. -/
theorem CoeffBound.pow {f : ℂ⟦X⟧} {M q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hf : CoeffBound f M k q) (m : ℕ) : CoeffBound (f ^ m) (M ^ m) (m * (k + 1)) q := by
  induction m with
  | zero => simpa using CoeffBound.one q hq
  | succ m ih =>
    rw [pow_succ, pow_succ, show (m + 1) * (k + 1) = m * (k + 1) + k + 1 by ring]
    exact ih.mul hq (by positivity) hM hf

/-- A coefficient bound may be weakened in `M` and `k`. -/
theorem CoeffBound.mono {f : ℂ⟦X⟧} {M M' q : ℝ} {k k' : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hMM : M ≤ M')
    (hk : k ≤ k') (hf : CoeffBound f M k q) : CoeffBound f M' k' q := by
  intro n
  refine (hf n).trans ?_
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ k' := pow_le_pow_right₀ h1 hk
  gcongr
  exact hM.trans hMM

/-- Coefficient bounds with the same `q` add, with the larger of the two exponents. -/
theorem CoeffBound.add {f g : ℂ⟦X⟧} {M M' q : ℝ} {k l : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hf : CoeffBound f M k q) (hg : CoeffBound g M' l q) :
    CoeffBound (f + g) (M + M') (max k l) q := by
  intro n
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add ((hf.mono hq hM le_rfl (le_max_left _ _)) n)
    ((hg.mono hq hM' le_rfl (le_max_right _ _)) n)

private theorem summable_succ_pow_mul_geometric (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * t ^ n := by
  refine (summable_sum (s := range (k + 1)) fun j _ => (summable_pow_mul_geometric_of_norm_lt_one j
    (r := t) (by rwa [Real.norm_of_nonneg ht0])).mul_left (k.choose j : ℝ)).congr fun n => ?_
  simp only [add_pow, sum_mul, one_pow, mul_one]
  exact sum_congr rfl fun j _ => by ring

/-- If the coefficients of `f` satisfy `|fₙ| ≤ M (n + 1)ᵏ qⁿ` and `|x| ≤ R`, then
`|fₙ xⁿ| ≤ M (n + 1)ᵏ (q R)ⁿ`. -/
private theorem CoeffBound.norm_term_le {f : ℂ⟦X⟧} {M q R : ℝ} {k : ℕ} (hf : CoeffBound f M k q)
    {x : ℂ} (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖PowerSeries.coeff n f * x ^ n‖ ≤ M * (((n : ℝ) + 1) ^ k * (q * R) ^ n) := by
  rw [norm_mul, norm_pow, mul_pow]
  exact (mul_le_mul (hf n) (pow_le_pow_left₀ (norm_nonneg x) hx n) (by positivity)
    ((norm_nonneg _).trans (hf n))).trans_eq (by ring)

/-- A coefficient bound gives absolute convergence for `q |x| < 1`. -/
theorem CoeffBound.absConv {f : ℂ⟦X⟧} {M q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hf : CoeffBound f M k q)
    {x : ℂ} (hx : q * ‖x‖ < 1) : AbsConv f x :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (hf.norm_term_le le_rfl)
    ((summable_succ_pow_mul_geometric k (mul_nonneg hq (norm_nonneg x)) hx).mul_left M)

/-! ### The binomial series `(1 - X)^{-a}` -/

/-- The recurrence `bₙ₊₁ = bₙ (a + n) / (n + 1)` for `bₙ = a (a + 1) ⋯ (a + n - 1) / n!`. -/
private theorem multichoose_succ (a : ℝ) (n : ℕ) :
    Ring.multichoose a (n + 1) = Ring.multichoose a n * ((a + n) / (n + 1)) := by
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (n + 1)
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h0 h1
  rw [ascPochhammer_succ_eval, ← h0, Nat.factorial_succ] at h1
  push_cast at h1
  field_simp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (by linear_combination h1)

private theorem multichoose_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < Ring.multichoose a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [multichoose_succ]; positivity

private theorem multichoose_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ Ring.multichoose a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [multichoose_succ]; positivity

private theorem multichoose_half_le_one (n : ℕ) : Ring.multichoose (1 / 2 : ℝ) n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [multichoose_succ]
    exact (mul_le_of_le_one_right (multichoose_nonneg (by norm_num) n)
      ((div_le_one (by positivity)).mpr (by linarith))).trans ih

/-- The coefficient of `Xⁿ` in `(1 - cX)^{-a}` is `cⁿ a (a + 1) ⋯ (a + n - 1) / n!`. -/
private theorem coeff_rescale_binomialSeries_neg (a : ℝ) (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale (-c) (PowerSeries.binomialSeries ℂ (-a))) =
      c ^ n * ((Ring.multichoose a n : ℝ) : ℂ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, Ring.choose_neg', neg_pow c]
  have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  simp only [Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination c ^ n * ((Ring.multichoose a n : ℝ) : ℂ) * this

/-- The `n`-th term of the power series `(1 + cX)^r` at `x` is that of Mathlib's formal multilinear
series `binomialSeries` at `c x`. -/
private theorem coeff_rescale_binomialSeries_mul_pow (r : ℝ) (c x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.binomialSeries ℂ r)) * x ^ n =
      binomialSeries ℂ (r : ℂ) n fun _ => c * x := by
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, binomialSeries_apply,
    List.ofFn_const, List.prod_replicate, ← Complex.ofReal_choose, mul_pow, Complex.real_smul,
    smul_eq_mul]
  ring

/-- `(1 + X)^r` to the power `m` is `(1 + X)^{mr}`. -/
theorem binomialSeries_pow {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]
    (r : R) (m : ℕ) :
    PowerSeries.binomialSeries A r ^ m = PowerSeries.binomialSeries A ((m : R) * r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add, Nat.cast_succ, add_one_mul]

/-- `(1 + cX)^r` converges absolutely for `|cx| < 1`. -/
theorem absConv_rescale_binomialSeries (r : ℝ) {c x : ℂ} (h : ‖c * x‖ < 1) :
    AbsConv (PowerSeries.rescale c (PowerSeries.binomialSeries ℂ r)) x := by
  refine ((binomialSeries ℂ (r : ℂ)).summable_norm_apply (x := c * x) ?_).congr fun n => by
    rw [coeff_rescale_binomialSeries_mul_pow]
  refine Metric.eball_subset_eball binomialSeries_radius_ge_one ?_
  rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- The value of `(1 + cX)^r` at `x` is the principal power `(1 + cx)^r` for `|cx| < 1`. -/
theorem valueAt_rescale_binomialSeries (r : ℝ) {c x : ℂ} (h : ‖c * x‖ < 1) :
    valueAt (PowerSeries.rescale c (PowerSeries.binomialSeries ℂ r)) x = (1 + c * x) ^ (r : ℂ) := by
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (r : ℂ))).hasSum (y := c * x)
    (by rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one])
  rw [zero_add] at hs
  simpa only [valueAt, coeff_rescale_binomialSeries_mul_pow] using hs.tsum_eq

/-- The square of `(1 - cX)^{-1/2}` is inverse to `1 - cX`. -/
theorem rescale_binomialSeries_neg_half_sq (c : ℂ) :
    PowerSeries.rescale (-c) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)) ^ 2 *
      ((1 - Polynomial.C c * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) = 1 := by
  have h : ((1 - Polynomial.C c * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) =
      PowerSeries.rescale (-c) (PowerSeries.binomialSeries ℂ ((1 : ℕ) : ℝ)) := by
    rw [PowerSeries.binomialSeries_nat]
    simp [PowerSeries.rescale_X, sub_eq_add_neg]
  rw [h, ← map_pow, binomialSeries_pow, ← map_mul, ← PowerSeries.binomialSeries_add]
  norm_num

/-- A series with constant term `1` and square `1` is `1`. -/
theorem eq_one_of_sq_eq_one {f : ℂ⟦X⟧} (h : f ^ 2 = 1) (h0 : PowerSeries.constantCoeff f = 1) :
    f = 1 := by
  rcases mul_self_eq_one_iff.mp ((sq f).symm.trans h) with h1 | h1
  · exact h1
  · rw [h1, map_neg, map_one] at h0
    norm_num at h0

/-! ### Asymptotics of the binomial coefficients -/

/-- `|log (1 + t) - t| ≤ t² / 2` for `t ≥ 0`. -/
private theorem abs_log_one_add_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log (1 + t) - t| ≤ t ^ 2 / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  have h2 : t - t ^ 2 / 2 ≤ 2 * t / (t + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg ht 3]
  have h3 := Real.le_log_one_add_of_nonneg ht
  rw [abs_le]
  constructor <;> nlinarith

private theorem exists_multichoose_asymptotic {a : ℝ} (ha : 0 < a) :
    ∃ L > 0, ∃ K ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |Ring.multichoose a n - L * (n : ℝ) ^ (a - 1)| ≤ K * (n : ℝ) ^ (a - 1) / n := by
  set C := a + a ^ 2 with hC
  have hC0 : 0 < C := by positivity
  let v : ℕ → ℝ := fun n =>
    Real.log (Ring.multichoose a (n + 1)) - (a - 1) * Real.log ((n : ℝ) + 1)
  let g : ℕ → ℝ := fun n => C / ((n : ℝ) + 1)
  have hg : ∀ n, 0 ≤ g n := fun n => by positivity
  have hstep : ∀ n, |v (n + 1) - v n| ≤ g n - g (n + 1) := by
    intro n
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hl : ∀ c > 0, Real.log (1 + c / ((n : ℝ) + 1)) =
        Real.log (c + (n + 1)) - Real.log ((n : ℝ) + 1) := fun c hc => by
      rw [← Real.log_div (by positivity) hm.ne', add_div, div_self hm.ne', add_comm]
    have h1 := abs_le.mp (abs_log_one_add_sub_le (t := a / ((n : ℝ) + 1)) (by positivity))
    have h2 := abs_le.mp (abs_log_one_add_sub_le (t := 1 / ((n : ℝ) + 1)) (by positivity))
    rw [hl a ha] at h1
    rw [hl 1 one_pos] at h2
    have e : v (n + 1) - v n = (Real.log (a + (n + 1)) - Real.log ((n : ℝ) + 1)) -
        a * (Real.log (1 + (n + 1)) - Real.log ((n : ℝ) + 1)) := by
      simp only [v]
      rw [multichoose_succ a (n + 1), Real.log_mul (multichoose_pos ha _).ne' (by positivity)]
      push_cast
      rw [Real.log_div (by positivity) (by positivity), add_comm (1 : ℝ)]
      ring
    have hb : (a / ((n : ℝ) + 1)) ^ 2 / 2 + a * ((1 / ((n : ℝ) + 1)) ^ 2 / 2) ≤
        g n - g (n + 1) := by
      simp only [g]
      push_cast
      have e2 : (a / ((n : ℝ) + 1)) ^ 2 / 2 + a * ((1 / ((n : ℝ) + 1)) ^ 2 / 2) =
          C / (2 * ((n : ℝ) + 1) ^ 2) := by rw [hC]; field_simp; ring
      rw [e2, div_sub_div _ _ hm.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hC0 hm, mul_pos (mul_pos hC0 hm) hm,
        mul_nonneg (mul_pos hC0 hm).le (n.cast_nonneg (α := ℝ))]
    have e3 : a * (1 / ((n : ℝ) + 1)) = a / ((n : ℝ) + 1) := by ring
    have h3 := mul_le_mul_of_nonneg_left h2.1 ha.le
    have h4 := mul_le_mul_of_nonneg_left h2.2 ha.le
    rw [e, abs_le]
    constructor <;> linarith
  have hlo : Monotone (v - g) := monotone_nat_of_le_succ fun n => by
    linarith [(abs_le.mp (hstep n)).1, Pi.sub_apply v g n, Pi.sub_apply v g (n + 1)]
  have hhi : Antitone (v + g) := antitone_nat_of_succ_le fun n => by
    linarith [(abs_le.mp (hstep n)).2, Pi.add_apply v g n, Pi.add_apply v g (n + 1)]
  have hV := hlo.ciSup_mem_iInter_Icc_of_antitone hhi fun n => by
    linarith [hg n, Pi.sub_apply v g n, Pi.add_apply v g n]
  set V := ⨆ n, (v - g) n
  rw [Set.mem_iInter] at hV
  refine ⟨Real.exp V, Real.exp_pos _, Real.exp V * (C * Real.exp C), by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨h1, h2⟩ := hV k
  rw [Pi.sub_apply] at h1
  rw [Pi.add_apply] at h2
  set t := v k - V with ht
  have ht1 : |t| ≤ C / ((k : ℝ) + 1) := by
    rw [abs_le]; constructor <;> linarith [show g k = C / ((k : ℝ) + 1) from rfl]
  have ht2 : |t| ≤ C := ht1.trans (div_le_self hC0.le (by linarith [k.cast_nonneg (α := ℝ)]))
  have e1 : Ring.multichoose a (k + 1) = Real.exp V * Real.exp t * ((k : ℝ) + 1) ^ (a - 1) := by
    rw [← Real.exp_add, ht, add_sub_cancel, Real.rpow_def_of_pos hn, ← Real.exp_add, mul_comm,
      sub_add_cancel, Real.exp_log (multichoose_pos ha _)]
  have e2 : |Real.exp t - 1| ≤ C / ((k : ℝ) + 1) * Real.exp C := by
    have h3 : ‖((Real.exp t - 1 : ℝ) : ℂ)‖ ≤ |t| * Real.exp |t| := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp t 1
    rw [Complex.norm_real] at h3
    exact h3.trans (by gcongr)
  push_cast
  rw [e1, show Real.exp V * Real.exp t * ((k : ℝ) + 1) ^ (a - 1) - Real.exp V *
    ((k : ℝ) + 1) ^ (a - 1) = Real.exp V * ((k : ℝ) + 1) ^ (a - 1) * (Real.exp t - 1) by ring,
    abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq (by ring)

/-! ### Transfer of the singular factor to the coefficients -/

private theorem multichoose_succ_sub (a : ℝ) (n : ℕ) :
    Ring.multichoose a (n + 1) - Ring.multichoose a n = Ring.multichoose (a - 1) (n + 1) := by
  have h := Ring.multichoose_succ_succ (a - 1) n
  rw [sub_add_cancel] at h
  linarith

private theorem multichoose_mono {a : ℝ} (ha : 1 ≤ a) : Monotone (Ring.multichoose a) :=
  monotone_nat_of_le_succ fun n => by
    linarith [multichoose_succ_sub a n, multichoose_nonneg (sub_nonneg.mpr ha) (n + 1)]

private theorem multichoose_sub_one_le {a : ℝ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    Ring.multichoose (a - 1) n ≤ (a - 1) / n * Ring.multichoose a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : Ring.multichoose (a - 1) (m + 1) = (a - 1) / (m + 1 : ℕ) * Ring.multichoose a m := by
    rw [← multichoose_succ_sub, multichoose_succ]; push_cast; field_simp; ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (multichoose_mono ha m.le_succ)
    (div_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))

private theorem abs_multichoose_sub_le {a : ℝ} (ha : 2 ≤ a) {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    |Ring.multichoose a (n - k) - Ring.multichoose a n| ≤ a * k / n * Ring.multichoose a n := by
  have h1 : ∀ j, j ≤ n →
      Ring.multichoose a n - Ring.multichoose a (n - j) ≤ j * Ring.multichoose (a - 1) n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have h3 := multichoose_succ_sub a (n - (j + 1))
      rw [show n - (j + 1) + 1 = n - j by omega] at h3
      have h4 := multichoose_mono (a := a - 1) (by linarith) (Nat.sub_le n j)
      push_cast
      linarith
  have h5 := multichoose_mono (a := a) (by linarith) (Nat.sub_le n k)
  have h6 := multichoose_sub_one_le (a := a) (by linarith) hn
  have h7 := multichoose_nonneg (a := a) (by linarith) n
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  calc _ ≤ k * ((a - 1) / n * Ring.multichoose a n) := (h1 k hk).trans (by gcongr)
    _ ≤ k * (a / n * Ring.multichoose a n) := by gcongr; linarith
    _ = _ := by ring

/-- If `a ≥ 2`, `n ≥ 1` and `k |hₖ| ≤ uₖ` for a summable `u`, then the coefficient of `Xⁿ` in
`h (1 - X)^{-a}` differs from `h(1) bₙ`, where `bₙ` is that of `(1 - X)^{-a}`, by at most
`a (∑ₖ uₖ) bₙ / n`. -/
private theorem norm_coeff_mul_binomialSeries_sub_le {h : ℂ⟦X⟧} {a : ℝ} (ha : 2 ≤ a) {u : ℕ → ℝ}
    (hu : Summable u) (hhu : ∀ k : ℕ, (k : ℝ) * ‖PowerSeries.coeff k h‖ ≤ u k) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (h * PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℂ (-a))) -
      valueAt h 1 * ((Ring.multichoose a n : ℝ) : ℂ)‖ ≤
        a * (∑' k, u k) / n * Ring.multichoose a n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbn := multichoose_nonneg (a := a) (by linarith) n
  have hs : Summable fun k => PowerSeries.coeff k h :=
    .of_norm_bounded_eventually_nat hu <| (eventually_ge_atTop 1).mono fun k hk =>
      (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hk)).trans (hhu k)
  let f : ℕ → ℂ := fun k =>
    if k ≤ n then PowerSeries.coeff k h * ((Ring.multichoose a (n - k) : ℝ) : ℂ) else 0
  have hf : HasSum f (PowerSeries.coeff n
      (h * PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℂ (-a)))) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [sum_congr rfl (g := f) fun k hk => ?_]
    · exact hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)
    · rw [coeff_rescale_binomialSeries_neg, one_pow, one_mul]
      exact (ite_eq_left (by rw [mem_range] at hk; omega)).symm
  have hg : HasSum (fun k => PowerSeries.coeff k h * ((Ring.multichoose a n : ℝ) : ℂ))
      (valueAt h 1 * ((Ring.multichoose a n : ℝ) : ℂ)) := by
    simpa [valueAt] using hs.hasSum.mul_right ((Ring.multichoose a n : ℝ) : ℂ)
  rw [← (hf.sub hg).tsum_eq]
  refine (tsum_of_norm_bounded (hu.hasSum.mul_left (a / n * Ring.multichoose a n))
    fun k => ?_).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hhu k) (by positivity))
  by_cases hk : k ≤ n
  · simp only [f, ite_eq_left hk]
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (abs_multichoose_sub_le ha hk hn)
      (norm_nonneg _)).trans_eq (by ring)
  · simp only [f, ite_eq_right hk]
    rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hbn]
    have h1 : (1 : ℝ) ≤ a / n * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn']
      nlinarith [show (n : ℝ) ≤ k by exact_mod_cast (not_le.mp hk).le]
    exact (le_mul_of_one_le_left (by positivity) h1).trans_eq (by ring)

/-! ### Inverse square roots of polynomials -/

private theorem coeffBound_rescale_binomialSeries {z : ℂ} {R : ℝ} (hR : 0 < R) (hz : R ≤ ‖z‖) :
    CoeffBound (PowerSeries.rescale (-z⁻¹) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ))) 1 0
      R⁻¹ := by
  intro n
  have h := multichoose_nonneg (a := 1 / 2) (by norm_num) n
  rw [coeff_rescale_binomialSeries_neg, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg h, pow_zero, mul_one, one_mul]
  exact (mul_le_of_le_one_right (by positivity) (multichoose_half_le_one n)).trans (by gcongr)

/-- A root `z ≠ 0` of `F ≠ 0` gives `F = (1 - X / z) G` with `deg G + 1 = deg F`. -/
theorem exists_eq_one_sub_mul {F : ℂ[X]} {z : ℂ} (hz : F.IsRoot z) (hz0 : z ≠ 0) (hF : F ≠ 0) :
    ∃ G : ℂ[X], F = (1 - Polynomial.C z⁻¹ * Polynomial.X) * G ∧ G.natDegree + 1 = F.natDegree := by
  obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  refine ⟨Polynomial.C (-z) * G, ?_, ?_⟩
  · have : (Polynomial.C z⁻¹ : ℂ[X]) * Polynomial.C z = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hz0, Polynomial.C_1]
    rw [hG, Polynomial.C_neg]
    linear_combination (-(Polynomial.X * G)) * this
  · have hG0 : G ≠ 0 := by
      rintro rfl
      exact hF (by rw [hG, mul_zero])
    rw [hG, Polynomial.natDegree_C_mul (neg_ne_zero.mpr hz0),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hG0, Polynomial.natDegree_X_sub_C,
      add_comm]

/-- If `F(0) = 1` and `F` has no root in `|z| < R`, then the coefficients of `F^{-1/2}` have
absolute value at most `(n + 1)ᵈ R⁻ⁿ`, where `d` is the degree of `F`. -/
theorem exists_inv_sqrt {R : ℝ} (hR : 0 < R) {F : ℂ[X]} (h0 : F.eval 0 = 1)
    (hroot : ∀ z, F.eval z = 0 → R ≤ ‖z‖) :
    ∃ p : ℂ⟦X⟧, p ^ 2 * (F : ℂ⟦X⟧) = 1 ∧ PowerSeries.constantCoeff p = 1 ∧
      CoeffBound p 1 F.natDegree R⁻¹ := by
  induction hd : F.natDegree generalizing F with
  | zero =>
    have h1 : F = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C] at h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, Polynomial.C_1]
    exact ⟨1, by simp [h1], by simp, CoeffBound.one _ (by positivity)⟩
  | succ d ih =>
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root F (by
      intro h
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le] at hd
      omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Polynomial.IsRoot.def, h0] at hz
      exact one_ne_zero hz
    obtain ⟨G, hfac, hdeg⟩ := exists_eq_one_sub_mul hz hz0 (by rintro rfl; simp at h0)
    obtain ⟨p, hp1, hp2, hp3⟩ := ih (F := G) (by
      have := h0
      rw [hfac, Polynomial.eval_mul] at this
      simpa using this) (fun w hw => hroot w (by rw [hfac, Polynomial.eval_mul, hw, mul_zero]))
      (by omega)
    refine ⟨p * PowerSeries.rescale (-z⁻¹) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)),
      ?_, ?_, ?_⟩
    · rw [hfac, mul_comm _ G, Polynomial.coe_mul, mul_pow, mul_mul_mul_comm, hp1, one_mul]
      exact rescale_binomialSeries_neg_half_sq z⁻¹
    · rw [map_mul, hp2, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_rescale_binomialSeries_neg]
      simp
    · have := hp3.mul (by positivity) zero_le_one zero_le_one
        (coeffBound_rescale_binomialSeries hR (hroot z hz))
      simpa using this

/-! ### Lipschitz bound inside the disc of convergence -/

private theorem norm_pow_sub_pow_mul_le {x z : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖x ^ n - z ^ n‖ * R ≤ n * R ^ n * ‖x - z‖ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - z ^ (n + 1) = x * (x ^ n - z ^ n) + z ^ n * (x - z) := by ring
    have h1 : ‖z ^ n‖ ≤ R ^ n := by rw [norm_pow]; gcongr
    calc ‖x ^ (n + 1) - z ^ (n + 1)‖ * R
        ≤ (‖x‖ * ‖x ^ n - z ^ n‖ + ‖z ^ n‖ * ‖x - z‖) * R := by
          rw [e]; gcongr
          exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ = ‖x‖ * (‖x ^ n - z ^ n‖ * R) + ‖z ^ n‖ * ‖x - z‖ * R := by ring
      _ ≤ R * (n * R ^ n * ‖x - z‖) + R ^ n * ‖x - z‖ * R := by gcongr
      _ = _ := by push_cast; ring

private theorem CoeffBound.lipschitz {f : ℂ⟦X⟧} {M q R : ℝ} {k : ℕ} (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hf : CoeffBound f M k q) (hR : 0 < R) (hqR : q * R < 1) {x z : ℂ} (hx : ‖x‖ ≤ R)
    (hz : ‖z‖ ≤ R) : ‖valueAt f x - valueAt f z‖ ≤
      (M / R * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * (q * R) ^ n) * ‖x - z‖ := by
  have hxs := (hf.absConv hq (x := x) (lt_of_le_of_lt (by gcongr) hqR)).summable
  have hzs := (hf.absConv hq (x := z) (lt_of_le_of_lt (by gcongr) hqR)).summable
  unfold valueAt
  rw [← hxs.tsum_sub hzs]
  have hsum := (summable_succ_pow_mul_geometric (k + 1) (mul_nonneg hq hR.le) hqR).mul_left
      (M / R * ‖x - z‖)
  refine (tsum_of_norm_bounded hsum.hasSum fun n => ?_).trans (le_of_eq ?_)
  · rw [← mul_sub, norm_mul]
    have h1 := norm_pow_sub_pow_mul_le hx hz n
    rw [← le_div_iff₀ hR] at h1
    refine (mul_le_mul (hf n) h1 (norm_nonneg _) ((norm_nonneg _).trans (hf n))).trans ?_
    calc _ ≤ (M * ((n : ℝ) + 1) ^ k * q ^ n) * (((n : ℝ) + 1) * R ^ n * ‖x - z‖ / R) := by
          gcongr; linarith
      _ = _ := by rw [mul_pow, pow_succ]; ring
  · rw [tsum_mul_left]; ring

/-! ### The singular expansion of a family `H(x) (1 - x / ρ)^{-a}` -/

/-- Singular expansion and coefficient asymptotics, uniform for `y` near `1`, of a family
`∑ₙ cₙ(y) xⁿ = H_y(x) (1 - x / ρ(y))^{-a}` with `a ≥ 2`. Here `cₙ` and `ρ` are holomorphic on an
open set `U ∋ 1`, on which `Re ρ(y) > 0` and `|ρ(y)| ≤ R`; the coefficients of `H_y` are at most
`M (n + 1)ᵏ qⁿ` with `q R < 1` for all `y ∈ U`; and `H_1(ρ(1)) ≠ 0`. -/
theorem uniform_expansion {U : Set ℂ} (hU : IsOpen U) (h1 : (1 : ℂ) ∈ U) {cf : ℕ → ℂ → ℂ}
    (hcf : ∀ n, DifferentiableOn ℂ (cf n) U) {ρ : ℂ → ℂ} (hρ : DifferentiableOn ℂ ρ U) {R q : ℝ}
    (hR : 0 < R) (hq : 0 ≤ q) (hqR : q * R < 1) (hρR : ∀ y ∈ U, ‖ρ y‖ ≤ R)
    (hρre : ∀ y ∈ U, 0 < (ρ y).re) {a : ℝ} (ha : 2 ≤ a) {M : ℝ} {k : ℕ} (hM : 0 ≤ M) {H : ℂ → ℂ⟦X⟧}
    (hH : ∀ y ∈ U, PowerSeries.mk (fun n => cf n y) =
      H y * PowerSeries.rescale (-(ρ y)⁻¹) (PowerSeries.binomialSeries ℂ (-a)))
    (hHb : ∀ y ∈ U, CoeffBound (H y) M k q) (hH0 : valueAt (H 1) (ρ 1) ≠ 0) :
    ∃ V ⊆ U, V ∈ 𝓝 (1 : ℂ) ∧ ∃ δ c : ℂ → ℂ, AnalyticAt ℂ δ 1 ∧ δ 1 ≠ 0 ∧
      (∀ ε > 0, ∃ η > 0, ∀ y ∈ V, ∀ x : ℂ, ‖x‖ < ‖ρ y‖ → ‖x - ρ y‖ < η →
        ‖(∑' n, cf n y * x ^ n) * (ρ y - x) ^ (a : ℂ) - δ y‖ ≤ ε * ‖δ y‖) ∧
      ContinuousOn c V ∧ (∀ y ∈ V, c y ≠ 0) ∧
      ∃ K : ℝ, ∀ y ∈ V, ∀ n : ℕ, 1 ≤ n →
        ‖cf n y - c y * (((n : ℝ) ^ (a - 1) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ ≤
          K * ‖c y * (((n : ℝ) ^ (a - 1) : ℝ) : ℂ) * (ρ y)⁻¹ ^ n‖ / n := by
  have hρ0 : ∀ y ∈ U, ρ y ≠ 0 := fun y hy h => by
    have := hρre y hy
    rw [h] at this
    simp at this
  -- the regular factor at the singularity
  let κ : ℂ → ℂ := fun y => valueAt (H y) (ρ y)
  have hHd : ∀ n, DifferentiableOn ℂ (fun y => PowerSeries.coeff n (H y)) U := by
    intro n
    refine DifferentiableOn.congr (f := fun y => ∑ p ∈ antidiagonal n, cf p.1 y *
      ((-(ρ y)⁻¹) ^ p.2 * PowerSeries.coeff p.2 (PowerSeries.binomialSeries ℂ a))) ?_ fun y hy => ?_
    · exact .fun_sum fun p _ => (hcf _).mul (((hρ.inv hρ0).neg.pow _).mul_const _)
    · have h2 : H y = PowerSeries.mk (fun n => cf n y) *
          PowerSeries.rescale (-(ρ y)⁻¹) (PowerSeries.binomialSeries ℂ a) := by
        rw [hH y hy, mul_assoc, ← map_mul, ← PowerSeries.binomialSeries_add, neg_add_cancel,
          PowerSeries.binomialSeries_zero, map_one, mul_one]
      simp only [h2, PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  have hκd : DifferentiableOn ℂ κ U := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_succ_pow_mul_geometric k (mul_nonneg hq hR.le) hqR).mul_left M)
    (fun n => (hHd n).mul (hρ.pow n)) hU fun n y hy => (hHb y hy).norm_term_le (hρR y hy) n
  have hκa : AnalyticAt ℂ κ 1 := hκd.analyticAt (hU.mem_nhds h1)
  have hκ1 : κ 1 ≠ 0 := hH0
  -- the neighbourhood
  set κ₀ := ‖κ 1‖ / 2 with hκ₀
  have hκ₀pos : 0 < κ₀ := by have := norm_pos_iff.mpr hκ1; positivity
  let V : Set ℂ := U ∩ {y | κ₀ < ‖κ y‖}
  have hVU : V ⊆ U := Set.inter_subset_left
  have hVn : V ∈ 𝓝 (1 : ℂ) := by
    refine inter_mem (hU.mem_nhds h1) ?_
    have h4 : ContinuousAt (fun y => ‖κ y‖) 1 := hκa.continuousAt.norm
    exact h4.eventually (lt_mem_nhds (by rw [hκ₀]; have := norm_pos_iff.mpr hκ1; linarith))
  obtain ⟨L, hL, K₁, hK₁, hasy⟩ := exists_multichoose_asymptotic (a := a) (by linarith)
  have hρa : AnalyticAt ℂ ρ 1 := hρ.analyticAt (hU.mem_nhds h1)
  have hslit : ∀ y ∈ U, ρ y ∈ Complex.slitPlane := fun y hy => Or.inl (hρre y hy)
  refine ⟨V, hVU, hVn, fun y => κ y * ρ y ^ (a : ℂ), fun y => κ y * L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hκa.mul (hρa.cpow analyticAt_const (hslit 1 h1))
  · exact mul_ne_zero hκ1 (by rw [Complex.cpow_ne_zero_iff]; exact Or.inl (hρ0 1 h1))
  · intro ε hε
    set Λ := M / R * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * (q * R) ^ n with hΛ
    have hΛ0 : 0 ≤ Λ := by
      refine mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)
    refine ⟨ε * κ₀ / (Λ + 1), by positivity, fun y hy x hx hxη => ?_⟩
    have hyU := hVU hy
    have hρn : 0 < ‖ρ y‖ := norm_pos_iff.mpr (hρ0 y hyU)
    have hxR : ‖x‖ ≤ R := hx.le.trans (hρR y hyU)
    have hw : ‖-(ρ y)⁻¹ * x‖ < 1 := by
      rw [norm_mul, norm_neg, norm_inv, inv_mul_lt_iff₀ hρn, mul_one]; exact hx
    have hval : (∑' n, cf n y * x ^ n) =
        valueAt (H y) x * (1 + -(ρ y)⁻¹ * x) ^ (-(a : ℂ)) := by
      have h5 : (∑' n, cf n y * x ^ n) = valueAt (PowerSeries.mk fun n => cf n y) x := by
        simp [valueAt]
      rw [h5, hH y hyU, valueAt_mul ((hHb y hyU).absConv hq (lt_of_le_of_lt (by gcongr) hqR))
        (absConv_rescale_binomialSeries _ hw), valueAt_rescale_binomialSeries _ hw,
        Complex.ofReal_neg]
    have hw' : 0 < (1 + -(ρ y)⁻¹ * x).re := by
      have h11 := abs_lt.mp ((Complex.abs_re_le_norm (-(ρ y)⁻¹ * x)).trans_lt hw)
      rw [Complex.add_re, Complex.one_re]
      linarith [h11.1]
    have hcp : (1 + -(ρ y)⁻¹ * x) ^ (-(a : ℂ)) * (ρ y - x) ^ (a : ℂ) = ρ y ^ (a : ℂ) := by
      have e : ρ y - x = ρ y * (1 + -(ρ y)⁻¹ * x) := by
        rw [mul_add, mul_one, neg_mul, mul_neg, mul_inv_cancel_left₀ (hρ0 y hyU), sub_eq_add_neg]
      have a1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hρre y hyU)))
      have a2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw'))
      have h12 : (1 + -(ρ y)⁻¹ * x) ^ (a : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl fun h => by rw [h] at hw'; simp at hw')
      rw [e, Complex.mul_cpow ⟨by linarith, by linarith⟩, Complex.cpow_neg, mul_left_comm,
        inv_mul_cancel₀ h12, mul_one]
    have hLip := (hHb y hyU).lipschitz hq hM hR hqR hxR (hρR y hyU)
    rw [← hΛ] at hLip
    rw [hval, mul_assoc, hcp, ← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine hLip.trans ?_
    have h6 : κ₀ ≤ ‖κ y‖ := hy.2.le
    calc Λ * ‖x - ρ y‖ ≤ (Λ + 1) * (ε * κ₀ / (Λ + 1)) := by gcongr; linarith
      _ = ε * κ₀ := by field_simp
      _ ≤ ε * ‖κ y‖ := by gcongr
  · exact (hκd.continuousOn.mono hVU).mul continuousOn_const
  · intro y hy
    refine mul_ne_zero (fun h => ?_) (by exact_mod_cast hL.ne')
    have h6 : κ₀ < ‖κ y‖ := hy.2
    rw [h, norm_zero] at h6
    linarith
  · set S := ∑' n : ℕ, M * (((n : ℝ) + 1) ^ (k + 1) * (q * R) ^ n) with hS
    have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
    refine ⟨(a * S * (L + K₁) / κ₀ + K₁) / L, fun y hy n hn => ?_⟩
    have hyU := hVU hy
    have hρn : 0 < ‖ρ y‖ := norm_pos_iff.mpr (hρ0 y hyU)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hκy : κ₀ ≤ ‖κ y‖ := hy.2.le
    set P : ℝ := (n : ℝ) ^ (a - 1) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos hn' _
    -- normalise the singularity to `1`
    let G : ℂ⟦X⟧ := PowerSeries.rescale (ρ y) (H y)
    have hG : PowerSeries.rescale (ρ y) (PowerSeries.mk fun n => cf n y) =
        G * PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℂ (-a)) := by
      rw [hH y hyU, map_mul, PowerSeries.rescale_rescale, neg_mul, inv_mul_cancel₀ (hρ0 y hyU)]
    have hGn : ∀ j : ℕ, (j : ℝ) * ‖PowerSeries.coeff j G‖ ≤
        M * (((j : ℝ) + 1) ^ (k + 1) * (q * R) ^ j) := by
      intro j
      rw [PowerSeries.coeff_rescale, mul_comm (ρ y ^ j)]
      calc _ ≤ ((j : ℝ) + 1) * (M * (((j : ℝ) + 1) ^ k * (q * R) ^ j)) :=
            mul_le_mul (by linarith) ((hHb y hyU).norm_term_le (hρR y hyU) j) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have htr := norm_coeff_mul_binomialSeries_sub_le ha
      ((summable_succ_pow_mul_geometric (k + 1) (mul_nonneg hq hR.le) hqR).mul_left M) hGn hn
    have hevG : valueAt G 1 = κ y := by simp only [G, κ]; rw [valueAt_rescale, mul_one]
    rw [← hG, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, hevG, ← hS] at htr
    have hbcn := hasy n hn
    rw [← hP] at hbcn
    have hbcle : Ring.multichoose a n ≤ (L + K₁) * P := by
      have h7 := (abs_le.mp hbcn).2
      have h8 : K₁ * P / n ≤ K₁ * P := div_le_self (by positivity) (by exact_mod_cast hn)
      linarith
    -- the estimate after multiplying by `ρ(y)ⁿ`
    have hmain : ‖ρ y ^ n * cf n y - κ y * L * (P : ℂ)‖ ≤
        ((a * S * (L + K₁) / κ₀ + K₁) / L) * (‖κ y‖ * L * P) / n := by
      have h9 : ρ y ^ n * cf n y - κ y * L * (P : ℂ) =
          (ρ y ^ n * cf n y - κ y * ((Ring.multichoose a n : ℝ) : ℂ)) +
            κ y * ((Ring.multichoose a n - L * P : ℝ) : ℂ) := by
        push_cast; ring
      rw [h9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (κ y), Complex.norm_real, Real.norm_eq_abs]
      calc ‖ρ y ^ n * cf n y - κ y * ((Ring.multichoose a n : ℝ) : ℂ)‖ +
            ‖κ y‖ * |Ring.multichoose a n - L * P|
          ≤ a * S / n * ((L + K₁) * P) + ‖κ y‖ * (K₁ * P / n) := by
            gcongr
            exact htr.trans (by gcongr)
        _ ≤ a * S / n * ((L + K₁) * P) * (‖κ y‖ / κ₀) + ‖κ y‖ * (K₁ * P / n) := by
            have h10 : 1 ≤ ‖κ y‖ / κ₀ := by rw [le_div_iff₀ hκ₀pos, one_mul]; exact hκy
            exact add_le_add (le_mul_of_one_le_right (by positivity) h10) le_rfl
        _ = _ := by field_simp
    have hρpow : ρ y ^ n * (ρ y)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hρ0 y hyU), one_pow]
    have e1 : cf n y - κ y * L * (P : ℂ) * (ρ y)⁻¹ ^ n =
        (ρ y ^ n * cf n y - κ y * L * (P : ℂ)) * (ρ y)⁻¹ ^ n := by
      linear_combination (-cf n y) * hρpow
    rw [e1, norm_mul, norm_mul (κ y * L * (P : ℂ)), norm_mul (κ y * L), norm_mul (κ y),
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le, Real.norm_of_nonneg hP0.le]
    calc ‖ρ y ^ n * cf n y - κ y * L * (P : ℂ)‖ * ‖(ρ y)⁻¹ ^ n‖
        ≤ ((a * S * (L + K₁) / κ₀ + K₁) / L) * (‖κ y‖ * L * P) / n * ‖(ρ y)⁻¹ ^ n‖ := by
          gcongr
      _ = _ := by ring

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal
