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

private theorem AbsConv.neg {f : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) : AbsConv (-f) x := by
  simpa [AbsConv] using hf

private theorem valueAt_neg (f : ℂ⟦X⟧) (x : ℂ) : valueAt (-f) x = -valueAt f x := by
  simp [valueAt, tsum_neg]

/-- The difference of two absolutely convergent series converges absolutely. -/
theorem AbsConv.sub {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    AbsConv (f - g) x := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- The value of a difference is the difference of the values. -/
theorem valueAt_sub {f g : ℂ⟦X⟧} {x : ℂ} (hf : AbsConv f x) (hg : AbsConv g x) :
    valueAt (f - g) x = valueAt f x - valueAt g x := by
  rw [sub_eq_add_neg, valueAt_add hf hg.neg, valueAt_neg, sub_eq_add_neg]

/-- Absolute convergence at `x` gives absolute convergence at each `z` with `|z| ≤ |x|`. -/
theorem AbsConv.of_norm_le {f : ℂ⟦X⟧} {x z : ℂ} (hf : AbsConv f x) (h : ‖z‖ ≤ ‖x‖) :
    AbsConv f z := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  gcongr

private theorem absConv_rescale_iff {f : ℂ⟦X⟧} {c x : ℂ} :
    AbsConv (PowerSeries.rescale c f) x ↔ AbsConv f (c * x) := by
  unfold AbsConv
  simp only [PowerSeries.coeff_rescale, mul_pow]
  refine summable_congr fun n => ?_
  congr 1; ring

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
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖t‖ < 1 by rwa [Real.norm_of_nonneg ht0])
  rcases eq_or_lt_of_le ht0 with h0 | h0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    rw [← h0, zero_pow (by simpa using hn), mul_zero]
  · have h2 := ((summable_nat_add_iff 1).mpr h).mul_left t⁻¹
    refine h2.congr fun n => ?_
    push_cast
    rw [pow_succ]
    field_simp

/-- A coefficient bound gives absolute convergence for `q |x| < 1`. -/
theorem CoeffBound.absConv {f : ℂ⟦X⟧} {M q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hf : CoeffBound f M k q)
    {x : ℂ} (hx : q * ‖x‖ < 1) : AbsConv f x := by
  have h := (summable_succ_pow_mul_geometric k (mul_nonneg hq (norm_nonneg x)) hx).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖PowerSeries.coeff n f‖ * ‖x‖ ^ n ≤ (M * ((n : ℝ) + 1) ^ k * q ^ n) * ‖x‖ ^ n := by
        gcongr; exact hf n
    _ = _ := by ring

/-! ### The binomial series `(1 - X)^{-a}` -/

/-- The coefficient of `Xⁿ` in `(1 - X)^{-a}`. -/
private noncomputable def binCoeff (a : ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, (a + i) / (i + 1)

private theorem binCoeff_zero (a : ℝ) : binCoeff a 0 = 1 := by simp [binCoeff]

private theorem binCoeff_succ (a : ℝ) (n : ℕ) :
    binCoeff a (n + 1) = binCoeff a n * ((a + n) / (n + 1)) := by
  rw [binCoeff, prod_range_succ, binCoeff]

private theorem binCoeff_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < binCoeff a n := by
  refine prod_pos fun i _ => ?_
  positivity

private theorem choose_neg_eq_binCoeff (a : ℝ) (n : ℕ) :
    Ring.choose (-a) n = (-1) ^ n * binCoeff a n := by
  induction n with
  | zero => simp [binCoeff_zero]
  | succ n ih =>
    have hc : ((n : ℝ) + 1) * Ring.choose (-a) (n + 1) = Ring.choose (-a) n * (-a - n) := by
      simpa [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add] using
        Ring.choose_smul_choose (-a) (Nat.le_succ n)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [hc, ih, binCoeff_succ]
    field_simp
    ring

/-- The series `(1 - X)^{-a}`. -/
private noncomputable def binSeries (a : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (binCoeff a n : ℂ)

private theorem coeff_binSeries (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (binSeries a) = (binCoeff a n : ℂ) := by
  rw [binSeries, PowerSeries.coeff_mk]

private theorem binSeries_eq_rescale (a : ℝ) :
    binSeries a = PowerSeries.rescale (-1 : ℂ) (PowerSeries.binomialSeries ℂ (-a)) := by
  ext n
  rw [coeff_binSeries, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    choose_neg_eq_binCoeff, Complex.real_smul]
  push_cast
  rw [mul_one, ← mul_assoc, ← mul_pow]
  simp

private theorem binSeries_add (a b : ℝ) : binSeries (a + b) = binSeries a * binSeries b := by
  rw [binSeries_eq_rescale, binSeries_eq_rescale, binSeries_eq_rescale, neg_add,
    PowerSeries.binomialSeries_add, map_mul]

private theorem binSeries_zero : binSeries 0 = 1 := by
  rw [binSeries_eq_rescale, neg_zero, PowerSeries.binomialSeries_zero, map_one]

private theorem binSeries_neg_one : binSeries (-1) = 1 - PowerSeries.X := by
  have h := PowerSeries.binomialSeries_nat (R := ℝ) (A := ℂ) 1
  rw [Nat.cast_one, pow_one] at h
  rw [binSeries_eq_rescale, neg_neg, h, map_add, map_one, PowerSeries.rescale_X]
  simp [sub_eq_add_neg]

private theorem binSeries_natCast_mul (a : ℝ) (m : ℕ) : binSeries (m * a) = binSeries a ^ m := by
  induction m with
  | zero => simp [binSeries_zero]
  | succ m ih => rw [pow_succ, ← ih, ← binSeries_add]; push_cast; ring_nf

private theorem binSeries_mul_neg (a : ℝ) : binSeries a * binSeries (-a) = 1 := by
  rw [← binSeries_add, add_neg_cancel, binSeries_zero]

private theorem binSeries_half_sq : binSeries (1 / 2) ^ 2 * (1 - PowerSeries.X) = 1 := by
  rw [← binSeries_neg_one, ← binSeries_natCast_mul, ← binSeries_add]
  norm_num [binSeries_zero]

private theorem binomialSeries_apply_neg (a : ℝ) (w : ℂ) (n : ℕ) :
    (binomialSeries ℂ (-(a : ℂ)) n fun _ => -w) = PowerSeries.coeff n (binSeries a) * w ^ n := by
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, coeff_binSeries,
    ← Complex.ofReal_neg, ← Complex.ofReal_choose, choose_neg_eq_binCoeff, smul_eq_mul, neg_pow w]
  push_cast
  have : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (binCoeff a n : ℂ) * w ^ n * this

private theorem hasSum_binSeries (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n => PowerSeries.coeff n (binSeries a) * w ^ n) ((1 - w) ^ (-(a : ℂ))) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(a : ℂ))).hasSum
    (y := -w) (by
      rw [mem_eball_zero_iff, ← ofReal_norm, norm_neg]
      exact ENNReal.ofReal_lt_one.mpr hw)
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n => (binomialSeries_apply_neg a w n).symm

private theorem absConv_binSeries (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : AbsConv (binSeries a) w := by
  have h := (binomialSeries ℂ (-(a : ℂ))).summable_norm_apply (x := -w) (by
    refine Metric.eball_subset_eball
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -(a : ℂ))).r_le ?_
    rw [mem_eball_zero_iff, ← ofReal_norm, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hw)
  exact h.congr fun n => by rw [binomialSeries_apply_neg]

private theorem valueAt_binSeries (a : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    valueAt (binSeries a) w = (1 - w) ^ (-(a : ℂ)) :=
  (hasSum_binSeries a hw).tsum_eq

private theorem binCoeff_half_le_one (n : ℕ) : binCoeff (1 / 2) n ≤ 1 := by
  refine prod_le_one₀ (fun i _ => by positivity) fun i _ => ?_
  rw [div_le_one (by positivity)]
  linarith

/-- `(1 + X)^r` to the power `m` is `(1 + X)^{mr}`. -/
theorem binomialSeries_pow {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A] [Algebra R A]
    (r : R) (m : ℕ) :
    PowerSeries.binomialSeries A r ^ m = PowerSeries.binomialSeries A ((m : R) * r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← PowerSeries.binomialSeries_add, Nat.cast_succ, add_one_mul]

private theorem rescale_binSeries (a : ℝ) (c : ℂ) : PowerSeries.rescale c (binSeries a) =
    PowerSeries.rescale (-c) (PowerSeries.binomialSeries ℂ (-a)) := by
  rw [binSeries_eq_rescale, PowerSeries.rescale_rescale, neg_one_mul]

/-- `(1 + cX)^r` converges absolutely for `|cx| < 1`. -/
theorem absConv_rescale_binomialSeries (r : ℝ) {c x : ℂ} (h : ‖c * x‖ < 1) :
    AbsConv (PowerSeries.rescale c (PowerSeries.binomialSeries ℂ r)) x := by
  have e := rescale_binSeries (-r) (-c)
  rw [neg_neg, neg_neg] at e
  rw [← e, absConv_rescale_iff]
  exact absConv_binSeries _ (by rwa [neg_mul, norm_neg])

/-- The value of `(1 + cX)^r` at `x` is the principal power `(1 + cx)^r` for `|cx| < 1`. -/
theorem valueAt_rescale_binomialSeries (r : ℝ) {c x : ℂ} (h : ‖c * x‖ < 1) :
    valueAt (PowerSeries.rescale c (PowerSeries.binomialSeries ℂ r)) x = (1 + c * x) ^ (r : ℂ) := by
  have e := rescale_binSeries (-r) (-c)
  rw [neg_neg, neg_neg] at e
  rw [← e, valueAt_rescale, valueAt_binSeries _ (by rwa [neg_mul, norm_neg])]
  push_cast
  rw [neg_neg, neg_mul, sub_neg_eq_add]

/-- The square of `(1 - cX)^{-1/2}` is inverse to `1 - cX`. -/
theorem rescale_binomialSeries_neg_half_sq (c : ℂ) :
    PowerSeries.rescale (-c) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)) ^ 2 *
      ((1 - Polynomial.C c * Polynomial.X : ℂ[X]) : ℂ⟦X⟧) = 1 := by
  have h := congrArg (PowerSeries.rescale c) binSeries_half_sq
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, rescale_binSeries] at h
  rw [← h]
  push_cast
  rfl

/-- A series with constant term `1` and square `1` is `1`. -/
theorem eq_one_of_sq_eq_one {f : ℂ⟦X⟧} (h : f ^ 2 = 1) (h0 : PowerSeries.constantCoeff f = 1) :
    f = 1 := by
  rcases mul_self_eq_one_iff.mp ((sq f).symm.trans h) with h1 | h1
  · exact h1
  · rw [h1, map_neg, map_one] at h0
    norm_num at h0

/-! ### Asymptotics of the binomial coefficients -/

private theorem abs_log_sub_mul_log_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (1 + a / n) - a * Real.log (1 + 1 / n)| ≤ (a + a ^ 2) / 2 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ t : ℝ, 0 ≤ t → t - t ^ 2 / 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
    intro t ht
    constructor
    · refine le_trans ?_ (Real.le_log_one_add_of_nonneg ht)
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg ht 3]
    · have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
      linarith
  obtain ⟨h1, h2⟩ := key (a / n) (by positivity)
  obtain ⟨h3, h4⟩ := key (1 / n) (by positivity)
  have e1 : (a / n) ^ 2 / 2 = a ^ 2 / 2 / (n : ℝ) ^ 2 := by field_simp
  have e2 : a * ((1 / n) ^ 2 / 2) = a / 2 / (n : ℝ) ^ 2 := by field_simp
  have e3 : a * (1 / n) = a / n := by ring
  have h5 := mul_le_mul_of_nonneg_left h3 ha.le
  have h6 := mul_le_mul_of_nonneg_left h4 ha.le
  have p1 : 0 ≤ a ^ 2 / 2 / (n : ℝ) ^ 2 := by positivity
  have p2 : 0 ≤ a / 2 / (n : ℝ) ^ 2 := by positivity
  have e4 : (a + a ^ 2) / 2 / (n : ℝ) ^ 2 = a / 2 / (n : ℝ) ^ 2 + a ^ 2 / 2 / (n : ℝ) ^ 2 := by ring
  rw [mul_sub, e2, e3] at h5
  rw [e3] at h6
  rw [e1] at h1
  rw [abs_le, e4]
  constructor <;> linarith

private theorem exists_binCoeff_asymptotic {a : ℝ} (ha : 0 < a) :
    ∃ L > 0, ∃ K ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |binCoeff a n - L * (n : ℝ) ^ (a - 1)| ≤ K * (n : ℝ) ^ (a - 1) / n := by
  set C := (a + a ^ 2) / 2 with hC
  have hC0 : 0 < C := by positivity
  let v : ℕ → ℝ := fun n => Real.log (binCoeff a (n + 1)) - (a - 1) * Real.log ((n : ℝ) + 1)
  have hstep : ∀ n, |v (n + 1) - v n| ≤ C / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have h := abs_log_sub_mul_log_le ha (n := n + 1) (by omega)
    push_cast at h
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : v (n + 1) - v n =
        Real.log (1 + a / ((n : ℝ) + 1)) - a * Real.log (1 + 1 / ((n : ℝ) + 1)) := by
      have h1 : 1 + a / ((n : ℝ) + 1) = (a + ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by field_simp; ring
      have h2 : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by field_simp
      simp only [v]
      rw [binCoeff_succ a (n + 1), Real.log_mul (binCoeff_pos ha _).ne' (by positivity), h1, h2,
        Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
      push_cast
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    rw [e]
    exact h
  have hsq : ∀ n : ℕ, C / ((n : ℝ) + 1) ^ 2 ≤
      2 * C / ((n : ℝ) + 1) - 2 * C / ((n : ℝ) + 1 + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_sub_div _ _ hn.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hC0 hn, mul_nonneg hC0.le (n.cast_nonneg (α := ℝ)),
      mul_nonneg (mul_nonneg hC0.le (n.cast_nonneg (α := ℝ))) hn.le]
  let lo : ℕ → ℝ := fun n => v n - 2 * C / ((n : ℝ) + 1)
  let hi : ℕ → ℝ := fun n => v n + 2 * C / ((n : ℝ) + 1)
  have hlo : Monotone lo := by
    refine monotone_nat_of_le_succ fun n => ?_
    have h1 := (abs_le.mp (hstep n)).1
    have h2 := hsq n
    simp only [lo]
    push_cast
    linarith
  have hhi : Antitone hi := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 := (abs_le.mp (hstep n)).2
    have h2 := hsq n
    simp only [hi]
    push_cast
    linarith
  have hle : lo ≤ hi := by
    intro n
    simp only [lo, hi]
    have : 0 ≤ 2 * C / ((n : ℝ) + 1) := by positivity
    linarith
  have hV := hlo.ciSup_mem_iInter_Icc_of_antitone hhi hle
  set V := ⨆ n, lo n
  rw [Set.mem_iInter] at hV
  refine ⟨Real.exp V, Real.exp_pos _, Real.exp V * (2 * C * Real.exp (2 * C)), by positivity, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨h1, h2⟩ := hV k
  simp only [lo, hi] at h1 h2
  set t := v k - V with ht
  have ht1 : |t| ≤ 2 * C / ((k : ℝ) + 1) := by rw [abs_le]; constructor <;> linarith
  have ht2 : |t| ≤ 2 * C := ht1.trans (by
    rw [div_le_iff₀ hn]; nlinarith [mul_nonneg hC0.le (k.cast_nonneg (α := ℝ))])
  have e1 : binCoeff a (k + 1) = Real.exp V * Real.exp t * ((k : ℝ) + 1) ^ (a - 1) := by
    rw [← Real.exp_add, ht, add_sub_cancel, Real.rpow_def_of_pos hn, ← Real.exp_add]
    simp only [v]
    rw [show Real.log (binCoeff a (k + 1)) - (a - 1) * Real.log ((k : ℝ) + 1) +
      Real.log ((k : ℝ) + 1) * (a - 1) = Real.log (binCoeff a (k + 1)) by ring,
      Real.exp_log (binCoeff_pos ha _)]
  have e2 : |Real.exp t - 1| ≤ 2 * C / ((k : ℝ) + 1) * Real.exp (2 * C) := by
    have h3 : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
      have h4 := Real.add_one_le_exp t
      have h5 := Real.add_one_le_exp (-t)
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
        have h6 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos t]
      · have h7 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr h
        rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
        have h8 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        nlinarith
    refine h3.trans (mul_le_mul ht1 (Real.exp_le_exp.mpr ht2) (Real.exp_pos _).le (by positivity))
  push_cast
  rw [e1, show Real.exp V * Real.exp t * ((k : ℝ) + 1) ^ (a - 1) - Real.exp V *
    ((k : ℝ) + 1) ^ (a - 1) = Real.exp V * ((k : ℝ) + 1) ^ (a - 1) * (Real.exp t - 1) by ring,
    abs_mul, abs_of_pos (by positivity)]
  calc Real.exp V * ((k : ℝ) + 1) ^ (a - 1) * |Real.exp t - 1|
      ≤ Real.exp V * ((k : ℝ) + 1) ^ (a - 1) * (2 * C / ((k : ℝ) + 1) * Real.exp (2 * C)) := by
        gcongr
    _ = _ := by ring

/-! ### Transfer of the singular factor to the coefficients -/

private theorem binCoeff_succ_sub (a : ℝ) (n : ℕ) :
    binCoeff a (n + 1) - binCoeff a n = binCoeff (a - 1) (n + 1) := by
  induction n with
  | zero => simp [binCoeff]
  | succ n ih =>
    have h : binCoeff a (n + 1) = binCoeff (a - 1) (n + 1) + binCoeff a n := by linarith
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have e1 := binCoeff_succ a n
    rw [binCoeff_succ (a - 1) (n + 1), binCoeff_succ a (n + 1), ← ih, e1]
    push_cast
    field_simp
    ring

private theorem binCoeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ binCoeff a n :=
  prod_nonneg fun i _ => by positivity

private theorem binCoeff_mono {a : ℝ} (ha : 1 ≤ a) : Monotone (binCoeff a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h := binCoeff_succ_sub a n
  have := binCoeff_nonneg (a := a - 1) (by linarith) (n + 1)
  linarith

private theorem binCoeff_sub_one_le {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) :
    binCoeff (a - 1) n ≤ (a - 1) / n * binCoeff a n := by
  have key : ∀ m : ℕ, binCoeff (a - 1) m * (a - 1 + m) = binCoeff a m * (a - 1) := by
    intro m
    induction m with
    | zero => simp [binCoeff]
    | succ m ih =>
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [binCoeff_succ, binCoeff_succ]
      push_cast
      field_simp
      linear_combination (a + m) * ih
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := key n
  have h2 := binCoeff_nonneg (a := a - 1) (by linarith) n
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  nlinarith

private theorem abs_binCoeff_sub_le {a : ℝ} (ha : 2 ≤ a) {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    |binCoeff a (n - k) - binCoeff a n| ≤ a * k / n * binCoeff a n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ j, j ≤ n → binCoeff a n - binCoeff a (n - j) ≤ j * binCoeff (a - 1) n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have h3 := binCoeff_succ_sub a (n - (j + 1))
      rw [show n - (j + 1) + 1 = n - j by omega] at h3
      have h4 : binCoeff (a - 1) (n - j) ≤ binCoeff (a - 1) n :=
        binCoeff_mono (by linarith) (Nat.sub_le _ _)
      push_cast
      linarith
  have h5 : binCoeff a (n - k) ≤ binCoeff a n := binCoeff_mono (by linarith) (Nat.sub_le _ _)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  refine (h1 k hk).trans ?_
  have h6 := binCoeff_sub_one_le (a := a) (by linarith) hn
  have h7 := binCoeff_nonneg (a := a) (by linarith) n
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  calc (k : ℝ) * binCoeff (a - 1) n ≤ k * ((a - 1) / n * binCoeff a n) := by gcongr
    _ ≤ k * (a / n * binCoeff a n) := by gcongr; linarith
    _ = _ := by ring

private theorem norm_coeff_mul_binSeries_sub_le {h : ℂ⟦X⟧} {a S : ℝ} (ha : 2 ≤ a)
    (hs : Summable fun k : ℕ => (k : ℝ) * ‖PowerSeries.coeff k h‖)
    (hS : ∑' k : ℕ, (k : ℝ) * ‖PowerSeries.coeff k h‖ ≤ S) {n : ℕ} (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n (h * binSeries a) - valueAt h 1 * (binCoeff a n : ℂ)‖ ≤
      a * S / n * binCoeff a n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbn := binCoeff_nonneg (a := a) (by linarith) n
  have hs1 : Summable fun k => ‖PowerSeries.coeff k h‖ := by
    rw [← summable_nat_add_iff 1] at hs ⊢
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    push_cast
    nlinarith [norm_nonneg (PowerSeries.coeff (k + 1) h), k.cast_nonneg (α := ℝ)]
  let f : ℕ → ℂ := fun k => if k ≤ n then PowerSeries.coeff k h * (binCoeff a (n - k) : ℂ) else 0
  have hf : PowerSeries.coeff n (h * binSeries a) = ∑' k, f k := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      tsum_eq_sum (s := range (n + 1))]
    · refine sum_congr rfl fun k hk => ?_
      simp only [f, coeff_binSeries]
      rw [ite_eq_left (by rw [mem_range] at hk; omega)]
    · intro k hk
      simp only [f]
      rw [ite_eq_right (by rw [mem_range] at hk; omega)]
  have hfs : Summable f := summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => by
    simp only [f]; rw [ite_eq_right (by rw [mem_range] at hk; omega)]
  have hev : valueAt h 1 * (binCoeff a n : ℂ) =
      ∑' k, PowerSeries.coeff k h * (binCoeff a n : ℂ) := by
    rw [tsum_mul_right]; simp [valueAt]
  have hgs : Summable fun k => PowerSeries.coeff k h * (binCoeff a n : ℂ) :=
    (Summable.of_norm hs1).mul_right _
  rw [hf, hev, ← hfs.tsum_sub hgs]
  have hb : ∀ k, ‖f k - PowerSeries.coeff k h * (binCoeff a n : ℂ)‖ ≤
      a / n * binCoeff a n * ((k : ℝ) * ‖PowerSeries.coeff k h‖) := by
    intro k
    by_cases hk : k ≤ n
    · simp only [f, ite_eq_left hk]
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc ‖PowerSeries.coeff k h‖ * |binCoeff a (n - k) - binCoeff a n|
          ≤ ‖PowerSeries.coeff k h‖ * (a * k / n * binCoeff a n) := by
            gcongr; exact abs_binCoeff_sub_le ha hk hn
        _ = _ := by ring
    · simp only [f, ite_eq_right hk]
      rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hbn]
      have h1 : (1 : ℝ) ≤ a / n * k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn']
        have : (n : ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
        nlinarith
      calc ‖PowerSeries.coeff k h‖ * binCoeff a n
          = 1 * (‖PowerSeries.coeff k h‖ * binCoeff a n) := by ring
        _ ≤ (a / n * k) * (‖PowerSeries.coeff k h‖ * binCoeff a n) := by gcongr
        _ = _ := by ring
  refine (tsum_of_norm_bounded (hs.mul_left _).hasSum hb).trans ?_
  rw [tsum_mul_left]
  calc a / n * binCoeff a n * ∑' k : ℕ, (k : ℝ) * ‖PowerSeries.coeff k h‖
      ≤ a / n * binCoeff a n * S := by gcongr
    _ = _ := by ring

/-! ### Inverse square roots of polynomials -/

private theorem coeffBound_rescale_binSeries {z : ℂ} {R : ℝ} (hR : 0 < R) (hz : R ≤ ‖z‖) :
    CoeffBound (PowerSeries.rescale z⁻¹ (binSeries (1 / 2))) 1 0 R⁻¹ := by
  intro n
  rw [PowerSeries.coeff_rescale, coeff_binSeries, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (binCoeff_nonneg (by norm_num) n), pow_zero, mul_one, one_mul]
  calc ‖z‖⁻¹ ^ n * binCoeff (1 / 2) n ≤ R⁻¹ ^ n * 1 :=
        mul_le_mul (by gcongr) (binCoeff_half_le_one n) (binCoeff_nonneg (by norm_num) n)
          (by positivity)
    _ = _ := mul_one _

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
    refine ⟨p * PowerSeries.rescale z⁻¹ (binSeries (1 / 2)), ?_, ?_, ?_⟩
    · have h2 := rescale_binomialSeries_neg_half_sq z⁻¹
      rw [← rescale_binSeries] at h2
      rw [hfac, Polynomial.coe_mul]
      linear_combination (PowerSeries.rescale z⁻¹ (binSeries (1 / 2)) ^ 2 *
        ((1 - Polynomial.C z⁻¹ * Polynomial.X : ℂ[X]) : ℂ⟦X⟧)) * hp1 + h2
    · rw [map_mul, hp2, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_rescale, coeff_binSeries, binCoeff_zero]
      simp
    · have := hp3.mul (by positivity) zero_le_one zero_le_one
        (coeffBound_rescale_binSeries hR (hroot z hz))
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
    calc ‖PowerSeries.coeff n f‖ * ‖x ^ n - z ^ n‖
        ≤ (M * ((n : ℝ) + 1) ^ k * q ^ n) * (n * R ^ n * ‖x - z‖ / R) := by
          gcongr; exact hf n
      _ ≤ (M * ((n : ℝ) + 1) ^ k * q ^ n) * (((n : ℝ) + 1) * R ^ n * ‖x - z‖ / R) := by
          gcongr; linarith
      _ = _ := by rw [mul_pow, pow_succ]; ring
  · rw [tsum_mul_left]; ring

/-! ### The singular expansion of a family `H(x) (1 - x / ρ)^{-a}` -/

private theorem rescale_binSeries_mul_neg {ρ : ℂ} (a : ℝ) :
    PowerSeries.rescale ρ⁻¹ (binSeries a) * PowerSeries.rescale ρ⁻¹ (binSeries (-a)) = 1 := by
  rw [← map_mul, binSeries_mul_neg, map_one]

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
  simp only [← rescale_binSeries] at hH
  have hρ0 : ∀ y ∈ U, ρ y ≠ 0 := fun y hy h => by
    have := hρre y hy
    rw [h] at this
    simp at this
  -- the regular factor at the singularity
  let κ : ℂ → ℂ := fun y => valueAt (H y) (ρ y)
  have hHc : ∀ n, ∀ y ∈ U, PowerSeries.coeff n (H y) =
      ∑ p ∈ antidiagonal n, cf p.1 y * ((ρ y)⁻¹ ^ p.2 * (binCoeff (-a) p.2 : ℂ)) := by
    intro n y hy
    have h2 : H y =
        PowerSeries.mk (fun n => cf n y) * PowerSeries.rescale (ρ y)⁻¹ (binSeries (-a)) := by
      rw [hH y hy, mul_assoc, rescale_binSeries_mul_neg, mul_one]
    rw [h2, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, coeff_binSeries]
  have hκd : DifferentiableOn ℂ κ U := by
    have hs := (summable_succ_pow_mul_geometric k (mul_nonneg hq hR.le) hqR).mul_left M
    refine Complex.differentiableOn_tsum_of_summable_norm hs (fun n => ?_) hU fun n y hy => ?_
    · refine DifferentiableOn.mul ?_ (hρ.pow n)
      have h3 : DifferentiableOn ℂ (fun y => ∑ p ∈ antidiagonal n,
          cf p.1 y * ((ρ y)⁻¹ ^ p.2 * (binCoeff (-a) p.2 : ℂ))) U := by
        refine DifferentiableOn.fun_sum fun p _ => ?_
        exact (hcf _).mul (((hρ.inv hρ0).pow _).mul (differentiableOn_const _))
      exact h3.congr fun y hy => hHc n y hy
    · rw [norm_mul, norm_pow, mul_pow]
      calc ‖PowerSeries.coeff n (H y)‖ * ‖ρ y‖ ^ n
          ≤ (M * ((n : ℝ) + 1) ^ k * q ^ n) * R ^ n := by
            gcongr
            · exact hHb y hy n
            · exact hρR y hy
        _ = _ := by ring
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
  obtain ⟨L, hL, K₁, hK₁, hasy⟩ := exists_binCoeff_asymptotic (a := a) (by linarith)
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
    have hw : ‖(ρ y)⁻¹ * x‖ < 1 := by
      rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hρn, mul_one]; exact hx
    have hval : (∑' n, cf n y * x ^ n) = valueAt (H y) x * (1 - (ρ y)⁻¹ * x) ^ (-(a : ℂ)) := by
      have h5 : (∑' n, cf n y * x ^ n) = valueAt (PowerSeries.mk fun n => cf n y) x := by
        simp [valueAt]
      rw [h5, hH y hyU, valueAt_mul ((hHb y hyU).absConv hq (lt_of_le_of_lt (by gcongr) hqR))
        (absConv_rescale_iff.mpr (absConv_binSeries a hw)), valueAt_rescale, valueAt_binSeries a hw]
    have hw' : 0 < (1 - (ρ y)⁻¹ * x).re := by
      have h11 := abs_lt.mp ((Complex.abs_re_le_norm ((ρ y)⁻¹ * x)).trans_lt hw)
      rw [Complex.sub_re, Complex.one_re]
      linarith [h11.2]
    have hcp : (1 - (ρ y)⁻¹ * x) ^ (-(a : ℂ)) * (ρ y - x) ^ (a : ℂ) = ρ y ^ (a : ℂ) := by
      have e : ρ y - x = ρ y * (1 - (ρ y)⁻¹ * x) := by
        rw [mul_sub, mul_one, mul_inv_cancel_left₀ (hρ0 y hyU)]
      have a1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hρre y hyU)))
      have a2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw'))
      have h12 : (1 - (ρ y)⁻¹ * x) ^ (a : ℂ) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]
        exact Or.inl fun h => by rw [h] at hw'; simp at hw'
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
  · set S := M * ∑' n : ℕ, ((n : ℝ) + 1) ^ (k + 1) * (q * R) ^ n with hS
    have hS0 : 0 ≤ S := mul_nonneg hM (tsum_nonneg fun n => by positivity)
    refine ⟨(a * S * (L + K₁) / κ₀ + K₁) / L, fun y hy n hn => ?_⟩
    have hyU := hVU hy
    have hρn : 0 < ‖ρ y‖ := norm_pos_iff.mpr (hρ0 y hyU)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hκy : κ₀ ≤ ‖κ y‖ := hy.2.le
    set P : ℝ := (n : ℝ) ^ (a - 1) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos hn' _
    -- normalise the singularity to `1`
    let G : ℂ⟦X⟧ := PowerSeries.rescale (ρ y) (H y)
    have hG : PowerSeries.rescale (ρ y) (PowerSeries.mk fun n => cf n y) = G * binSeries a := by
      rw [hH y hyU, map_mul, PowerSeries.rescale_rescale, inv_mul_cancel₀ (hρ0 y hyU)]
      simp [G]
    have hGn : ∀ j : ℕ, (j : ℝ) * ‖PowerSeries.coeff j G‖ ≤
        M * (((j : ℝ) + 1) ^ (k + 1) * (q * R) ^ j) := by
      intro j
      rw [PowerSeries.coeff_rescale, norm_mul, norm_pow]
      calc (j : ℝ) * (‖ρ y‖ ^ j * ‖PowerSeries.coeff j (H y)‖)
          ≤ ((j : ℝ) + 1) * (R ^ j * (M * ((j : ℝ) + 1) ^ k * q ^ j)) := by
            gcongr
            · linarith
            · exact hρR y hyU
            · exact hHb y hyU j
        _ = _ := by rw [mul_pow, pow_succ]; ring
    have hsm := (summable_succ_pow_mul_geometric (k + 1) (mul_nonneg hq hR.le) hqR).mul_left M
    have hGs : Summable fun j : ℕ => (j : ℝ) * ‖PowerSeries.coeff j G‖ :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hGn hsm
    have hGS : ∑' j : ℕ, (j : ℝ) * ‖PowerSeries.coeff j G‖ ≤ S := by
      rw [hS, ← tsum_mul_left]
      exact hGs.tsum_le_tsum hGn hsm
    have htr := norm_coeff_mul_binSeries_sub_le (h := G) ha hGs hGS hn
    have hevG : valueAt G 1 = κ y := by simp only [G, κ]; rw [valueAt_rescale, mul_one]
    rw [← hG, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, hevG] at htr
    have hbcn := hasy n hn
    rw [← hP] at hbcn
    have hbcle : binCoeff a n ≤ (L + K₁) * P := by
      have h7 := (abs_le.mp hbcn).2
      have h8 : K₁ * P / n ≤ K₁ * P := div_le_self (by positivity) (by exact_mod_cast hn)
      linarith
    -- the estimate after multiplying by `ρ(y)ⁿ`
    have hmain : ‖ρ y ^ n * cf n y - κ y * L * (P : ℂ)‖ ≤
        ((a * S * (L + K₁) / κ₀ + K₁) / L) * (‖κ y‖ * L * P) / n := by
      have h9 : ρ y ^ n * cf n y - κ y * L * (P : ℂ) =
          (ρ y ^ n * cf n y - κ y * (binCoeff a n : ℂ)) +
            κ y * ((binCoeff a n - L * P : ℝ) : ℂ) := by
        push_cast; ring
      rw [h9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (κ y), Complex.norm_real, Real.norm_eq_abs]
      calc ‖ρ y ^ n * cf n y - κ y * (binCoeff a n : ℂ)‖ + ‖κ y‖ * |binCoeff a n - L * P|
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
