/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Balazard's inequality, Bordellès's integral lemma, and an elementary Mertens bound

This module proves three self-contained analytic and arithmetic tools used in explicit bounds for
the summatory Möbius functions:

* `abs_moebiusDivSum_le_of_mertensSum`: Balazard (2012) / Bordellès (2015), Lemma 6, bounding
  $x |m(x)|$ in terms of $|M(x)|$ and $\frac{1}{x} \int_1^x |M(t)|\,dt + \frac{8}{3}$ for $x \ge 1$.
* `integral_div_log_rpow_le`: Bordellès (2015), Lemma 7, explicitly bounding
  $\int_a^x t (\log t)^{-\alpha}\,dt$ for $x \ge a > 1$ and $\alpha > 0$.
* `abs_mertensSum_le_three_tenths`: $|M(x)| \le 0.3 x$ for $x \ge 40$ via $n \leftrightarrow 2n$
  cancellation of odd integers.
-/

open Filter Finset MeasureTheory Real Set Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MetaMathlibExt.BalazardBordelles

/-- **Summatory Möbius (Mertens) function.** For a real number $x$,
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$, where $\mu$ is the Möbius function and
the sum is empty when $x < 1$. -/
@[expose] public noncomputable def mertensSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)

/-- **Weighted summatory Möbius function.** For a real number $x$,
$m(x) = \sum_{1 \le n \le \lfloor x \rfloor} \frac{\mu(n)}{n}$, where $\mu$ is the Möbius
function and the sum is empty when $x < 1$. -/
@[expose] public noncomputable def moebiusDivSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n

private noncomputable abbrev M : ℝ → ℝ := mertensSum
private noncomputable abbrev m : ℝ → ℝ := moebiusDivSum

-- MacLeod's function `φ_k(x) = k ∑_{1 ≤ j ≤ ⌊x⌋₊} (1 - j / x)^{k - 1}` for `k ≥ 1`.
private noncomputable def phiM (k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, (1 - (j : ℝ) / x) ^ (k - 1)

-- Balazard's auxiliary kernel `ε₁(x)`.
private noncomputable def eps1 (x : ℝ) : ℝ :=
  let r := Int.fract x
  1 / 3 - 1 / (3 * x) +
    (4 / 3) * (r ^ 3 - (3 / 2) * r ^ 2 + (1 / 2) * r) / x ^ 2 -
    (1 / 3) * (r ^ 4 - 2 * r ^ 3 + r ^ 2) / x ^ 3

-- Continuous derivative `ε₁'(x) = (((2{x} - 1) x - {x}({x} - 1)) / x²)²` on `(0, ∞)`.
private noncomputable def eps1Deriv (x : ℝ) : ℝ :=
  let r := Int.fract x
  (((2 * r - 1) * x - r * (r - 1)) / x ^ 2) ^ 2

private lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma sum_moebius_divisors_eq_ite (r : ℕ) :
    ∑ n ∈ r.divisors, (μ n : ℝ) = if r = 1 then 1 else 0 := by
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using
    congr_arg (fun f : ArithmeticFunction ℝ => f r) (coe_moebius_mul_coe_zeta (R := ℝ))

/-- For every finite set `s` of natural numbers, `|∑_{n ∈ s} μ(n)|` is at most the number of
elements of `s`. -/
private lemma abs_sum_moebius_le_card (s : Finset ℕ) : |∑ n ∈ s, (μ n : ℝ)| ≤ s.card :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| by
    simpa using Finset.sum_le_card_nsmul s _ 1 fun n _ => abs_moebius_le_one n

/-- Summing `f n (n j)` over `1 ≤ n ≤ N` and `1 ≤ j ≤ N / n` is summing `f n r` over
`1 ≤ r ≤ N` and the divisors `n` of `r`. -/
private lemma sum_Icc_mul_eq_sum_divisors (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N / n), f n (n * j) =
      ∑ r ∈ Finset.Icc 1 N, ∑ n ∈ r.divisors, f n r := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    have := Nat.mul_pos hp.1.1 hp.2.1
    exact ⟨⟨this, (Nat.mul_le_mul_left n hp.2.2).trans (Nat.mul_div_le N n)⟩,
      dvd_mul_right n j, this.ne'⟩
  · rintro ⟨r, n⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    have hle := Nat.le_of_dvd hq.1.1 hq.2.1
    have hn := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
    exact ⟨⟨hn, hle.trans hq.1.2⟩, Nat.div_pos hle hn, Nat.div_le_div_right hq.1.2⟩
  · rintro ⟨n, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left j hp.1.1))
  · rintro ⟨r, n⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
    exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) HEq.rfl
  · exact fun _ _ => rfl

/-- If `x` is nonnegative and `1 ≤ n ≤ ⌊x⌋₊`, then `1 ≤ x / n`. -/
private lemma one_le_div_of_mem_Icc_floor {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) : 1 ≤ x / n := by
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  exact (one_le_div (by exact_mod_cast hn1)).mpr ((Nat.le_floor_iff hx).mp hnx)

/-! ### Step 1: MacLeod's Möbius identity for real `x ≥ 1`

For every real `x ≥ 1` (and every `k : ℕ`), `∑_{n ≤ x} μ(n) φ_k(x/n) = k (1 - 1/x)^{k - 1}`,
and Step 2 below establishes `4/3 φ_3(x) - 1/3 φ_4(x) = x - 1 - ε₁(x)` for real `x ≥ 1`. -/

private lemma sum_moebius_phiM (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM k (x / n) =
      (k : ℝ) * (1 - 1 / x) ^ (k - 1) := by
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM k (x / n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ j ∈ Finset.Icc 1 (⌊x⌋₊ / n),
        (μ n : ℝ) * ((k : ℝ) * (1 - ((n * j : ℕ) : ℝ) / x) ^ (k - 1)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [phiM, Nat.floor_div_natCast, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_div_eq_mul_div, Nat.cast_mul, mul_comm (j : ℝ)]
  rw [h1, sum_Icc_mul_eq_sum_divisors ⌊x⌋₊
    fun n r => (μ n : ℝ) * ((k : ℝ) * (1 - (r : ℝ) / x) ^ (k - 1))]
  simp [← Finset.sum_mul, sum_moebius_divisors_eq_ite, Nat.one_le_floor_iff, hx]

/-! ### Step 2: Formulas for `φ_3`, `φ_4` and `4/3 φ_3 - 1/3 φ_4 = x - 1 - ε₁` (`x ≥ 1`) -/

private lemma sum_Icc_nat_powers (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) = (N : ℝ) * (N + 1) / 2) ∧
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6) ∧
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 = ((N : ℝ) * (N + 1) / 2) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
      ih.1, ih.2.1, ih.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

private lemma phi3_phi4_comb {x : ℝ} (hx : 1 ≤ x) :
    (4 / 3 : ℝ) * phiM 3 x - (1 / 3 : ℝ) * phiM 4 x = x - 1 - eps1 x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hN_def
  set r : ℝ := Int.fract x with hr_def
  have hNr : (N : ℝ) = x - r := by
    have hfl : (⌊x⌋ : ℝ) = (N : ℝ) := by
      rw [hN_def, ← Int.cast_natCast, Int.natCast_floor_eq_floor hx0.le]
    rw [hr_def, Int.fract, hfl]
    ring
  have ⟨hs1, hs2, hs3⟩ := sum_Icc_nat_powers N
  have hphi3 : phiM 3 x = 3 * ((N : ℝ) - 2 / x * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) +
      1 / x ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2) := by
    unfold phiM
    rw [← hN_def]
    push_cast
    congr 1
    have hexp : ∀ j : ℕ, (1 - (j : ℝ) / x) ^ 2 =
        1 - (2 / x) * (j : ℝ) + (1 / x ^ 2) * (j : ℝ) ^ 2 := fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hphi4 : phiM 4 x = 4 * ((N : ℝ) - 3 / x * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) +
      3 / x ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 -
      1 / x ^ 3 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3) := by
    unfold phiM
    rw [← hN_def]
    push_cast
    congr 1
    have hexp : ∀ j : ℕ, (1 - (j : ℝ) / x) ^ 3 =
        1 - (3 / x) * (j : ℝ) + (3 / x ^ 2) * (j : ℝ) ^ 2 - (1 / x ^ 3) * (j : ℝ) ^ 3 :=
      fun j => by ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hphi3, hphi4, hs1, hs2, hs3, hNr]
  unfold eps1
  rw [← hr_def]
  field_simp
  ring

/-! ### Step 3: `eps1` on `(0, ∞)`, and `0 ≤ eps1Deriv t ≤ 1 / t²` on `t ≥ 1`

On `(0, ∞)`, `eps1` is continuous with right derivative `eps1Deriv`. -/

private lemma eps1_one : eps1 1 = 0 := by
  unfold eps1
  rw [Int.fract_one]
  norm_num

private lemma eps1Deriv_nonneg (t : ℝ) : 0 ≤ eps1Deriv t := sq_nonneg _

private lemma eps1Deriv_le_inv_sq {t : ℝ} (ht : 1 ≤ t) : eps1Deriv t ≤ 1 / t ^ 2 := by
  unfold eps1Deriv
  set r := Int.fract t
  have hr0 : 0 ≤ r := Int.fract_nonneg t
  have hr1 : r < 1 := Int.fract_lt_one t
  have hbound : |(2 * r - 1) * t - r * (r - 1)| ≤ t := by
    rw [abs_le]
    constructor <;> nlinarith
  have ht0 : 0 < t := by linarith
  have h1 : |((2 * r - 1) * t - r * (r - 1)) / t ^ 2| ≤ 1 / t := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht0)]
    calc |(2 * r - 1) * t - r * (r - 1)| / t ^ 2 ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_right hbound (sq_nonneg t)
      _ = 1 / t := by field_simp
  have hsq : (((2 * r - 1) * t - r * (r - 1)) / t ^ 2) ^ 2 ≤ (1 / t) ^ 2 := by
    rw [← sq_abs (((2 * r - 1) * t - r * (r - 1)) / t ^ 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simpa [div_pow, one_pow] using hsq

-- Explicit rational formula on each unit interval `[k, k + 1]` agreeing with `eps1 t`.
private noncomputable def eps1On (k : ℤ) (t : ℝ) : ℝ :=
  let r := t - (k : ℝ)
  1 / 3 - 1 / (3 * t) +
    (4 / 3) * (r ^ 3 - (3 / 2) * r ^ 2 + (1 / 2) * r) / t ^ 2 -
    (1 / 3) * (r ^ 4 - 2 * r ^ 3 + r ^ 2) / t ^ 3

private lemma eps1_eq_eps1On {k : ℤ} {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < (k : ℝ) + 1) :
    eps1 t = eps1On k t := by
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht1, ht2⟩
  unfold eps1 eps1On
  simp [Int.fract, hfl]

private lemma hasDerivAt_eps1On (k : ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (eps1On k) ((((2 * (t - k) - 1) * t - (t - k) * ((t - k) - 1)) / t ^ 2) ^ 2) t := by
  have hr : HasDerivAt (fun u : ℝ => u - (k : ℝ)) 1 t := (hasDerivAt_id t).sub_const (k : ℝ)
  have h1 := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 3)
    (mul_ne_zero three_ne_zero ht)
  have h2 := ((((hr.pow 3).sub ((hr.pow 2).const_mul (3 / 2))).add
    (hr.const_mul (1 / 2))).const_mul (4 / 3)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  have h3 := ((((hr.pow 4).sub ((hr.pow 3).const_mul 2)).add (hr.pow 2)).const_mul (1 / 3)).div
    (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)
  exact (((h1.const_sub (1 / 3)).add h2).sub h3).congr_deriv (by simp; field_simp; ring)

/-- For `t ≠ 0`, `eps1Deriv t` is the right derivative of `eps1` at `t`. -/
private lemma hasDerivWithinAt_eps1 {t : ℝ} (ht : t ≠ 0) :
    HasDerivWithinAt eps1 (eps1Deriv t) (Set.Ioi t) t := by
  refine (hasDerivAt_eps1On ⌊t⌋ ht).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (eps1_eq_eps1On (Int.floor_le t) (Int.lt_floor_add_one t))
  filter_upwards [Ioo_mem_nhdsGT (Int.lt_floor_add_one t)] with u hu
  exact eps1_eq_eps1On ((Int.floor_le t).trans hu.1.le) hu.2

/-- `eps1` is continuous on `(0, ∞)`: its two polynomials in the fractional part vanish at both
`0` and `1`. -/
private lemma continuousOn_eps1 : ContinuousOn eps1 (Set.Ioi 0) := by
  have h2 : Continuous fun x : ℝ =>
      (4 / 3) * (Int.fract x ^ 3 - (3 / 2) * Int.fract x ^ 2 + (1 / 2) * Int.fract x) :=
    ContinuousOn.comp_fract'' (f := fun r : ℝ => (4 / 3) * (r ^ 3 - (3 / 2) * r ^ 2 + (1 / 2) * r))
      (by fun_prop) (by norm_num)
  have h3 : Continuous fun x : ℝ =>
      (1 / 3) * (Int.fract x ^ 4 - 2 * Int.fract x ^ 3 + Int.fract x ^ 2) :=
    ContinuousOn.comp_fract'' (f := fun r : ℝ => (1 / 3) * (r ^ 4 - 2 * r ^ 3 + r ^ 2))
      (by fun_prop) (by norm_num)
  have h0 : ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
  exact ((continuousOn_const.sub (continuousOn_const.div (by fun_prop)
    fun x hx => mul_ne_zero three_ne_zero (h0 x hx))).add
    (h2.continuousOn.div (by fun_prop) fun x hx => pow_ne_zero 2 (h0 x hx))).sub
    (h3.continuousOn.div (by fun_prop) fun x hx => pow_ne_zero 3 (h0 x hx))

private lemma measurable_eps1Deriv : Measurable eps1Deriv := by
  unfold eps1Deriv
  have hfr : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  fun_prop

private lemma intervalIntegrable_eps1Deriv {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable eps1Deriv volume a b := by
  have hdom : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' measurable_eps1Deriv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hab] at ht
  have ht1 : 1 ≤ t := le_trans ha ht.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (eps1Deriv_nonneg t)]
  calc eps1Deriv t ≤ 1 / t ^ 2 := eps1Deriv_le_inv_sq ht1
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith

/-- FTC for `eps1` on any `[1, y]` with `y ≥ 1`: `∫ t in 1..y, eps1Deriv t = eps1 y`. -/
private lemma integral_eps1Deriv_eq_eps1 {y : ℝ} (hy : 1 ≤ y) :
    ∫ t in (1 : ℝ)..y, eps1Deriv t = eps1 y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy
    (continuousOn_eps1.mono fun t ht => zero_lt_one.trans_le ht.1)
    (fun t ht => hasDerivWithinAt_eps1 (zero_lt_one.trans ht.1).ne')
    (intervalIntegrable_eps1Deriv le_rfl hy), eps1_one, sub_zero]

/-! ### Step 4: Balazard's inequality (Bordellès Lemma 6) -/

/-- **Balazard's inequality relating weighted and unweighted Möbius sums.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`mertensSum`) and
$m(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)/n$ (`moebiusDivSum`).
For every real $x \ge 1$,
$$x |m(x)| \le |M(x)| + \frac{1}{x} \int_1^x |M(t)|\,dt + \frac{8}{3}.$$

Source: Michel Balazard, *Elementary remarks on Möbius' function*, Proc. Steklov Inst. Math.
276 (2012), 33–39; Olivier Bordellès, *Some Explicit Estimates for the Möbius
Function*, J. Integer Seq. 18 (2015), Article 15.11.1, Lemma 6. -/
public theorem abs_moebiusDivSum_le_of_mertensSum {x : ℝ} (hx : 1 ≤ x) :
    x * |moebiusDivSum x| ≤
      |mertensSum x| + (1 / x) * (∫ t in Set.Ioc (1 : ℝ) x, |mertensSum t|) + 8 / 3 := by
  change x * |m x| ≤ |M x| + (1 / x) * (∫ t in Set.Ioc (1 : ℝ) x, |M t|) + 8 / 3
  have hx0 : 0 < x := by linarith
  have hmain : x * m x - M x =
      (4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3) +
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * eps1 (x / n) := by
    have hL : x * m x - M x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * (x / n - 1) := by
      unfold m M moebiusDivSum mertensSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hL]
    have hphi3 := sum_moebius_phiM 3 hx
    have hphi4 := sum_moebius_phiM 4 hx
    have hcomb : (4 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM 3 (x / n) -
        (1 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM 4 (x / n) =
        4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3 := by
      rw [hphi3, hphi4]; norm_num; ring
    rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hpt := phi3_phi4_comb (one_le_div_of_mem_Icc_floor hx0.le hn)
    linarith [show (μ n : ℝ) * ((4 / 3 : ℝ) * phiM 3 (x / n) - (1 / 3 : ℝ) * phiM 4 (x / n)) =
      (μ n : ℝ) * (x / n - 1 - eps1 (x / n)) by rw [hpt]]
  have hrat : |4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3| ≤ 8 / 3 := by
    set s := 1 - 1 / x
    have hs0 : 0 ≤ s := by
      have : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx0.le
      linarith
    have hs1 : s ≤ 1 := by
      have : 0 ≤ 1 / x := by positivity
      linarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
  have hsum_int : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * eps1 (x / n) =
      ∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ n : ℝ) * eps1 (x / n) =
          ∫ t in Set.Ioc (1 : ℝ) x, Set.indicator (Set.Ioc (1 : ℝ) (x / n))
            (fun t => (μ n : ℝ) * eps1Deriv t) t := by
      intro n hn
      have hxn := one_le_div_of_mem_Icc_floor hx0.le hn
      have hxn_le : x / n ≤ x :=
        div_le_self hx0.le (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, min_eq_right hxn_le,
        integral_const_mul, ← intervalIntegral.integral_of_le hxn, integral_eps1Deriv_eq_eps1 hxn]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1.le
      have hfilter : Finset.Icc 1 ⌊x / t⌋₊ =
          (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ => t ∈ Set.Ioc (1 : ℝ) (x / n) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc, ht.1, true_and, and_assoc]
        refine and_congr_right fun hn1 => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff hx0.le, le_div_iff₀ ht0,
          le_div_iff₀ hn0, mul_comm t]
        exact ⟨fun h => ⟨by nlinarith [ht.1], h⟩, And.right⟩
      simp only [M, mertensSum, hfilter, Finset.sum_mul, Finset.sum_filter, Set.indicator_apply,
        ite_mul, zero_mul]
    · intro n _
      have hInt : IntegrableOn eps1Deriv (Set.Ioc 1 x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
          (intervalIntegrable_eps1Deriv le_rfl hx)
      exact (hInt.const_mul (μ n : ℝ)).indicator measurableSet_Ioc
  have hM_meas : Measurable (fun u : ℝ => M u) :=
    (measurable_of_countable fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)).comp Nat.measurable_floor
  have hM_div_int : IntegrableOn (fun t : ℝ => |M (x / t)| / t ^ 2) (Set.Ioc 1 x) := by
    have hdom : IntegrableOn (fun _ : ℝ => (⌊x⌋₊ : ℝ)) (Set.Ioc 1 x) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmeas_div : Measurable (fun t : ℝ => |M (x / t)| / t ^ 2) :=
      ((continuous_abs.measurable.comp (hM_meas.comp (measurable_const.div measurable_id))).div
        (measurable_id.pow_const 2))
    refine hdom.mono' hmeas_div.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg t))]
    have hMt : |M (x / t)| ≤ (⌊x⌋₊ : ℝ) :=
      (abs_sum_moebius_le_card _).trans (by
        simpa using Nat.floor_mono (div_le_self hx0.le ht1))
    calc |M (x / t)| / t ^ 2 ≤ |M (x / t)| := div_le_self (abs_nonneg _) (by nlinarith)
      _ ≤ (⌊x⌋₊ : ℝ) := hMt
  have hchg : ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t)| / t ^ 2 =
      (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := by
    have hcomp := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (1 : ℝ) x)
      measurableSet_Ioo
      (f := fun u : ℝ => x / u) (f' := fun u : ℝ => -(x / u ^ 2))
      (g := fun t : ℝ => |M (x / t)| / t ^ 2)
      (fun u hu => by
        have hu' : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu.1)
        exact ((hasDerivAt_const u x).div (hasDerivAt_id u) hu').hasDerivWithinAt.congr_deriv
          (by simp only [id_eq]; field_simp; ring))
      (fun u _ v _ heq => by simpa [div_eq_mul_inv, hx0.ne'] using heq)
    have himg : (fun u : ℝ => x / u) '' Set.Ioo (1 : ℝ) x = Set.Ioo (1 : ℝ) x := by
      ext t; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu1, hux⟩, rfl⟩
        have hu0 : 0 < u := lt_trans zero_lt_one hu1
        exact ⟨(one_lt_div hu0).mpr hux, (div_lt_iff₀ hu0).mpr (by nlinarith)⟩
      · rintro ⟨ht1, htx⟩
        have ht0 : 0 < t := lt_trans zero_lt_one ht1
        refine ⟨x / t, ⟨(one_lt_div ht0).mpr htx, (div_lt_iff₀ ht0).mpr (by nlinarith)⟩, ?_⟩
        field_simp
    rw [himg] at hcomp
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := lt_trans zero_lt_one hu.1
    rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hx0 (sq_pos_of_pos hu0))]
    have hdiv : x / (x / u) = u := by field_simp
    rw [hdiv]
    field_simp
  have hint_le : |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t| ≤
      (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := by
    rw [← hchg]
    have hmeas_prod : Measurable (fun t : ℝ => |M (x / t) * eps1Deriv t|) :=
      continuous_abs.measurable.comp
        ((hM_meas.comp (measurable_const.div measurable_id)).mul measurable_eps1Deriv)
    have hpt : ∀ t ∈ Set.Ioc (1 : ℝ) x, |M (x / t) * eps1Deriv t| ≤ |M (x / t)| / t ^ 2 := by
      intro t ht
      rw [abs_mul, abs_of_nonneg (eps1Deriv_nonneg t)]
      calc |M (x / t)| * eps1Deriv t ≤ |M (x / t)| * (1 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (eps1Deriv_le_inv_sq ht.1.le) (abs_nonneg _)
        _ = |M (x / t)| / t ^ 2 := by ring
    have hint_abs : IntegrableOn (fun t : ℝ => |M (x / t) * eps1Deriv t|) (Set.Ioc 1 x) := by
      refine hM_div_int.mono' hmeas_prod.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_abs]
      exact hpt t ht
    calc |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t|
        ≤ ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t) * eps1Deriv t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t)| / t ^ 2 :=
          setIntegral_mono_on hint_abs hM_div_int measurableSet_Ioc hpt
  have hdiff : |x * m x - M x| ≤ (1 / x) * (∫ u in Set.Ioc (1 : ℝ) x, |M u|) + 8 / 3 := by
    rw [hmain, hsum_int]
    calc |(4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3) +
          ∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t|
        ≤ |4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3| +
          |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t| := abs_add_le _ _
      _ ≤ 8 / 3 + (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := add_le_add hrat hint_le
      _ = (1 / x) * (∫ u in Set.Ioc (1 : ℝ) x, |M u|) + 8 / 3 := by ring
  have htri : |x * m x| - |M x| ≤ |x * m x - M x| := abs_sub_abs_le_abs_sub (x * m x) (M x)
  rw [abs_mul, abs_of_pos hx0] at htri
  linarith

/-! ### Step 5: Bordellès's logarithmic-power integral bound (Lemma 7) -/

/-- For real numbers $\alpha > 0$, $c > 0$ and $0 \le u \le v$ such that $c \le \log t$ for all
$t \in [u, v]$ and $t \mapsto t / (\log t)^\alpha$ is interval integrable on $[u, v]$,
$$\int_u^v \frac{t\,dt}{(\log t)^\alpha} \le \frac{v^2}{2 c^\alpha}.$$ -/
private lemma integral_div_log_rpow_le_of_le_log {α c u v : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hu : 0 ≤ u) (huv : u ≤ v) (hlog : ∀ t ∈ Set.Icc u v, c ≤ Real.log t)
    (hint : IntervalIntegrable (fun t => t / (Real.log t) ^ α) volume u v) :
    ∫ t in u..v, t / (Real.log t) ^ α ≤ v ^ 2 / (2 * c ^ α) := by
  have hle : ∫ t in u..v, t / (Real.log t) ^ α ≤ ∫ t in u..v, t / c ^ α := by
    apply intervalIntegral.integral_mono_on huv hint
      ((continuous_id.div_const _).intervalIntegrable _ _)
    intro t ht
    exact div_le_div_of_nonneg_left (hu.trans ht.1) (Real.rpow_pos_of_pos hc α)
      (Real.rpow_le_rpow hc.le (hlog t ht) hα.le)
  have heval : ∫ t in u..v, t / c ^ α = (v ^ 2 - u ^ 2) / (2 * c ^ α) := by
    rw [intervalIntegral.integral_div, integral_id]
    ring
  rw [heval] at hle
  exact hle.trans (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg u)) (by positivity))

/-- **Bordellès's explicit bound for the logarithmic-power integral.** For real numbers
$a > 1$, $\alpha > 0$, and $x \ge a$,
$$\int_a^x \frac{t\,dt}{(\log t)^\alpha} \le
  \frac{1}{2\alpha}\left(\frac{\alpha}{(2e\log a)^{\alpha/(\alpha+1)}} +
    \alpha^{1/(\alpha+1)}\right)^{\alpha+1} \frac{x^2}{(\log x)^\alpha}.$$

Source: Olivier Bordellès, *Some Explicit Estimates for the Möbius Function*,
J. Integer Seq. 18 (2015), Article 15.11.1, Lemma 7. -/
public theorem integral_div_log_rpow_le {a α x : ℝ} (ha : 1 < a) (hα : 0 < α) (hx : a ≤ x) :
    ∫ t in Set.Ioc a x, t / (Real.log t) ^ α ≤
      ((α⁻¹ / 2) * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) +
        α ^ (1 / (α + 1))) ^ (α + 1)) * x ^ 2 / (Real.log x) ^ α := by
  have hx1 : 1 < x := lt_of_lt_of_le ha hx
  have hx0 : 0 < x := by linarith
  have hlog_a : 0 < Real.log a := Real.log_pos ha
  have hlog_x : 0 < Real.log x := Real.log_pos hx1
  set b : ℝ := 1 + (α / (2 * Real.exp 1 * Real.log a)) ^ (α / (α + 1)) with hb_def
  have hb1 : 1 < b := by
    have : 0 < (α / (2 * Real.exp 1 * Real.log a)) ^ (α / (α + 1)) := by positivity
    linarith
  have hb0 : 0 < b := by linarith
  have hb_sub : 0 < b - 1 := by linarith
  have hlog_rpow : ∀ C > 0, Real.log x ≤ C * (Real.exp 1)⁻¹ * x ^ (1 / C) := by
    intro C hC
    have h1 : Real.log x / C ≤ Real.exp (Real.log x / C - 1) := by
      have := Real.add_one_le_exp (Real.log x / C - 1)
      linarith
    have h2 : Real.exp (Real.log x / C - 1) = (Real.exp 1)⁻¹ * x ^ (1 / C) := by
      rw [Real.exp_sub, div_eq_inv_mul, Real.rpow_def_of_pos hx0]
      congr 2; ring
    rw [h2] at h1
    have := (div_le_iff₀ hC).mp h1
    linarith
  have hpow_le : x ^ (2 / b) ≤
      (b * α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α := by
    set C := b * α / (2 * (b - 1))
    have hC : 0 < C := by positivity
    have h1 := hlog_rpow C hC
    have hC1 : C * (Real.exp 1)⁻¹ = b * α / (2 * Real.exp 1 * (b - 1)) := by
      simp only [C]; field_simp
    rw [hC1] at h1
    have h2 := Real.rpow_le_rpow hlog_x.le h1 hα.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le] at h2
    have hexp : 1 / C * α = 2 - 2 / b := by
      simp only [C]; field_simp
    rw [hexp, Real.rpow_sub hx0, Real.rpow_two] at h2
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_x α)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le (2 / b))
    rw [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx0 (2 / b)).ne'] at h3
    linarith
  set y : ℝ := max a (x ^ (1 / b))
  have hay : a ≤ y := le_max_left _ _
  have hyx : y ≤ x := max_le hx (by
    calc x ^ (1 / b) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [div_le_one hb0]; exact hb1.le)
      _ = x := Real.rpow_one x)
  have hint_fn : ∀ u v : ℝ, a ≤ u → u ≤ v →
      IntervalIntegrable (fun t => t / (Real.log t) ^ α) volume u v := by
    intro u v hau huv
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    refine ContinuousOn.div continuousOn_id ?_ fun t ht =>
      (Real.rpow_pos_of_pos (Real.log_pos (lt_of_lt_of_le ha (le_trans hau ht.1))) α).ne'
    have hsub : Set.Icc u v ⊆ ({0}ᶜ : Set ℝ) := fun t ht =>
      ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ha (le_trans hau ht.1)))
    exact (Real.continuousOn_log.mono hsub).rpow_const
      fun t ht => Or.inl (Real.log_pos (lt_of_lt_of_le ha (le_trans hau ht.1))).ne'
  rw [← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn a y le_rfl hay) (hint_fn y x hay hyx)]
  have hp1 : ∫ t in a..y, t / (Real.log t) ^ α ≤
      (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) := by
    by_cases hcase : x ^ (1 / b) ≤ a
    · have hy_eq : y = a := max_eq_left hcase
      rw [hy_eq, intervalIntegral.integral_same]
      positivity
    · push Not at hcase
      have hy_eq : y = x ^ (1 / b) := max_eq_right hcase.le
      rw [hy_eq]
      have hle := integral_div_log_rpow_le_of_le_log hα hlog_a (by linarith) hcase.le
        (fun t ht => Real.log_le_log (by linarith) ht.1) (hint_fn a _ le_rfl hcase.le)
      have hsq : (x ^ (1 / b)) ^ 2 = x ^ (2 / b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
      rw [hsq] at hle
      calc ∫ t in a..(x ^ (1 / b)), t / (Real.log t) ^ α
          ≤ x ^ (2 / b) / (2 * (Real.log a) ^ α) := hle
        _ = (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) := by ring
  have hp2 : ∫ t in y..x, t / (Real.log t) ^ α ≤
      (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) := by
    have hlogy : Real.log x / b ≤ Real.log y := by
      have h1 : x ^ (1 / b) ≤ y := le_max_right _ _
      have h2 : Real.log (x ^ (1 / b)) ≤ Real.log y :=
        Real.log_le_log (Real.rpow_pos_of_pos hx0 _) h1
      rwa [Real.log_rpow hx0, one_div_mul_eq_div] at h2
    calc ∫ t in y..x, t / (Real.log t) ^ α
        ≤ x ^ 2 / (2 * (Real.log x / b) ^ α) :=
          integral_div_log_rpow_le_of_le_log hα (div_pos hlog_x hb0) (by linarith) hyx
            (fun t ht => hlogy.trans (Real.log_le_log (by linarith) ht.1)) (hint_fn y x hay hyx)
      _ = (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) := by
          rw [Real.div_rpow hlog_x.le hb0.le]; field_simp
  have h1 : (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) ≤
      (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
        x ^ 2 / (Real.log x) ^ α := by
    have hdiv := div_le_div_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hlog_a α).le
    have heq : (b * α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α /
        (Real.log a) ^ α =
        b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α * x ^ 2 / (Real.log x) ^ α := by
      have hba : b * α / (2 * Real.exp 1 * (b - 1)) =
          b * (α / (2 * Real.exp 1 * (b - 1))) := by ring
      have hden_eq : (α / (2 * Real.exp 1 * (b - 1))) ^ α / (Real.log a) ^ α =
          (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α := by
        rw [← Real.div_rpow (by positivity) hlog_a.le]
        congr 1; ring
      rw [hba, Real.mul_rpow hb0.le (by positivity)]
      calc b ^ α * (α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α /
            (Real.log a) ^ α
          = b ^ α * ((α / (2 * Real.exp 1 * (b - 1))) ^ α / (Real.log a) ^ α) *
            x ^ 2 / (Real.log x) ^ α := by ring
        _ = b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α *
            x ^ 2 / (Real.log x) ^ α := by rw [hden_eq]
    rw [heq] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α)
        ≤ (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α *
          x ^ 2 / (Real.log x) ^ α) := hmul
      _ = (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
          x ^ 2 / (Real.log x) ^ α := by ring
  have hsum : (∫ t in a..y, t / (Real.log t) ^ α) + (∫ t in y..x, t / (Real.log t) ^ α) ≤
      (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
        x ^ 2 / (Real.log x) ^ α := by
    have hlin : (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
          x ^ 2 / (Real.log x) ^ α +
        (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) =
        (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
          x ^ 2 / (Real.log x) ^ α := by ring
    linarith
  set w : ℝ := α / (2 * Real.exp 1 * Real.log a)
  have hw : 0 < w := by positivity
  have hcoeff : b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1) =
      α⁻¹ * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) + α ^ (1 / (α + 1))) ^ (α + 1) := by
    have hb_eq : b = 1 + w ^ (α / (α + 1)) := by simp [hb_def, w]
    have hb1_eq : b - 1 = w ^ (α / (α + 1)) := by linarith
    have hfrac : α / (2 * Real.exp 1 * (b - 1) * Real.log a) = w / (b - 1) := by
      simp only [w]; field_simp
    rw [hfrac, hb1_eq]
    have hq : w / w ^ (α / (α + 1)) = w ^ (1 / (α + 1)) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one w]
      rw [← Real.rpow_sub hw]
      congr 1; field_simp; ring
    rw [hq, ← Real.rpow_mul hw.le, show (1 / (α + 1)) * α = α / (α + 1) by ring, hb_eq]
    have hlhs : (1 + w ^ (α / (α + 1))) ^ α * (w ^ (α / (α + 1)) + 1) =
        (1 + w ^ (α / (α + 1))) ^ (α + 1) := by
      rw [add_comm (w ^ (α / (α + 1))) 1, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hlhs]
    have hrhs : α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) + α ^ (1 / (α + 1)) =
        α ^ (1 / (α + 1)) * (1 + w ^ (α / (α + 1))) := by
      rw [mul_add, mul_one]
      have hw_split : w ^ (α / (α + 1)) =
          α ^ (α / (α + 1)) / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) := by
        simp only [w]
        exact Real.div_rpow hα.le (by positivity : 0 ≤ 2 * Real.exp 1 * Real.log a) (α / (α + 1))
      rw [hw_split, mul_div_assoc', ← Real.rpow_add hα]
      have hexp : 1 / (α + 1) + α / (α + 1) = 1 := by field_simp; ring
      rw [hexp, Real.rpow_one, add_comm]
    rw [hrhs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα.le]
    have hexp2 : 1 / (α + 1) * (α + 1) = 1 := by field_simp
    rw [hexp2, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  calc (∫ t in a..y, t / (Real.log t) ^ α) + (∫ t in y..x, t / (Real.log t) ^ α)
      ≤ (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
          x ^ 2 / (Real.log x) ^ α := hsum
    _ = ((α⁻¹ / 2) * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) +
          α ^ (1 / (α + 1))) ^ (α + 1)) * x ^ 2 / (Real.log x) ^ α := by
        rw [hcoeff]; ring


/-! ### Elementary `n ↔ 2n` Cancellation: `|M(x)| ≤ 0.3 x` for `x ≥ 40` -/

private lemma moebius_mul_four_eq_zero (k : ℕ) : μ (4 * k) = 0 := by
  refine moebius_eq_zero_of_not_squarefree fun hsq => ?_
  exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 ⟨k, by ring⟩)

private lemma moebius_two_mul_odd {m : ℕ} (hm : m % 2 = 1) : μ (2 * m) = -μ m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- Exact `n ↔ 2n` odd-integer cancellation for the Mertens function:
`M(N) = ∑_{N/2 < n ≤ N, n odd} μ(n)`. -/
private lemma sum_moebius_eq_odd_upper (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) =
      ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun n : ℕ => n % 2 = 1) (fun n : ℕ => (μ n : ℝ))).symm
  have heven : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
      -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
    have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
        ∑ m ∈ Finset.Icc 1 (N / 2), (μ (2 * m) : ℝ) := by
      symm
      refine Finset.sum_nbij (fun m => 2 * m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
        omega
      · intro a _ b _ h; dsimp at h; omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨n / 2, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro m _; rfl
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / 2))
      (fun m : ℕ => m % 2 = 1) (fun m : ℕ => (μ (2 * m) : ℝ))]
    have hzero :
        ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => ¬ m % 2 = 1), (μ (2 * m) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      have h4 : 2 * m = 4 * (m / 2) := by omega
      rw [h4, moebius_mul_four_eq_zero, Int.cast_zero]
    have hneg : ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ (2 * m) : ℝ) =
        -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      rw [moebius_two_mul_odd hm.2, Int.cast_neg]
    rw [hzero, add_zero, hneg]
  have hsub : (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) ⊆
      (Finset.Icc 1 N).filter (fun n => n % 2 = 1) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    omega
  have hsdiff : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) \
      (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) =
      (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsd := Finset.sum_sdiff hsub (f := fun n : ℕ => (μ n : ℝ))
  rw [hsdiff] at hsd
  linarith

/-- **Elementary linear bound for the Mertens function.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ be the summatory Möbius function
(`mertensSum`). For every real $x \ge 40$, $|M(x)| \le 0.3 x$.

The proof pairs each odd integer $m \le \lfloor x \rfloor / 2$ with $2m$ (using
$\mu(2m) = -\mu(m)$ and $\mu(4k) = 0$) so that $M(x)$ reduces to the sum of $\mu(n)$ over
odd integers $n \in (\lfloor x \rfloor / 2, \lfloor x \rfloor]$, of which there are at most
$\lfloor x \rfloor / 4 + 2$. -/
public theorem abs_mertensSum_le_three_tenths {x : ℝ} (hx : 40 ≤ x) :
    |mertensSum x| ≤ 0.3 * x := by
  unfold mertensSum
  set N : ℕ := ⌊x⌋₊ with hN_def
  rw [sum_moebius_eq_odd_upper N]
  have hcard : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card ≤ N / 4 + 2 := by
    have hinj : Set.InjOn (fun n : ℕ => n / 2)
        ↑((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp at heq; omega
    have hmap : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).image (fun n => n / 2) ⊆
        Finset.Icc ((N / 2) / 2) (N / 2) := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨n, ⟨⟨hn1, hn2⟩, _⟩, rfl⟩ := hk
      simp only [Finset.mem_Icc]; omega
    have hc1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc1
    omega
  have hsum_le := abs_sum_moebius_le_card ((Finset.Ioc (N / 2) N).filter fun n => n % 2 = 1)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcard_r : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      (N : ℝ) / 4 + 2 := by
    have h1 : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        ((N / 4 + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      have : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
      have h3 : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1; linarith
  linarith

end MetaMathlibExt.BalazardBordelles
