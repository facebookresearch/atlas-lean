/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaDoubleFactorial


/-!
# Limiting area between even cosine powers

This module proves the binomial-sum formulas for the limiting areas between even
cosine powers, including exponent zero. The proof uses the public area recurrence
and evaluates a weighted cosine integral by the binomial theorem.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Theorem 2
(`jis-2025-25.2.3-thm-2`).
-/

namespace MetaMathlibExt

open Real Filter Topology intervalIntegral

private lemma cosine_power_expansion (n : ℕ) (x : ℝ) :
    (2 : ℝ) ^ n * cos x ^ n =
      ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * cos (((n : ℝ) - 2 * r) * x) := by
  have hsum : Complex.exp (x * Complex.I) + Complex.exp (-x * Complex.I) =
      (2 * cos x : ℝ) := by
    rw [← Complex.ofReal_neg]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [cos_neg, sin_neg, Complex.ofReal_neg, neg_mul]
    push_cast
    ring
  have h := congrArg Complex.re (add_pow (Complex.exp (-x * Complex.I))
    (Complex.exp (x * Complex.I)) n)
  rw [add_comm, hsum] at h
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add] at h
  have ht (r : ℕ) (hr : r ∈ Finset.range (n + 1)) :
      (Complex.exp ((r : ℂ) * (-x * Complex.I) + ((n - r : ℕ) : ℂ) * (x * Complex.I)) *
        (n.choose r : ℂ)).re = (n.choose r : ℝ) * cos (((n : ℝ) - 2 * r) * x) := by
    have hrn : r ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
    have he : (r : ℂ) * (-x * Complex.I) + ((n - r : ℕ) : ℂ) * (x * Complex.I) =
        ((((n : ℝ) - 2 * r) * x : ℝ) : ℂ) * Complex.I := by
      push_cast [Nat.cast_sub hrn]
      ring
    rw [he, Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h
  rw [Finset.sum_congr rfl ht] at h
  simpa only [mul_pow] using h

private lemma symmetric_sum (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ r ≤ 2 * m, f (2 * m - r) = f r) :
    (∑ r ∈ Finset.range (2 * m + 1), f r) = f m + 2 * ∑ r ∈ Finset.range m, f r := by
  rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have ht : (∑ r ∈ Finset.range m, f (m + 1 + r)) = ∑ r ∈ Finset.range m, f r := by
    calc
      _ = ∑ r ∈ Finset.range m, f (m - 1 - r) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrm := Finset.mem_range.mp hr
        rw [← hf (m + 1 + r) (by omega)]
        congr 1
        omega
      _ = _ := Finset.sum_range_reflect f m
  rw [ht]
  ring

private lemma cosine_power_half_expansion (m : ℕ) (x : ℝ) :
    (2 : ℝ) ^ (2 * m) * cos x ^ (2 * m) =
      ((2 * m).choose m : ℝ) +
        2 * ∑ r ∈ Finset.range m, ((2 * m).choose r : ℝ) * cos (2 * (m - r : ℕ) * x) := by
  rw [cosine_power_expansion]
  have hs (r : ℕ) (hr : r ≤ 2 * m) :
      ((2 * m).choose (2 * m - r) : ℝ) *
          cos ((((2 * m : ℕ) : ℝ) - 2 * (2 * m - r : ℕ)) * x) =
        ((2 * m).choose r : ℝ) * cos ((((2 * m : ℕ) : ℝ) - 2 * r) * x) := by
    rw [Nat.choose_symm hr, Nat.cast_sub hr]
    congr 1
    have he : (((2 * m : ℕ) : ℝ) - 2 * (((2 * m : ℕ) : ℝ) - r)) * x =
        -((((2 * m : ℕ) : ℝ) - 2 * r) * x) := by ring
    rw [he, cos_neg]
  rw [symmetric_sum m _ hs]
  have hm : (((2 * m : ℕ) : ℝ) - 2 * m) * x = 0 := by push_cast; ring
  rw [hm, cos_zero, mul_one]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrm : r ≤ m := (Finset.mem_range.mp hr).le
  rw [Nat.cast_sub hrm]
  congr 2
  push_cast
  ring

private lemma integral_cosine_weight :
    (∫ x in (0 : ℝ)..(π / 2), π / 2 - 2 * x) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun t => π / 2 * t - t ^ 2) (π / 2 - 2 * x) x := by
    convert ((hasDerivAt_id x).const_mul (π / 2)).sub ((hasDerivAt_id x).pow 2) using 1
    · funext t
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    · norm_num only [id_eq, pow_one, mul_one]
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π / 2)
    (fun x _ => hd x)
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [h]
  ring

private lemma integral_weighted_cosine (l : ℕ) :
    (∫ x in (0 : ℝ)..(π / 2), (π / 2 - 2 * x) * cos (2 * l * x)) =
      if Odd l then 1 / (l : ℝ) ^ 2 else 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simpa only [Nat.cast_zero, mul_zero, zero_mul, cos_zero, mul_one,
      (by decide : ¬Odd 0), ite_false] using integral_cosine_weight
  have hl₀ : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  let q : ℝ := 2 * l
  let w (x : ℝ) := π / 2 - 2 * x
  have hq : q ≠ 0 := mul_ne_zero (by norm_num) hl₀
  have hw (x : ℝ) : HasDerivAt w (-2) x := by
    convert (hasDerivAt_const x (π / 2)).sub ((hasDerivAt_id x).const_mul (2 : ℝ)) using 1
    · rfl
    · norm_num
  have hs (x : ℝ) : HasDerivAt (fun t => sin (q * t)) (q * cos (q * x)) x := by
    convert (((hasDerivAt_id x).const_mul q).sin) using 1 <;> simp only [id_eq]
    ring
  have hc (x : ℝ) : HasDerivAt (fun t => cos (q * t)) (-q * sin (q * x)) x := by
    convert (((hasDerivAt_id x).const_mul q).cos) using 1 <;> simp only [id_eq]
    ring
  have hd (x : ℝ) : HasDerivAt (fun t => w t * sin (q * t) / q - 2 * cos (q * t) / q ^ 2)
      (w x * cos (q * x)) x := by
    convert (((hw x).mul (hs x)).div_const q).sub (((hc x).const_mul 2).div_const (q ^ 2)) using 1
    field_simp
    ring
  have hi := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π / 2)
    (fun x _ => hd x)
    ((by dsimp [w]; fun_prop : Continuous (fun x => w x * cos (q * x))).intervalIntegrable _ _)
  change (∫ x in (0 : ℝ)..(π / 2), (π / 2 - 2 * x) * cos (2 * l * x)) = _ at hi
  have hb : q * (π / 2) = l * π := by dsimp [q]; ring
  simp only [hb, sin_nat_mul_pi, cos_nat_mul_pi, mul_zero, sin_zero, cos_zero,
    zero_div, zero_sub, mul_one] at hi
  rw [hi]
  rcases Nat.even_or_odd l with he | ho
  · simp only [(Nat.not_odd_iff_even).mpr he, ite_false, he.neg_pow, one_pow, mul_one, sub_self]
  · simp only [ho, ite_true, ho.neg_pow, one_pow]
    dsimp [q]
    field_simp
    ring

private noncomputable def cosineMoment (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(π / 2), (π / 2 - 2 * x) * cos x ^ n

private lemma cosineMoment_sum (m : ℕ) :
    (2 : ℝ) ^ (2 * m) * cosineMoment (2 * m) =
      2 * ∑ r ∈ Finset.range m,
        if Odd (m - r) then ((2 * m).choose r : ℝ) / (m - r : ℕ) ^ 2 else 0 := by
  let w (x : ℝ) := π / 2 - 2 * x
  let f (r : ℕ) (x : ℝ) := ((2 * m).choose r : ℝ) *
    (w x * cos (2 * (m - r : ℕ) * x))
  have hc (r : ℕ) : Continuous (f r) := by dsimp [f, w]; fun_prop
  have he (x : ℝ) : (2 : ℝ) ^ (2 * m) * (w x * cos x ^ (2 * m)) =
      ((2 * m).choose m : ℝ) * w x + 2 * ∑ r ∈ Finset.range m, f r x := by
    rw [mul_left_comm, cosine_power_half_expansion, mul_add]
    dsimp [f]
    have hf : (∑ r ∈ Finset.range m, ((2 * m).choose r : ℝ) *
        (w x * cos (2 * (m - r : ℕ) * x))) =
        w x * ∑ r ∈ Finset.range m, ((2 * m).choose r : ℝ) *
          cos (2 * (m - r : ℕ) * x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hf]
    ring
  change (2 : ℝ) ^ (2 * m) * (∫ x in (0 : ℝ)..(π / 2), w x * cos x ^ (2 * m)) = _
  have hc₀ : Continuous (fun x => ((2 * m).choose m : ℝ) * w x) := by
    dsimp [w]
    fun_prop
  have hc₁ : Continuous (fun x => 2 * ∑ r ∈ Finset.range m, f r x) := by fun_prop
  rw [← integral_const_mul, integral_congr (fun x _ => he x),
    integral_add (hc₀.intervalIntegrable _ _) (hc₁.intervalIntegrable _ _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum (fun r _ => (hc r).intervalIntegrable _ _)]
  change ((2 * m).choose m : ℝ) * (∫ x in (0 : ℝ)..(π / 2), π / 2 - 2 * x) + _ = _
  rw [integral_cosine_weight, mul_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  dsimp [f, w]
  rw [integral_const_mul, integral_weighted_cosine]
  split_ifs <;> ring

private lemma cosineMoment_recursion (m : ℕ) :
    ((m : ℝ) + 2) ^ 2 * cosineMoment (m + 2) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * cosineMoment m + 2 := by
  let w (x : ℝ) := π / 2 - 2 * x
  let g (x : ℝ) := -((m : ℝ) + 2) * cos x ^ (m + 1) * sin x
  have hg (x : ℝ) : HasDerivAt g
      (((m : ℝ) + 2) * ((m : ℝ) + 1) * cos x ^ m -
        ((m : ℝ) + 2) ^ 2 * cos x ^ (m + 2)) x := by
    convert (((hasDerivAt_cos x).pow (m + 1)).const_mul (-((m : ℝ) + 2))).mul
      (hasDerivAt_sin x) using 1
    push_cast
    simp only [Pi.pow_apply, pow_succ (cos x) (m + 1), pow_succ (cos x) m]
    linear_combination (-((m : ℝ) + 2) * ((m : ℝ) + 1) * cos x ^ m) *
      (sin_sq_add_cos_sq x)
  have hp (x : ℝ) : HasDerivAt (fun t => cos t ^ (m + 2)) (g x) x := by
    convert (hasDerivAt_cos x).pow (m + 2) using 1
    push_cast
    ring
  have hw (x : ℝ) : HasDerivAt w (-2) x := by
    convert (hasDerivAt_const x (π / 2)).sub ((hasDerivAt_id x).const_mul (2 : ℝ)) using 1
    · rfl
    · norm_num
  let A := ((m : ℝ) + 2) * ((m : ℝ) + 1)
  let B := ((m : ℝ) + 2) ^ 2
  have hd (x : ℝ) : HasDerivAt (fun t => w t * g t + 2 * cos t ^ (m + 2))
      (A * (w x * cos x ^ m) - B * (w x * cos x ^ (m + 2))) x := by
    convert ((hw x).mul (hg x)).add ((hp x).const_mul 2) using 1
    dsimp [A, B, g]
    ring
  have hc₁ : Continuous (fun x => A * (w x * cos x ^ m)) := by dsimp [w]; fun_prop
  have hc₂ : Continuous (fun x => B * (w x * cos x ^ (m + 2))) := by dsimp [w]; fun_prop
  have hi := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := π / 2)
    (fun x _ => hd x) ((hc₁.sub hc₂).intervalIntegrable 0 (π / 2))
  rw [integral_sub (hc₁.intervalIntegrable 0 (π / 2)) (hc₂.intervalIntegrable 0 (π / 2)),
    integral_const_mul, integral_const_mul] at hi
  have hg₀ : g 0 = 0 := by simp [g]
  have hgb : g (π / 2) = 0 := by simp [g, cos_pi_div_two]
  rw [hg₀, hgb] at hi
  simp only [mul_zero, zero_add, cos_zero, one_pow, cos_pi_div_two,
    zero_pow (by omega : m + 2 ≠ 0)] at hi
  change A * cosineMoment m - B * cosineMoment (m + 2) = _ at hi
  dsimp [A, B] at hi
  linarith only [hi]

private lemma parity_sum (m b : ℕ) (hb : b ≤ 1) (hm : (m + b) % 2 = 1)
    (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range m, if Odd (m - r) then f r else 0) =
      ∑ j ∈ Finset.range ((m + 1 - b) / 2), f (2 * j + b) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => 2 * j + b)
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
    constructor <;> omega
  · intro i hi j hj hij
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hr
    refine ⟨r / 2, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j _
    rfl

private lemma tendsto_cosPowArea_moment (m : ℕ) :
    Tendsto (cosPowArea (2 * m + 2)) atTop (𝓝 (8 / π * cosineMoment (2 * m + 2))) := by
  induction m with
  | zero =>
    have hb := (tendsto_cosPowArea_doubleFactorial 2).2 (by decide) (by decide)
    have hc := cosineMoment_recursion 0
    have hz : cosineMoment 0 = 0 := by
      simpa only [cosineMoment, pow_zero, mul_one] using integral_cosine_weight
    norm_num only [Nat.cast_zero, zero_add, hz, mul_zero, zero_add] at hc
    have he : 8 / π * cosineMoment 2 = 4 / π := by
      field_simp
      linear_combination 2 * hc
    rw [he]
    convert hb using 2
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.doubleFactorial_add_two]
    ring
  | succ m ih =>
    have hn : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
    obtain ⟨L, L', hL, hL', hrec⟩ :=
      cosPowArea_limit_recursion (n := 2 * (m + 1) + 2) (by omega)
    rw [hn, Nat.add_sub_cancel] at hL'
    have hodd : ¬Odd (2 * (m + 1) + 2) := by simp [Nat.odd_iff]
    rw [tendsto_nhds_unique hL' ih, ite_eq_right hodd, hn, Nat.cast_add, Nat.cast_ofNat] at hrec
    rw [hn, hrec] at hL
    rw [hn]
    have hc := cosineMoment_recursion (2 * m + 2)
    have hd : ((2 * m + 2 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    convert hL using 2
    field_simp [pi_ne_zero, hd]
    linear_combination 8 * hc

private lemma tendsto_cosPowArea_binomial (m b : ℕ) (hb : b ≤ 1)
    (hm : (m + b) % 2 = 1) :
    Tendsto (cosPowArea (2 * m)) atTop
      (𝓝 (16 / ((2 : ℝ) ^ (2 * m) * π) *
        ∑ j ∈ Finset.range ((m + 1 - b) / 2),
          ((2 * m).choose (2 * j + b) : ℝ) / ((m : ℝ) - (2 * j + b)) ^ 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · obtain rfl : b = 1 := by omega
    have h0 : cosPowArea (2 * 0) = fun _ => 0 := by
      funext k
      simp [cosPowArea]
    rw [h0]
    simp
  have hl := tendsto_cosPowArea_moment (m - 1)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega] at hl
  have hc := cosineMoment_sum m
  rw [parity_sum m b hb hm] at hc
  have he : (∑ j ∈ Finset.range ((m + 1 - b) / 2),
      ((2 * m).choose (2 * j + b) : ℝ) / (m - (2 * j + b) : ℕ) ^ 2) =
      ∑ j ∈ Finset.range ((m + 1 - b) / 2),
        ((2 * m).choose (2 * j + b) : ℝ) / ((m : ℝ) - (2 * j + b)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : 2 * j + b ≤ m := by
      have hj := Finset.mem_range.mp hj
      omega
    push_cast [Nat.cast_sub hjm]
    rfl
  rw [he] at hc
  convert hl using 2
  field_simp [pi_ne_zero]
  linear_combination -8 * hc

@[expose] public section

/-- **Limiting area between even cosine powers.** For natural numbers $n$ and $k$, let
$A_n(k) = \int_0^\pi |\cos^n x - \cos^n(kx)|\,dx$. As $k \to \infty$ through the natural numbers:
if $n \equiv 2 \pmod 4$, then
$$A_n(k) \to \frac{16}{2^n \pi} \sum_{j=0}^{(n-2)/4} \frac{\binom{n}{2j}}{(n/2 - 2j)^2},$$
and if $n \equiv 0 \pmod 4$, then
$$A_n(k) \to \frac{16}{2^n \pi} \sum_{j=0}^{(n-4)/4} \frac{\binom{n}{2j+1}}{(n/2 - 2j - 1)^2}.$$
For $n = 0$ the right-hand side is $0$, as is $A_0(k)$ for every $k$, so no positivity hypothesis
is needed.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Theorem 2
(`jis-2025-25.2.3-thm-2`). -/
public theorem tendsto_cosPowArea_of_even (n : ℕ) :
    (n % 4 = 2 → Tendsto (fun k => cosPowArea n k) atTop
      (𝓝 (16 / (2 ^ n * π) * ∑ j ∈ Finset.range ((n - 2) / 4 + 1),
        (n.choose (2 * j) : ℝ) / ((n : ℝ) / 2 - 2 * j) ^ 2))) ∧
    (n % 4 = 0 → Tendsto (fun k => cosPowArea n k) atTop
      (𝓝 (16 / (2 ^ n * π) * ∑ j ∈ Finset.range ((n - 4) / 4 + 1),
        (n.choose (2 * j + 1) : ℝ) / ((n : ℝ) / 2 - (2 * j + 1)) ^ 2))) := by
  constructor
  · intro hn
    have he : n = 2 * (n / 2) := by omega
    have hp : (n / 2 + 0) % 2 = 1 := by omega
    have hl := tendsto_cosPowArea_binomial (n / 2) 0 (by decide) hp
    rw [← he] at hl
    have hr : (n / 2 + 1 - 0) / 2 = (n - 2) / 4 + 1 := by omega
    rw [hr] at hl
    have hcast : (n / 2 : ℕ) = (n : ℝ) / 2 := by
      have he' := congrArg (fun t : ℕ => (t : ℝ)) he
      push_cast at he'
      linarith
    simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      add_zero, hcast] using hl
  · intro hn
    rcases eq_or_ne n 0 with rfl | hn₀
    · simp [cosPowArea]
    · have he : n = 2 * (n / 2) := by omega
      have hp : (n / 2 + 1) % 2 = 1 := by omega
      have hl := tendsto_cosPowArea_binomial (n / 2) 1 (by decide) hp
      rw [← he] at hl
      have hr : (n / 2 + 1 - 1) / 2 = (n - 4) / 4 + 1 := by omega
      rw [hr] at hl
      have hcast : (n / 2 : ℕ) = (n : ℝ) / 2 := by
        have he' := congrArg (fun t : ℕ => (t : ℝ)) he
        push_cast at he'
        linarith
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hcast] using hl

end

end MetaMathlibExt
