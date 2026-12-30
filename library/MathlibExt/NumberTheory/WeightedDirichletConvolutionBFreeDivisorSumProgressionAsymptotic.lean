/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.WeightedDirichletConvolutionBFreeCoprimeIndicatorMulMoebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import MathlibExt.NumberTheory.ArithmeticFunction.MultiplicativeSummable
import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest

/-!
# The divisor function summed over $B_\kappa$-free integers in a progression

This module proves `MetaMathlibExt.bFree_divisor_sum_progression_asymptotic`: for a reduced
residue class $a \bmod \xi$, the sum of $q_{B_\kappa}(n)\tau(n)$ over $n \le x$ with
$n \equiv a \pmod{\xi}$ equals $\frac{\varphi(\xi)}{\xi^2} C_{\kappa,\xi}\, x \log x + \tilde c x$
up to $O(x^{\eta + \varepsilon})$, with $\eta = 1/2$ if $K = 2$ and $\eta = 1/3$ if $K \ge 4$.
-/

namespace MetaMathlibExt

open ArithmeticFunction Filter Asymptotics Finset

/-! ### Sums of the sawtooth function -/

section Sawtooth

open Real

private noncomputable def sawP (t : ℝ) : ℝ := (Int.fract t ^ 2 - Int.fract t) / 2

private theorem hasSum_cos_div_sq (t : ℝ) :
    HasSum (fun h : ℕ => Real.cos (2 * π * h * t) / (h : ℝ) ^ 2)
      (π ^ 2 * (Int.fract t ^ 2 - Int.fract t + 1 / 6)) := by
  have hx : Int.fract t ∈ Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract t)
      = Int.fract t ^ 2 - Int.fract t + 1 / 6 := by
    simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one,
      bernoulli'_two]
    ring
  rw [hB] at h
  convert h using 1
  · ext n
    have hft := Int.floor_add_fract t
    have : 2 * π * n * t = 2 * π * n * Int.fract t + ((n : ℤ) * ⌊t⌋ : ℤ) * (2 * π) := by
      push_cast
      linear_combination (-(2 * π * (n : ℝ))) * hft
    rw [this, Real.cos_add_int_mul_two_pi]
    ring
  · have : (((2 * 1).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [this]
    ring

private theorem fract_add_of_lt {t Δ : ℝ} (h : Int.fract t + Δ < 1) (hΔ : 0 ≤ Δ) :
    Int.fract (t + Δ) = Int.fract t + Δ := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Int.fract_nonneg t], h, ⌊t⌋, ?_⟩
  linarith [Int.floor_add_fract t]

private theorem fract_add_of_le {t Δ : ℝ} (h : 1 ≤ Int.fract t + Δ) (hΔ : Δ ≤ 1) :
    Int.fract (t + Δ) = Int.fract t + Δ - 1 := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith [Int.fract_lt_one t], ⌊t⌋ + 1, ?_⟩
  push_cast
  linarith [Int.floor_add_fract t]

private theorem sandwich {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (t : ℝ) :
    (sawP (t + Δ) - sawP t) / Δ - Δ / 2 ≤ Int.fract t - 1 / 2 ∧
      Int.fract t - 1 / 2 ≤ (sawP t - sawP (t - Δ)) / Δ + Δ / 2 := by
  have hu0 := Int.fract_nonneg t
  have hu1 := Int.fract_lt_one t
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hΔ]
    unfold sawP
    rcases lt_or_ge (Int.fract t + Δ) 1 with h | h
    · rw [fract_add_of_lt h hΔ.le]; nlinarith
    · rw [fract_add_of_le h hΔ1]; nlinarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hΔ]
    unfold sawP
    have hs : t - Δ = (t - Δ + Δ) - Δ := by ring
    set s := t - Δ with hsdef
    have ht : t = s + Δ := by rw [hsdef]; ring
    rw [ht]
    have hv0 := Int.fract_nonneg s
    have hv1 := Int.fract_lt_one s
    rcases lt_or_ge (Int.fract s + Δ) 1 with h | h
    · rw [fract_add_of_lt h hΔ.le]; nlinarith
    · rw [fract_add_of_le h hΔ1]; nlinarith

private theorem sum_inv_sqrt_le (n : ℕ) : ∑ h ∈ Icc 1 n, 1 / √(h : ℝ) ≤ 2 * √(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have ha := Real.sqrt_nonneg (n : ℝ)
    have hb : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
    have hab : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have key : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √(n : ℝ) := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))]
    linarith

private theorem sum_Ioc_inv_mul_sqrt_le' {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hmn : m ≤ n) :
    ∑ h ∈ Ioc m n, 1 / ((h : ℝ) * √(h : ℝ)) ≤ 2 / √(m : ℝ) - 2 / √(n : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Nat.cast_succ]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
    have ha : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hb : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hb2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
    have hab : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have key : 1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) ≤ 2 / √(n : ℝ) - 2 / √((n : ℝ) + 1) := by
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hb, sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ))]
    linarith

private theorem sum_Ioc_inv_mul_sqrt_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ h ∈ Ioc m n, 1 / ((h : ℝ) * √(h : ℝ)) ≤ 2 / √(m : ℝ) := by
  rcases le_or_gt m n with hmn | hmn
  · have := sum_Ioc_inv_mul_sqrt_le' hm hmn
    have : 0 ≤ 2 / √(n : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem sum_min_div_mul_sqrt_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∑ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 * √(h : ℝ) ≤ 5 * r := by
  set H := ⌊1 / r ^ 2⌋₊ with hHdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hz : 1 ≤ 1 / r ^ 2 := by rw [le_div_iff₀ hr2]; nlinarith
  have hH1 : 1 ≤ H := Nat.le_floor (by simpa using hz)
  have hHle : (H : ℝ) ≤ 1 / r ^ 2 := Nat.floor_le (by positivity)
  have hHge : 1 / (2 * r ^ 2) ≤ (H : ℝ) := by
    have h1 : (1 : ℝ) / r ^ 2 < H + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    rw [div_lt_iff₀ hr2] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hterm : ∀ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 * √(h : ℝ) ≤
      (if h ≤ H then r ^ 2 * (1 / √(h : ℝ)) else 0) +
        (if H < h then 1 / ((h : ℝ) * √(h : ℝ)) else 0) := by
    intro h hh
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    have hs : 0 < √(h : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (by linarith)
    split_ifs with h1 h2 h2
    · omega
    · rw [add_zero]
      calc _ ≤ ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 * √(h : ℝ) := by
            gcongr; exact min_le_right _ _
        _ = r ^ 2 * (1 / √(h : ℝ)) := by
            field_simp
            nlinarith [hs2]
    · rw [zero_add]
      calc _ ≤ 1 / (h : ℝ) ^ 2 * √(h : ℝ) := by
            gcongr; exact min_le_left _ _
        _ = 1 / ((h : ℝ) * √(h : ℝ)) := by
            field_simp
            nlinarith [hs2]
    · omega
  calc _ ≤ ∑ h ∈ Icc 1 n, ((if h ≤ H then r ^ 2 * (1 / √(h : ℝ)) else 0) +
        (if H < h then 1 / ((h : ℝ) * √(h : ℝ)) else 0)) := sum_le_sum hterm
    _ = r ^ 2 * ∑ h ∈ (Icc 1 n).filter (· ≤ H), 1 / √(h : ℝ) +
        ∑ h ∈ (Icc 1 n).filter (H < ·), 1 / ((h : ℝ) * √(h : ℝ)) := by
        rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero,
          add_zero, mul_sum]
    _ ≤ r ^ 2 * ∑ h ∈ Icc 1 H, 1 / √(h : ℝ) + ∑ h ∈ Ioc H n, 1 / ((h : ℝ) * √(h : ℝ)) := by
        have hsub1 : (Icc 1 n).filter (· ≤ H) ⊆ Icc 1 H := by
          intro h hh; simp only [mem_filter, mem_Icc] at hh ⊢; omega
        have hsub2 : (Icc 1 n).filter (H < ·) ⊆ Ioc H n := by
          intro h hh; simp only [mem_filter, mem_Icc, mem_Ioc] at hh ⊢; omega
        exact add_le_add (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)) hr2.le)
          (sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity))
    _ ≤ r ^ 2 * (2 * √(H : ℝ)) + 2 / √(H : ℝ) := by
        gcongr
        · exact sum_inv_sqrt_le H
        · exact sum_Ioc_inv_mul_sqrt_le hH1 n
    _ ≤ 5 * r := by
        have hHpos : (0:ℝ) < H := by exact_mod_cast hH1
        have hsH : 0 < √(H : ℝ) := Real.sqrt_pos.mpr hHpos
        have hsH2 : √(H : ℝ) ^ 2 = H := Real.sq_sqrt hHpos.le
        have hrH : r ^ 2 * (H : ℝ) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hHle hr2.le
          rwa [mul_one_div_cancel hr2.ne'] at this
        have hrH' : 1 / 2 ≤ r ^ 2 * (H : ℝ) := by
          have := mul_le_mul_of_nonneg_left hHge hr2.le
          rwa [show r ^ 2 * (1 / (2 * r ^ 2)) = 1 / 2 by field_simp] at this
        have h1 : r * √(H : ℝ) ≤ 1 := by nlinarith [sq_nonneg (r * √(H : ℝ) - 1), mul_pos hr0 hsH]
        have h2 : 2 / √(H : ℝ) ≤ 3 * r := by
          rw [div_le_iff₀ hsH]
          nlinarith [mul_pos hr0 hsH, sq_nonneg (r * √(H : ℝ))]
        nlinarith [mul_pos hr0 hsH]

private theorem sum_min_div_div_sqrt_le {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    ∑ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 / √(h : ℝ) ≤ 3 * r ^ 2 := by
  have hterm : ∀ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 / √(h : ℝ) ≤
      r ^ 2 * (1 / ((h : ℝ) * √(h : ℝ))) := by
    intro h hh
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
    have hs : 0 < √(h : ℝ) := Real.sqrt_pos.mpr (by linarith)
    calc _ ≤ ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 / √(h : ℝ) := by
          gcongr; exact min_le_right _ _
      _ = r ^ 2 * (1 / ((h : ℝ) * √(h : ℝ))) := by field_simp
  calc _ ≤ ∑ h ∈ Icc 1 n, r ^ 2 * (1 / ((h : ℝ) * √(h : ℝ))) := sum_le_sum hterm
    _ = r ^ 2 * ∑ h ∈ Icc 1 n, 1 / ((h : ℝ) * √(h : ℝ)) := by rw [mul_sum]
    _ ≤ r ^ 2 * 3 := by
        gcongr
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · rw [← Finset.sum_Ioc_add_eq_sum_Icc hn]
          have := sum_Ioc_inv_mul_sqrt_le le_rfl n
          simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one] at this ⊢
          linarith
    _ = 3 * r ^ 2 := by ring

private lemma E_re (x : ℝ) :
    (Complex.exp (2 * π * Complex.I * (x : ℂ))).re = Real.cos (2 * π * x) := by
  rw [show (2 * π * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

private lemma norm_E (x : ℝ) : ‖Complex.exp (2 * π * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show (2 * π * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_E_sub_one (x : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (x : ℂ)) - 1‖ ≤ min 2 (2 * π * |x|) := by
  apply le_min
  · calc _ ≤ ‖Complex.exp (2 * π * Complex.I * (x : ℂ))‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_E, norm_one]; norm_num
  · rw [show (2 * π * Complex.I * (x : ℂ)) = Complex.I * ((2 * π * x : ℝ) : ℂ) by push_cast; ring]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]

private lemma norm_sum_E_le (s : Finset ℤ) (g : ℤ → ℝ) :
    ‖∑ n ∈ s, Complex.exp (2 * π * Complex.I * (g n : ℂ))‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_E]

private lemma abs_sum_sawP_sub_le (s : Finset ℤ) (v : ℤ → ℝ) (θ : ℝ) :
    |∑ n ∈ s, (sawP (v n + θ) - sawP (v n))| ≤
      (∑' h : ℕ, min 2 (2 * π * h * |θ|) *
        ‖∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((h : ℝ) * v n : ℝ) : ℂ))‖ / (h : ℝ) ^ 2) /
        (2 * π ^ 2) := by
  set S : ℕ → ℝ := fun h =>
    ‖∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((h : ℝ) * v n : ℝ) : ℂ))‖ with hSdef
  set b : ℕ → ℝ := fun h => min 2 (2 * π * h * |θ|) * S h / (h : ℝ) ^ 2 with hbdef
  set a : ℕ → ℝ := fun h => ∑ n ∈ s,
    (Real.cos (2 * π * h * (v n + θ)) / (h : ℝ) ^ 2 - Real.cos (2 * π * h * v n) / (h : ℝ) ^ 2)
    with hadef
  have hpos : (0:ℝ) < 2 * π ^ 2 := by positivity
  have hsum : HasSum a (∑ n ∈ s, 2 * π ^ 2 * (sawP (v n + θ) - sawP (v n))) := by
    apply hasSum_sum
    intro n _
    have := (hasSum_cos_div_sq (v n + θ)).sub (hasSum_cos_div_sq (v n))
    convert this using 1
    unfold sawP
    ring
  have hab : ∀ h, |a h| ≤ b h := by
    intro h
    have h1 : a h = (∑ n ∈ s, (Real.cos (2 * π * h * (v n + θ)) -
        Real.cos (2 * π * h * v n))) / (h:ℝ) ^ 2 := by
      simp only [hadef, Finset.sum_div, sub_div]
    have h2 : ∑ n ∈ s, (Real.cos (2 * π * h * (v n + θ)) - Real.cos (2 * π * h * v n)) =
        ((Complex.exp (2 * π * Complex.I * (((h:ℝ) * θ : ℝ) : ℂ)) - 1) *
          ∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((h : ℝ) * v n : ℝ) : ℂ))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sub_mul, one_mul, ← Complex.exp_add, Complex.sub_re,
        show 2 * π * Complex.I * (((h:ℝ) * θ : ℝ) : ℂ) +
          2 * π * Complex.I * (((h : ℝ) * v n : ℝ) : ℂ) =
          2 * π * Complex.I * (((h : ℝ) * (v n + θ) : ℝ) : ℂ) by push_cast; ring,
        E_re, E_re]
      ring_nf
    rw [h1, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (h:ℝ) ^ 2), h2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc _ ≤ ‖(Complex.exp (2 * π * Complex.I * (((h:ℝ) * θ : ℝ) : ℂ)) - 1) *
          ∑ n ∈ s, Complex.exp (2 * π * Complex.I * (((h : ℝ) * v n : ℝ) : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖Complex.exp (2 * π * Complex.I * (((h:ℝ) * θ : ℝ) : ℂ)) - 1‖ * S h := norm_mul _ _
      _ ≤ min 2 (2 * π * |(h:ℝ) * θ|) * S h :=
          mul_le_mul_of_nonneg_right (norm_E_sub_one _) (norm_nonneg _)
      _ = min 2 (2 * π * h * |θ|) * S h := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
          ring_nf
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le (fun h => by positivity) (fun h => ?_)
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (s.card : ℝ)))
    rw [hbdef]
    dsimp only
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (min_le_left _ _) (norm_sum_E_le s _) (norm_nonneg _) (by norm_num)
  have has : Summable (fun h => |a h|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hab hbs
  rw [le_div_iff₀ hpos]
  calc |∑ n ∈ s, (sawP (v n + θ) - sawP (v n))| * (2 * π ^ 2) = |∑' h, a h| := by
        rw [hsum.tsum_eq, ← Finset.mul_sum, abs_mul, abs_of_pos hpos, mul_comm]
    _ ≤ ∑' h, |a h| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := a) (by simpa using has)
    _ ≤ ∑' h, b h := Summable.tsum_le_tsum hab has hbs

private lemma card_Icc_int {a b : ℤ} (hab : a ≤ b) :
    ((Icc a b).card : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
  rw [Int.card_Icc]
  have h : ((b + 1 - a).toNat : ℤ) = b - a + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [← h]
  norm_cast

private lemma norm_expSum_le {A : ℝ} (hA : 1 ≤ A) {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {lam : ℝ} (hlam : 0 < lam)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) b, lam ≤ deriv (deriv f) t ∧ deriv (deriv f) t ≤ A * lam)
    {h : ℕ} (hh : 1 ≤ h) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * π * Complex.I * (((h : ℝ) * f n : ℝ) : ℂ))‖ ≤
      7 * A * ((b - a + 1 : ℤ) : ℝ) * √(h * lam) + 14 / √(h * lam) := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hx : 0 < (h : ℝ) * lam := by positivity
  set r := √((h : ℝ) * lam) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hx
  have hr2 : r ^ 2 = (h : ℝ) * lam := Real.sq_sqrt hx.le
  have hN : (1 : ℝ) ≤ ((b - a + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ b - a + 1)
  have hcard := norm_sum_E_le (Icc a b) (fun n => (h : ℝ) * f n)
  rw [card_Icc_int hab] at hcard
  have h14 : 0 ≤ 14 / r := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · rcases eq_or_lt_of_le hab with hab' | hab'
    · -- a = b: one term
      subst hab'
      have : ((a - a + 1 : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [this] at hcard ⊢
      have : 14 ≤ 14 / r := by rw [le_div_iff₀ hr0]; linarith
      nlinarith
    · -- second-derivative test for g = h * f
      have hg : ContDiff ℝ 2 (fun t => (h : ℝ) * f t) := contDiff_const.mul hf
      have hd1 : deriv (fun t => (h : ℝ) * f t) = fun t => (h : ℝ) * deriv f t :=
        deriv_const_mul_field' _
      have hd2 : deriv (deriv (fun t => (h : ℝ) * f t)) = fun t => (h : ℝ) * deriv (deriv f) t := by
        rw [hd1]; exact deriv_const_mul_field' _
      have hmain := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hab' hg hx
        (Or.inl fun t ht => by
          rw [hd2]; exact mul_le_mul_of_nonneg_left (hf'' t ht).1 (by positivity))
      rw [hd1] at hmain
      -- slope bound for f'
      have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
      have hup := (convex_Icc (a : ℝ) (b : ℝ)).image_sub_le_mul_sub_of_deriv_le
        hd.continuous.continuousOn (hd.differentiable one_ne_zero).differentiableOn
        (fun t ht => (hf'' t (interior_subset ht)).2)
      have hlo := (convex_Icc (a : ℝ) (b : ℝ)).mul_sub_le_image_sub_of_le_deriv
        hd.continuous.continuousOn (hd.differentiable one_ne_zero).differentiableOn
        (fun t ht => (hf'' t (interior_subset ht)).1)
      have hab'' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have ha := Set.left_mem_Icc.mpr hab''
      have hb := Set.right_mem_Icc.mpr hab''
      have h1 := hup a ha b hb hab''
      have h2 := hlo a ha b hb hab''
      set D : ℝ := (b : ℝ) - a with hD
      have hD0 : 0 ≤ D := by rw [hD]; linarith
      have hND : ((b - a + 1 : ℤ) : ℝ) = D + 1 := by rw [hD]; push_cast; ring
      have habs : |(h : ℝ) * deriv f b - (h : ℝ) * deriv f a| ≤ A * D * r ^ 2 := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg h), hr2,
          abs_of_nonneg (by nlinarith)]
        nlinarith
      beta_reduce at hmain
      rw [← hr] at hmain
      refine hmain.trans ?_
      rw [hND]
      have hinv : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
      have e1 : (A * D * r ^ 2 + 2) * (4 / r + 3) =
          4 * A * D * r + 3 * A * D * r ^ 2 + 8 * (1 / r) + 6 := by
        field_simp; ring
      calc (|(h : ℝ) * deriv f b - (h : ℝ) * deriv f a| + 2) * (4 / r + 3)
          ≤ (A * D * r ^ 2 + 2) * (4 / r + 3) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * A * D * r + 3 * A * D * r ^ 2 + 8 * (1 / r) + 6 := e1
        _ ≤ 7 * A * (D + 1) * r + 14 / r := by
            have : 14 / r = 14 * (1 / r) := by ring
            rw [this]
            have hADr : 0 ≤ A * D * r := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hr1 hADr]
  · -- large frequency: trivial bound
    refine hcard.trans ?_
    have : ((b - a + 1 : ℤ) : ℝ) ≤ 7 * A * ((b - a + 1 : ℤ) : ℝ) * r := by
      have h7 : (1 : ℝ) ≤ 7 * A * r := by nlinarith
      nlinarith
    linarith


private theorem abs_sum_sawtooth_le' {A : ℝ} (hA : 1 ≤ A) {a b : ℤ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) b, r ^ 6 ≤ deriv (deriv f) t ∧ deriv (deriv f) t ≤ A * r ^ 6) :
    |∑ n ∈ Icc a b, (Int.fract (f n) - 1 / 2)| ≤
      (36 * A + 42) * (((b - a + 1 : ℤ) : ℝ) * r ^ 2 + 1 / r ^ 3) := by
  set N : ℝ := ((b - a + 1 : ℤ) : ℝ) with hNdef
  have hN : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : (1:ℤ) ≤ b - a + 1)
  set Δ := r ^ 2 with hΔdef
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ ≤ 1 := by rw [hΔdef]; nlinarith
  have hr6 : 0 < r ^ 6 := by positivity
  set S : ℕ → ℝ := fun h =>
    ‖∑ n ∈ Icc a b, Complex.exp (2 * π * Complex.I * (((h : ℝ) * f n : ℝ) : ℂ))‖ with hSdef
  set T := (∑' h : ℕ, min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2) / (2 * π ^ 2) with hTdef
  have hπ : 1 ≤ π := by linarith [Real.two_le_pi]
  -- the frequency sum
  have hsum : ∑' h : ℕ, min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2 ≤
      2 * π * (35 * A * N * r ^ 4 + 42 / r) := by
    apply Real.tsum_le_of_sum_range_le (fun h => by positivity)
    intro n
    have hterm : ∀ h ∈ Icc 1 n, min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2 ≤
        2 * π * (7 * A * N * r ^ 3 * (min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 * √(h : ℝ)) +
          14 / r ^ 3 * (min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 / √(h : ℝ))) := by
      intro h hh
      have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
      have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      have hs : 0 < √(h : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hSb := norm_expSum_le hA hab hf hr6 hf'' hh1
      have hsq : √((h : ℝ) * r ^ 6) = √(h : ℝ) * r ^ 3 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg h), show r ^ 6 = (r ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq] at hSb
      have hmin : min 2 (2 * π * h * Δ) ≤ 2 * π * min 1 ((h : ℝ) * r ^ 2) := by
        rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
        exact min_le_min (by linarith) (le_of_eq (by rw [hΔdef]; ring))
      calc min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2
          ≤ 2 * π * min 1 ((h : ℝ) * r ^ 2) *
              (7 * A * N * (√(h : ℝ) * r ^ 3) + 14 / (√(h : ℝ) * r ^ 3)) / (h : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hmin hSb (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    calc ∑ h ∈ range n, min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2
        ≤ ∑ h ∈ Icc 1 n, min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2 := by
          have hsub : range n ⊆ insert 0 (Icc 1 n) := by
            intro h hh; simp only [mem_range, mem_insert, mem_Icc] at hh ⊢; omega
          calc _ ≤ ∑ h ∈ insert 0 (Icc 1 n), min 2 (2 * π * h * Δ) * S h / (h : ℝ) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = _ := by rw [sum_insert (by simp)]; simp
      _ ≤ ∑ h ∈ Icc 1 n, 2 * π * (7 * A * N * r ^ 3 * (min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 *
            √(h : ℝ)) + 14 / r ^ 3 * (min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 / √(h : ℝ))) :=
          sum_le_sum hterm
      _ = 2 * π * (7 * A * N * r ^ 3 * ∑ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 *
            √(h : ℝ) + 14 / r ^ 3 * ∑ h ∈ Icc 1 n, min 1 ((h : ℝ) * r ^ 2) / (h : ℝ) ^ 2 /
            √(h : ℝ)) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * π * (7 * A * N * r ^ 3 * (5 * r) + 14 / r ^ 3 * (3 * r ^ 2)) := by
          gcongr
          · exact sum_min_div_mul_sqrt_le hr0 hr1 n
          · exact sum_min_div_div_sqrt_le hr0 n
      _ = 2 * π * (35 * A * N * r ^ 4 + 42 / r) := by field_simp; ring
  have hT : T ≤ 35 * A * N * r ^ 4 + 42 / r := by
    rw [hTdef, div_le_iff₀ (by positivity)]
    have : 0 ≤ 35 * A * N * r ^ 4 + 42 / r := by positivity
    calc _ ≤ 2 * π * (35 * A * N * r ^ 4 + 42 / r) := hsum
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hπ
            (by positivity : (0:ℝ) ≤ 2 * π * (35 * A * N * r ^ 4 + 42 / r))
          nlinarith
  have hplus : |∑ n ∈ Icc a b, (sawP (f n + Δ) - sawP (f n))| ≤ T := by
    have := abs_sum_sawP_sub_le (Icc a b) (fun n => f n) Δ
    rwa [abs_of_pos hΔ0] at this
  have hminus : |∑ n ∈ Icc a b, (sawP (f n + -Δ) - sawP (f n))| ≤ T := by
    have := abs_sum_sawP_sub_le (Icc a b) (fun n => f n) (-Δ)
    rwa [abs_neg, abs_of_pos hΔ0] at this
  have hcard := card_Icc_int hab
  have hlow : (∑ n ∈ Icc a b, (sawP (f n + Δ) - sawP (f n))) / Δ - N * Δ / 2 ≤
      ∑ n ∈ Icc a b, (Int.fract (f n) - 1 / 2) := by
    calc _ = ∑ n ∈ Icc a b, ((sawP (f n + Δ) - sawP (f n)) / Δ - Δ / 2) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
            hcard, ← hNdef]
      _ ≤ _ := sum_le_sum fun n _ => (sandwich hΔ0 hΔ1 _).1
  have hupp : ∑ n ∈ Icc a b, (Int.fract (f n) - 1 / 2) ≤
      -(∑ n ∈ Icc a b, (sawP (f n + -Δ) - sawP (f n))) / Δ + N * Δ / 2 := by
    calc _ ≤ ∑ n ∈ Icc a b, ((sawP (f n) - sawP (f n - Δ)) / Δ + Δ / 2) :=
          sum_le_sum fun n _ => (sandwich hΔ0 hΔ1 _).2
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
            Finset.sum_const, nsmul_eq_mul, hcard, ← hNdef, ← sub_eq_add_neg]
          ring
  have habs : |∑ n ∈ Icc a b, (Int.fract (f n) - 1 / 2)| ≤ T / Δ + N * Δ / 2 := by
    rw [abs_le]
    have h1 := (abs_le.mp hplus).1
    have h2 := (abs_le.mp hminus).1
    constructor
    · have : -T / Δ ≤ (∑ n ∈ Icc a b, (sawP (f n + Δ) - sawP (f n))) / Δ :=
        div_le_div_of_nonneg_right h1 hΔ0.le
      rw [neg_div] at this
      linarith
    · have : -(∑ n ∈ Icc a b, (sawP (f n + -Δ) - sawP (f n))) / Δ ≤ T / Δ :=
        div_le_div_of_nonneg_right (by linarith) hΔ0.le
      linarith
  refine habs.trans ?_
  have hTD : T / Δ ≤ 35 * A * N * r ^ 2 + 42 / r ^ 3 := by
    rw [div_le_iff₀ hΔ0]
    calc T ≤ 35 * A * N * r ^ 4 + 42 / r := hT
      _ = (35 * A * N * r ^ 2 + 42 / r ^ 3) * Δ := by rw [hΔdef]; field_simp
  have : 0 ≤ N * r ^ 2 := by positivity
  have : 0 ≤ 1 / r ^ 3 := by positivity
  rw [hΔdef] at hTD ⊢
  have e : 42 / r ^ 3 = 42 * (1 / r ^ 3) := by ring
  rw [e] at hTD
  nlinarith

end Sawtooth

/-! ### Lattice points under a shifted hyperbola -/

section Hyperbola

open Real Topology

private lemma abs_log_midpoint_sub_inv_le {t : ℝ} (ht : 1 ≤ t) :
    |Real.log (t + 1 / 2) - Real.log (t - 1 / 2) - 1 / t| ≤ 1 / (2 * t ^ 3) := by
  have ht0 : 0 < t := by linarith
  set u := 1 / (2 * t) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have habs : |u| < 1 := by rw [abs_of_pos hu0]; linarith
  have habs' : |-u| < 1 := by rw [abs_neg]; exact habs
  have h1 := Real.abs_log_sub_add_sum_range_le habs 2
  have h2 := Real.abs_log_sub_add_sum_range_le habs' 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_pos hu0] at h1 h2
  norm_num at h1 h2
  have hb : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hu0 3]
  have e1 : Real.log (t + 1 / 2) = Real.log t + Real.log (1 + u) := by
    rw [← Real.log_mul ht0.ne' (by linarith)]; congr 1; rw [hu]; field_simp
  have e2 : Real.log (t - 1 / 2) = Real.log t + Real.log (1 - u) := by
    rw [← Real.log_mul ht0.ne' (by linarith)]; congr 1; rw [hu]; field_simp
  have e3 : 1 / t = 2 * u := by rw [hu]; field_simp
  have e4 : 1 / (2 * t ^ 3) = 4 * u ^ 3 := by rw [hu]; field_simp; ring
  rw [e1, e2, e3, e4]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

private lemma inv_cube_le_telescope {j : ℝ} (hj : 1 ≤ j) :
    1 / j ^ 3 ≤ (1 / (j - 1 / 2) ^ 2 - 1 / (j + 1 / 2) ^ 2) / 2 := by
  have hj0 : 0 < j := by linarith
  have hp : 0 < (j - 1 / 2) ^ 2 := by have : 0 < j - 1 / 2 := by linarith
                                      positivity
  have hq : 0 < (j + 1 / 2) ^ 2 := by positivity
  have e : 1 / (j - 1 / 2) ^ 2 - 1 / (j + 1 / 2) ^ 2 =
      2 * j / ((j - 1 / 2) ^ 2 * (j + 1 / 2) ^ 2) := by
    rw [div_sub_div _ _ hp.ne' hq.ne']; congr 1; ring
  rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e2 : (j - 1 / 2) ^ 2 * (j + 1 / 2) ^ 2 = (j ^ 2 - 1 / 4) ^ 2 := by ring
  rw [e2]
  have h3 : 0 < j ^ 2 - 1 / 4 := by nlinarith
  have h4 : (j ^ 2 - 1 / 4) ^ 2 ≤ (j ^ 2) ^ 2 := pow_le_pow_left₀ h3.le (by linarith) 2
  nlinarith

-- Second-order expansion of a shifted harmonic sum.
private lemma exists_harmonic_shift {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n →
      |∑ m ∈ range n, 1 / ((m : ℝ) + a) - Real.log (n + a - 1 / 2) - c| ≤ 1 / (n : ℝ) ^ 2 := by
  set x : ℕ → ℝ := fun k => ∑ m ∈ range (k + 1), 1 / ((m : ℝ) + a) -
    Real.log ((k + 1 : ℕ) + a - 1 / 2) with hx
  -- one step
  have hstep : ∀ k : ℕ, |x (k + 1) - x k| ≤
      (1 / ((k : ℝ) + 1 - 1 / 2) ^ 2 - 1 / ((k : ℝ) + 1 + 1 / 2) ^ 2) / 4 := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have ht : (1 : ℝ) ≤ (k : ℝ) + 1 + a := by linarith
    have he := abs_log_midpoint_sub_inv_le ht
    have hdiff : x (k + 1) - x k = -(Real.log ((k : ℝ) + 1 + a + 1 / 2) -
        Real.log ((k : ℝ) + 1 + a - 1 / 2) - 1 / ((k : ℝ) + 1 + a)) := by
      simp only [hx]
      rw [Finset.sum_range_succ (fun m : ℕ => 1 / ((m : ℝ) + a)) (k + 1)]
      generalize (∑ m ∈ range (k + 1), 1 / ((m : ℝ) + a)) = S
      push_cast
      ring
    rw [hdiff, abs_neg]
    refine he.trans ?_
    have hmono : 1 / (2 * ((k : ℝ) + 1 + a) ^ 3) ≤ 1 / (2 * ((k : ℝ) + 1) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1 + a) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    refine hmono.trans ?_
    have := inv_cube_le_telescope hk
    rw [show 1 / (2 * ((k : ℝ) + 1) ^ 3) = (1 / ((k : ℝ) + 1) ^ 3) / 2 by field_simp]
    linarith
  -- telescoped bound
  have htel : ∀ k j : ℕ, |x (k + j) - x k| ≤
      (1 / ((k : ℝ) + 1 - 1 / 2) ^ 2 - 1 / ((k + j : ℕ) + 1 - 1 / 2) ^ 2) / 4 := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hstep (k + j)
      have e : ((k + j : ℕ) : ℝ) + 1 + 1 / 2 = ((k + (j + 1) : ℕ) : ℝ) + 1 - 1 / 2 := by
        push_cast; ring
      rw [e] at h
      rw [show k + (j + 1) = (k + j) + 1 by ring]
      calc |x (k + j + 1) - x k| ≤ |x (k + j + 1) - x (k + j)| + |x (k + j) - x k| := by
            have := abs_sub_le (x (k + j + 1)) (x (k + j)) (x k); linarith
        _ ≤ _ := by
            have e2 : ((k + j + 1 : ℕ) : ℝ) = ((k + (j + 1) : ℕ) : ℝ) := by push_cast; ring
            rw [e2]
            push_cast at h ih ⊢
            linarith
  have hbound : ∀ k j : ℕ, |x (k + j) - x k| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k j
    refine (htel k j).trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 0 ≤ 1 / (((k + j : ℕ) : ℝ) + 1 - 1 / 2) ^ 2 := by positivity
    have h2 : 1 / ((k : ℝ) + 1 - 1 / 2) ^ 2 ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have : 4 / ((k : ℝ) + 1) ^ 2 / 4 = 1 / ((k : ℝ) + 1) ^ 2 := by ring
    linarith
  -- Cauchy
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (1 / ((N : ℝ) + 1))) (fun n m N hn hm => ?_) ?_
    · rw [Real.dist_eq]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h1 := hbound N i
      have h2 := hbound N j
      calc |x (N + i) - x (N + j)| ≤ |x (N + i) - x N| + |x (N + j) - x N| := by
            have := abs_sub_le (x (N + i)) (x N) (x (N + j))
            rw [abs_sub_comm (x N) (x (N + j))] at this; linarith
        _ ≤ _ := by
            have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
            have : 1 / ((N : ℝ) + 1) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity); nlinarith
            linarith
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ht : Tendsto (fun j : ℕ => k + j) atTop atTop := by
    simpa [add_comm] using tendsto_add_atTop_nat k
  have hlim : Tendsto (fun j => |x (k + j) - x k|) atTop (𝓝 |c - x k|) :=
    ((hc.comp ht).sub_const _).abs
  have := le_of_tendsto' hlim (fun j => hbound k j)
  have e : ∑ m ∈ range (k + 1), 1 / ((m : ℝ) + a) - Real.log (((k + 1 : ℕ) : ℝ) + a - 1 / 2) - c
      = -(c - x k) := by simp only [hx]; ring
  rw [e, abs_neg]
  push_cast at this ⊢
  exact this


-- Natural floor of a nonnegative real, as a real.
private lemma natFloor_eq_sub_fract {w : ℝ} (hw : 0 ≤ w) : (⌊w⌋₊ : ℝ) = w - Int.fract w := by
  rw [natCast_floor_eq_intCast_floor hw, Int.self_sub_fract]

private lemma harmonic_shift_expansion {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T →
      |∑ m ∈ range ⌊T - a + 1⌋₊, 1 / ((m : ℝ) + a) - Real.log T - c +
        (Int.fract (T - a) - 1 / 2) / T| ≤ 5 / T ^ 2 := by
  obtain ⟨c, hc⟩ := exists_harmonic_shift ha
  refine ⟨c, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set n := ⌊T - a + 1⌋₊ with hn
  have hw : 0 ≤ T - a + 1 := by linarith
  have hnR : (n : ℝ) = T - a + 1 - Int.fract (T - a) := by
    rw [hn, natFloor_eq_sub_fract hw, Int.fract_add_one]
  have hf0 := Int.fract_nonneg (T - a)
  have hf1 := Int.fract_lt_one (T - a)
  have hn1 : 1 ≤ n := by
    rw [hn]; exact Nat.le_floor (by push_cast; linarith)
  have hnT : T / 2 ≤ (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hnR]; rcases le_or_gt 2 T with h | h <;> nlinarith
  set ψ := Int.fract (T - a) - 1 / 2 with hψ
  have hψ1 : |ψ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hlogarg : (n : ℝ) + a - 1 / 2 = T - ψ := by rw [hnR, hψ]; ring
  have h1 := hc n hn1
  rw [hlogarg] at h1
  have h2 : 1 / (n : ℝ) ^ 2 ≤ 4 / T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- log (T - ψ) = log T + log (1 - ψ / T)
  have hx : |ψ / T| < 1 := by
    rw [abs_div, abs_of_pos hT0, div_lt_one hT0]; linarith
  have h3 := Real.abs_log_sub_add_sum_range_le hx 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.cast_zero,
    zero_add, div_one] at h3
  have hxle : |ψ / T| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0]; nlinarith
  have h4 : |ψ / T| ^ (1 + 1) / (1 - |ψ / T|) ≤ 1 / (2 * T ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    have : |ψ / T| ^ (1 + 1) = ψ ^ 2 / T ^ 2 := by rw [abs_div, div_pow, sq_abs, abs_of_pos hT0]
    rw [this]
    have hψ2 : ψ ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg ψ, sq_abs ψ]
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / (2 * T ^ 2) * (1 - |ψ / T|) * T ^ 2 = (1 - |ψ / T|) / 2 := by field_simp
    rw [e]; linarith
  have e5 : Real.log (1 - ψ / T) = Real.log (T - ψ) - Real.log T := by
    rw [← Real.log_div (by linarith [le_abs_self ψ]) hT0.ne']; congr 1; field_simp
  rw [e5] at h3
  have h5 : |Real.log (T - ψ) - Real.log T + ψ / T| ≤ 1 / (2 * T ^ 2) := by
    have := h3.trans h4; rwa [show ψ / T + (Real.log (T - ψ) - Real.log T) =
      Real.log (T - ψ) - Real.log T + ψ / T by ring] at this
  calc |∑ m ∈ range n, 1 / ((m : ℝ) + a) - Real.log T - c + ψ / T|
      = |(∑ m ∈ range n, 1 / ((m : ℝ) + a) - Real.log (T - ψ) - c) +
          (Real.log (T - ψ) - Real.log T + ψ / T)| := by congr 1; ring
    _ ≤ |∑ m ∈ range n, 1 / ((m : ℝ) + a) - Real.log (T - ψ) - c| +
          |Real.log (T - ψ) - Real.log T + ψ / T| := abs_add_le _ _
    _ ≤ 4 / T ^ 2 + 1 / (2 * T ^ 2) := add_le_add (h1.trans h2) h5
    _ ≤ 5 / T ^ 2 := by
        rw [show 4 / T ^ 2 + 1 / (2 * T ^ 2) = (9 / 2) / T ^ 2 by field_simp; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private noncomputable def clampId (u s : ℝ) : ℝ :=
  u / 2 + (s - u / 2) * Real.smoothTransition ((s - u / 2) / (u / 2))

private lemma clampId_contDiff (u : ℝ) : ContDiff ℝ 2 (clampId u) := by
  unfold clampId
  apply contDiff_const.add
  apply (contDiff_id.sub contDiff_const).mul
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma half_le_clampId {u : ℝ} (hu : 0 < u) (s : ℝ) : u / 2 ≤ clampId u s := by
  unfold clampId
  rcases le_or_gt (u / 2) s with h | h
  · have := Real.smoothTransition.nonneg ((s - u / 2) / (u / 2))
    nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))]
    simp

private lemma clampId_eq {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : u ≤ s) : clampId u s = s := by
  unfold clampId
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
  ring

-- The smooth extension of `t ↦ Y / (t + a) - b`.
private noncomputable def hypExt (u Y a b : ℝ) (t : ℝ) : ℝ := Y / clampId u (t + a) - b

private lemma hypExt_contDiff {u : ℝ} (hu : 0 < u) (Y a b : ℝ) : ContDiff ℝ 2 (hypExt u Y a b) := by
  unfold hypExt
  refine ContDiff.sub ?_ contDiff_const
  refine contDiff_const.div ((clampId_contDiff u).comp (contDiff_id.add contDiff_const)) ?_
  intro t
  exact (lt_of_lt_of_le (by linarith) (half_le_clampId hu (t + a))).ne'

private lemma hypExt_eq {u : ℝ} (hu : 0 < u) {Y a b t : ℝ} (ht : u ≤ t + a) :
    hypExt u Y a b t = Y / (t + a) - b := by
  unfold hypExt; rw [clampId_eq hu ht]

private lemma hypExt_deriv2 {u : ℝ} (hu : 0 < u) {Y a b t : ℝ} (ht : u < t + a) :
    deriv (deriv (hypExt u Y a b)) t = 2 * Y / (t + a) ^ 3 := by
  -- near any point with u < t + a, hypExt agrees with Y / (t + a) - b
  have hopen : IsOpen {t' : ℝ | u < t' + a} :=
    isOpen_lt continuous_const (continuous_id.add continuous_const)
  have hev : ∀ t' ∈ {t' : ℝ | u < t' + a},
      hypExt u Y a b =ᶠ[𝓝 t'] fun s => Y / (s + a) - b := by
    intro t' ht'
    filter_upwards [hopen.mem_nhds ht'] with s hs
    exact hypExt_eq hu (le_of_lt hs)
  have hd1 : ∀ t' ∈ {t' : ℝ | u < t' + a}, deriv (hypExt u Y a b) t' = -Y / (t' + a) ^ 2 := by
    intro t' ht'
    have hne : t' + a ≠ 0 := by have : (0:ℝ) < t' + a := by simp at ht'; linarith
                                exact this.ne'
    rw [(hev t' ht').deriv_eq]
    have h : HasDerivAt (fun s => Y / (s + a) - b) (Y * (-1 / (t' + a) ^ 2)) t' := by
      have h0 := ((((hasDerivAt_id t').add_const a).inv hne).const_mul Y).sub_const b
      convert h0 using 1
      · ext s; simp [div_eq_mul_inv]
      · simp
    rw [h.deriv]
    field_simp
  have hev2 : deriv (hypExt u Y a b) =ᶠ[𝓝 t] fun s => -Y / (s + a) ^ 2 := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact hd1 s hs
  rw [hev2.deriv_eq]
  have hne : t + a ≠ 0 := by linarith
  have hne2 : (t + a) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have h : HasDerivAt (fun s => -Y / (s + a) ^ 2)
      (-Y * (-((2 : ℕ) * (t + a) ^ (2 - 1) * 1) / ((t + a) ^ 2) ^ 2)) t := by
    have h0 := ((((hasDerivAt_id t).add_const a).pow 2).inv hne2).const_mul (-Y)
    convert h0 using 1
    · ext s; simp [div_eq_mul_inv]
    · simp
  rw [h.deriv]
  field_simp
  ring

private lemma sum_Icc_natCast {p q : ℕ} (F : ℝ → ℝ) :
    ∑ m ∈ Icc p q, F (m : ℝ) = ∑ z ∈ Icc (p : ℤ) (q : ℤ), F (z : ℝ) := by
  apply Finset.sum_nbij' (fun m : ℕ => (m : ℤ)) (fun z : ℤ => z.toNat)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro z hz; simp only [mem_Icc] at hz ⊢; omega
  · intro m _; simp
  · intro z hz; simp only [mem_Icc] at hz; simp; omega
  · intro m _; simp

private lemma abs_sum_block_le {a b Y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hY : 1 ≤ Y) {U q : ℕ}
    (hU : 1 ≤ U) (hUY : Y ≤ 4 * (U : ℝ) ^ 3) (hUq : U ≤ q) (hq : q < 2 * U) :
    |∑ m ∈ Icc U q, (Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2)| ≤
      330 * (Y ^ ((1 : ℝ) / 3) + 2 * U * √(U : ℝ) / √Y) := by
  have hU0 : (0:ℝ) < U := by exact_mod_cast hU
  have hY0 : 0 < Y := by linarith
  set ρ := Y / (4 * (U:ℝ) ^ 3) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by positivity)]; exact hUY
  set r := ρ ^ ((6:ℕ)⁻¹ : ℝ) with hr
  have hr6 : r ^ 6 = ρ := Real.rpow_inv_natCast_pow hρ0.le (by norm_num)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hρ0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hρ0.le hρ1 (by positivity)
  have hf := hypExt_contDiff hU0 Y a b
  have hqR : (q:ℝ) + 1 ≤ 2 * U := by exact_mod_cast hq
  have hf'' : ∀ t ∈ Set.Icc (((U:ℤ)):ℝ) (((q:ℤ)):ℝ),
      r ^ 6 ≤ deriv (deriv (hypExt U Y a b)) t ∧
        deriv (deriv (hypExt U Y a b)) t ≤ 8 * r ^ 6 := by
    intro t ht
    simp only [Int.cast_natCast, Set.mem_Icc] at ht
    have hs1 : (U:ℝ) < t + a := by linarith
    have hs2 : t + a ≤ 2 * U := by linarith
    rw [hypExt_deriv2 hU0 hs1, hr6, hρ]
    have hta : 0 < t + a := by linarith
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (t + a) ^ 3 ≤ (2 * U) ^ 3 := pow_le_pow_left₀ hta.le hs2 3
      nlinarith
    · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (U:ℝ) ^ 3 ≤ (t + a) ^ 3 := pow_le_pow_left₀ hU0.le hs1.le 3
      nlinarith
  have hmain := abs_sum_sawtooth_le' (by norm_num : (1:ℝ) ≤ 8)
    (by exact_mod_cast hUq : (U:ℤ) ≤ q) hf hr0 hr1 hf''
  have hsum : ∑ m ∈ Icc U q, (Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2) =
      ∑ z ∈ Icc (U:ℤ) (q:ℤ), (Int.fract (hypExt U Y a b z) - 1 / 2) := by
    rw [← sum_Icc_natCast (fun t => Int.fract (hypExt U Y a b t) - 1 / 2)]
    refine sum_congr rfl fun m hm => ?_
    have hmU : (U:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    rw [hypExt_eq hU0 (by linarith)]
  rw [hsum]
  refine hmain.trans ?_
  set N : ℝ := (((q:ℤ) - (U:ℤ) + 1 : ℤ) : ℝ) with hNdef
  have hN : N ≤ U := by rw [hNdef]; push_cast; linarith
  have hN0 : 0 ≤ N := by
    rw [hNdef]; have : (U:ℝ) ≤ q := by exact_mod_cast hUq
    push_cast; linarith
  have h1 : N * r ^ 2 ≤ Y ^ ((1:ℝ) / 3) := by
    have hc : (Y ^ ((1:ℝ) / 3)) ^ 3 = Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0), hc,
      mul_pow, ← pow_mul, hr6, hρ]
    have : N ^ 3 ≤ (U:ℝ) ^ 3 := pow_le_pow_left₀ hN0 hN 3
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hU0 3]
  have h2 : 1 / r ^ 3 = 2 * U * √(U:ℝ) / √Y := by
    have hsU := Real.sq_sqrt hU0.le
    have hsY := Real.sq_sqrt hY0.le
    have hsY0 : 0 < √Y := Real.sqrt_pos.mpr hY0
    rw [← pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)]
    rw [div_pow, div_pow, one_pow, ← pow_mul, hr6, hρ, mul_pow, mul_pow, hsU, hsY]
    field_simp
    ring
  rw [h2] at *
  nlinarith

private lemma abs_sum_hyperbola_sawtooth_le {a b Y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hY : 1 ≤ Y)
    {n : ℕ}
    (hn : (n : ℝ) ≤ 2 * √Y) :
    |∑ m ∈ range n, (Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2)| ≤
      5000 * Y ^ ((1 : ℝ) / 3) * (1 + Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  set g : ℕ → ℝ := fun m => Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2 with hgdef
  have hg : ∀ m, |g m| ≤ 1 / 2 := by
    intro m; simp only [hgdef]; rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (Y / ((m : ℝ) + a) - b),
      Int.fract_lt_one (Y / ((m : ℝ) + a) - b)]
  -- w = Y^(1/6)
  set w := Y ^ ((6:ℕ)⁻¹ : ℝ) with hw
  have hw6 : w ^ 6 = Y := Real.rpow_inv_natCast_pow hY0.le (by norm_num)
  have hw1 : 1 ≤ w := Real.one_le_rpow hY (by positivity)
  have hw0 : 0 < w := by linarith
  have hY3 : Y ^ ((1:ℝ) / 3) = w ^ 2 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hsY : √Y = w ^ 3 := by
    rw [← hw6, show w ^ 6 = (w ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hY3]
  rw [hsY] at hn
  set U0 : ℕ := ⌊w ^ 2⌋₊ + 1 with hU0def
  have hU01 : 1 ≤ U0 := by omega
  have hU0R : w ^ 2 < (U0 : ℝ) := by rw [hU0def]; push_cast; exact Nat.lt_floor_add_one _
  have hU0R' : (U0 : ℝ) ≤ w ^ 2 + 1 := by
    rw [hU0def]; push_cast; linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ w ^ 2)]
  rw [← sum_filter_add_sum_filter_not (range n) (· < U0)]
  -- small indices
  have hsmall : |∑ m ∈ (range n).filter (· < U0), g m| ≤ (U0 : ℝ) / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ (range n).filter (· < U0), |g m| ≤ ∑ m ∈ (range n).filter (· < U0), (1 / 2 : ℝ) :=
          sum_le_sum fun m _ => hg m
      _ = ((range n).filter (· < U0)).card * (1 / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (U0 : ℝ) * (1 / 2) := by
          gcongr
          have : (range n).filter (· < U0) ⊆ range U0 := by
            intro m hm; simp only [mem_filter, mem_range] at hm ⊢; exact hm.2
          exact_mod_cast (card_le_card this).trans (card_range U0).le
      _ = (U0 : ℝ) / 2 := by ring
  -- large indices, grouped dyadically
  set s := (range n).filter (fun m => ¬ m < U0) with hs
  set J := Nat.log 2 n with hJ
  have hmaps : ∀ m ∈ s, Nat.log 2 (m / U0) ∈ range (J + 1) := by
    intro m hm
    simp only [hs, mem_filter, mem_range] at hm
    rw [mem_range, Nat.lt_succ_iff, hJ]
    exact (Nat.log_mono_right (Nat.div_le_self m U0)).trans (Nat.log_mono_right hm.1.le)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ j ∈ range (J + 1),
      |∑ m ∈ s with Nat.log 2 (m / U0) = j, g m| ≤ 330 * (w ^ 2 + 6 * w ^ 2) := by
    intro j _
    set U := U0 * 2 ^ j with hU
    set q := min (n - 1) (U0 * 2 ^ (j + 1) - 1) with hq
    have hfib : s.filter (fun m => Nat.log 2 (m / U0) = j) = Icc U q := by
      ext m
      simp only [hs, mem_filter, mem_range, mem_Icc, hU, hq]
      have hU0pos : 0 < U0 := hU01
      constructor
      · rintro ⟨⟨hmn, hmU⟩, hj⟩
        have hm1 : 1 ≤ m / U0 := (Nat.one_le_div_iff hU0pos).mpr (by omega)
        have hlog := (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mp hj
        have h1 : U0 * 2 ^ j ≤ m := by
          have := hlog.1; rw [Nat.le_div_iff_mul_le hU0pos] at this; linarith
        have h2 : m < U0 * 2 ^ (j + 1) := by
          have := hlog.2; rw [Nat.div_lt_iff_lt_mul hU0pos] at this; linarith
        refine ⟨h1, le_min (by omega) (by omega)⟩
      · rintro ⟨h1, h2⟩
        have h2a := (le_min_iff.mp h2).1
        have h2b := (le_min_iff.mp h2).2
        have hpos : 0 < U0 * 2 ^ (j + 1) := by positivity
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hmU : U0 ≤ m := le_trans (Nat.le_mul_of_pos_right U0 (by positivity)) h1
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by
          have := (Nat.one_le_div_iff hU01).mpr hmU; omega⟩)]
        constructor
        · rw [Nat.le_div_iff_mul_le hU01]; linarith
        · rw [Nat.div_lt_iff_lt_mul hU01]; have : m < U0 * 2 ^ (j + 1) := by omega
          linarith
    rw [hfib]
    rcases lt_or_ge q U with hqU | hqU
    · rw [Icc_eq_empty (by omega), sum_empty, abs_zero]; positivity
    · have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hUR : (U0 : ℝ) ≤ U := by
        have : U0 ≤ U := Nat.le_mul_of_pos_right U0 (by positivity)
        exact_mod_cast this
      have hUY : Y ≤ 4 * (U : ℝ) ^ 3 := by
        have : w ^ 2 < (U : ℝ) := lt_of_lt_of_le hU0R hUR
        have h3 : (w ^ 2) ^ 3 ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) this.le 3
        rw [← hw6]; nlinarith
      have hq2 : q < 2 * U := by
        have : q ≤ U0 * 2 ^ (j + 1) - 1 := min_le_right _ _
        have : U0 * 2 ^ (j + 1) = 2 * U := by rw [hU, pow_succ]; ring
        omega
      have hb := abs_sum_block_le (b := b) ha ha1 hY hU1 hUY hqU hq2
      rw [hY3, hsY] at hb
      refine hb.trans ?_
      -- U ≤ q < n ≤ 2 w^3
      have hqn : q ≤ n - 1 := min_le_left _ _
      have hUn : (U : ℝ) + 1 ≤ n := by
        have : U + 1 ≤ n := by omega
        exact_mod_cast this
      have hU2 : (U : ℝ) ≤ 2 * w ^ 3 := by linarith
      have hUpos : (0:ℝ) < U := by exact_mod_cast hU1
      have hsU := Real.sq_sqrt hUpos.le
      have hsU0 := Real.sqrt_nonneg (U : ℝ)
      -- 2 U √U / w^3 ≤ 6 w^2  ⟸  (2 U √U)^2 = 4 U^3 ≤ 36 w^10
      have key : 2 * U * √(U : ℝ) / w ^ 3 ≤ 6 * w ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hlhs : 0 ≤ 2 * U * √(U : ℝ) := by positivity
        rw [← pow_le_pow_iff_left₀ hlhs (by positivity) (by norm_num : (2:ℕ) ≠ 0)]
        have e : (2 * (U:ℝ) * √(U : ℝ)) ^ 2 = 4 * (U:ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, hsU]; ring
        rw [e]
        have h3 : (U : ℝ) ^ 3 ≤ (2 * w ^ 3) ^ 3 := pow_le_pow_left₀ hUpos.le hU2 3
        have hw9 : w ^ 9 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
        nlinarith
      nlinarith
  have hcount : ((range (J + 1)).card : ℝ) ≤ 2 + 2 * Real.log Y := by
    rw [card_range]; push_cast
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [hJ, h0, Nat.log_zero_right]; norm_num; nlinarith [Real.log_nonneg hY]
    · have hp : 2 ^ J ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hpR : (2 : ℝ) ^ J ≤ n := by exact_mod_cast hp
      have hl : (J : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpR
      have hn' : (n : ℝ) ≤ 2 * Y := by
        have : w ^ 3 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      have hl2 : Real.log n ≤ Real.log 2 + Real.log Y := by
        rw [← Real.log_mul (by norm_num) hY0.ne']
        exact Real.log_le_log (by exact_mod_cast hpos) hn'
      have hlog2 : 1 / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); norm_num at this ⊢
        linarith
      have hlogY := Real.log_nonneg hY
      -- J ≤ 1 + log Y / log 2 ≤ 1 + 2 log Y
      have : (J : ℝ) ≤ 1 + 2 * Real.log Y := by
        by_contra hcon
        push Not at hcon
        have : (1 + 2 * Real.log Y) * Real.log 2 < (J : ℝ) * Real.log 2 :=
          mul_lt_mul_of_pos_right hcon (by linarith)
        nlinarith
      linarith
  have hlarge : |∑ j ∈ range (J + 1), ∑ m ∈ s with Nat.log 2 (m / U0) = j, g m| ≤
      (2 + 2 * Real.log Y) * (330 * (w ^ 2 + 6 * w ^ 2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum hblock).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcount (by positivity)
  have hlogY := Real.log_nonneg hY
  calc |∑ m ∈ (range n).filter (· < U0), g m +
        ∑ j ∈ range (J + 1), ∑ m ∈ s with Nat.log 2 (m / U0) = j, g m|
      ≤ |∑ m ∈ (range n).filter (· < U0), g m| +
        |∑ j ∈ range (J + 1), ∑ m ∈ s with Nat.log 2 (m / U0) = j, g m| := abs_add_le _ _
    _ ≤ (U0 : ℝ) / 2 + (2 + 2 * Real.log Y) * (330 * (w ^ 2 + 6 * w ^ 2)) :=
        add_le_add hsmall hlarge
    _ ≤ 5000 * w ^ 2 * (1 + Real.log Y) := by nlinarith [pow_pos hw0 2]

-- Counting `k` with `k + b ≤ Z`.
private lemma filter_range_add_le {b Z : ℝ} (hb1 : b ≤ 1) (hZ : 0 ≤ Z) {K : ℕ}
    (hK : ⌊Z - b + 1⌋₊ ≤ K) :
    (range K).filter (fun k : ℕ => (k : ℝ) + b ≤ Z) = range ⌊Z - b + 1⌋₊ := by
  ext k
  simp only [mem_filter, mem_range]
  have hw : 0 ≤ Z - b + 1 := by linarith
  have key : k < ⌊Z - b + 1⌋₊ ↔ (k : ℝ) + b ≤ Z := by
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hw]; push_cast; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨_, h⟩; exact key.mpr h
  · intro h; exact ⟨lt_of_lt_of_le h hK, key.mp h⟩

private lemma card_filter_product {α β : Type*} (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card = ∑ x ∈ A, (B.filter (fun y => P x y)).card := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

private lemma card_filter_product_right {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card = ∑ y ∈ B, (A.filter (fun x => P x y)).card := by
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter]

-- The hyperbola identity.
private lemma lattice_card_eq {a b Y : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hY : 1 ≤ Y) :
    ((((range (⌊Y / b⌋₊ + 1)) ×ˢ (range (⌊Y / a⌋₊ + 1))).filter
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y)).card : ℝ) =
      ∑ m ∈ range ⌊√Y - a + 1⌋₊, (⌊Y / ((m : ℝ) + a) - b + 1⌋₊ : ℝ) +
        ∑ k ∈ range ⌊√Y - b + 1⌋₊, (⌊Y / ((k : ℝ) + b) - a + 1⌋₊ : ℝ) -
        (⌊√Y - a + 1⌋₊ : ℝ) * (⌊√Y - b + 1⌋₊ : ℝ) := by
  set T := √Y with hT
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := Real.sqrt_pos.mpr hY0
  have hTT : T * T = Y := Real.mul_self_sqrt hY0.le
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_sqrt.mpr hY
  set M := ⌊Y / b⌋₊ + 1 with hM
  set K := ⌊Y / a⌋₊ + 1 with hK
  set S := ((range M) ×ˢ (range K)).filter
    (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y) with hS
  set S1 := S.filter (fun p => (p.1 : ℝ) + a ≤ T) with hS1
  set S2 := S.filter (fun p => (p.2 : ℝ) + b ≤ T) with hS2
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [hS1, hS2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_contra hcon
      push Not at hcon
      have h1 := hcon.1 h
      have h2 := hcon.2 h
      have hP' : ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y := (mem_filter.mp h).2
      have : T * T < ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) := mul_lt_mul'' h1 h2 hT0.le hT0.le
      linarith
  -- the floors
  set na := ⌊T - a + 1⌋₊ with hna
  set nb := ⌊T - b + 1⌋₊ with hnb
  have hmem_a : ∀ m : ℕ, m < na ↔ (m : ℝ) + a ≤ T := by
    intro m; rw [hna, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by linarith)]; push_cast
    constructor <;> intro h <;> linarith
  have hmem_b : ∀ k : ℕ, k < nb ↔ (k : ℝ) + b ≤ T := by
    intro k; rw [hnb, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by linarith)]; push_cast
    constructor <;> intro h <;> linarith
  -- box membership facts
  have hboxm : ∀ m k : ℕ, ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y → m < M := by
    intro m k h
    rw [hM, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity), le_div_iff₀ hb]
    have : (m : ℝ) * b ≤ ((m : ℝ) + a) * ((k : ℝ) + b) := by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith
  have hboxk : ∀ m k : ℕ, ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y → k < K := by
    intro m k h
    rw [hK, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity), le_div_iff₀ ha]
    have : (k : ℝ) * a ≤ ((m : ℝ) + a) * ((k : ℝ) + b) := by
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    linarith
  have hinter : S1 ∩ S2 = range na ×ˢ range nb := by
    ext ⟨m, k⟩
    simp only [hS1, hS2, hS, mem_inter, mem_filter, mem_product, mem_range, hmem_a, hmem_b]
    constructor
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hprod : ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y := by
        rw [← hTT]; exact mul_le_mul h1 h2 (by positivity) hT0.le
      exact ⟨⟨⟨⟨hboxm m k hprod, hboxk m k hprod⟩, hprod⟩, h1⟩,
        ⟨⟨⟨hboxm m k hprod, hboxk m k hprod⟩, hprod⟩, h2⟩⟩
  -- the two halves
  have hS1card : (S1.card : ℝ) = ∑ m ∈ range na, (⌊Y / ((m : ℝ) + a) - b + 1⌋₊ : ℝ) := by
    have e : S1 = (((range M).filter (fun m : ℕ => (m : ℝ) + a ≤ T)) ×ˢ (range K)).filter
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y) := by
      ext ⟨m, k⟩; simp only [hS1, hS, mem_filter, mem_product]; tauto
    have e2 : (range M).filter (fun m : ℕ => (m : ℝ) + a ≤ T) = range na := by
      ext m; simp only [mem_filter, mem_range, hmem_a]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨?_, h⟩
        have : ((m : ℝ) + a) * (0 + b) ≤ Y := by
          have : ((m : ℝ) + a) * b ≤ T * T := by
            have hb' : b ≤ T := by linarith
            exact mul_le_mul h hb' hb.le hT0.le
          linarith
        exact hboxm m 0 (by simpa using this)
    rw [e, e2, card_filter_product (range na) (range K)
      (fun (m k : ℕ) => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y)]
    push_cast
    refine sum_congr rfl fun m hm => ?_
    have hma : 0 < (m : ℝ) + a := by positivity
    have hZ : 0 ≤ Y / ((m : ℝ) + a) := by positivity
    have hfl : ⌊Y / ((m : ℝ) + a) - b + 1⌋₊ ≤ K := by
      rw [hK]
      have : Y / ((m : ℝ) + a) - b + 1 ≤ Y / a + 1 := by
        have : Y / ((m : ℝ) + a) ≤ Y / a :=
          div_le_div_of_nonneg_left hY0.le ha (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
        linarith
      calc ⌊Y / ((m : ℝ) + a) - b + 1⌋₊ ≤ ⌊Y / a + 1⌋₊ := Nat.floor_mono this
        _ = ⌊Y / a⌋₊ + 1 := Nat.floor_add_one (by positivity)
    have := filter_range_add_le hb1 hZ hfl
    have e3 : (range K).filter (fun k : ℕ => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y) =
        (range K).filter (fun k : ℕ => (k : ℝ) + b ≤ Y / ((m : ℝ) + a)) := by
      ext k; simp only [mem_filter]
      rw [le_div_iff₀ hma, mul_comm]
    rw [e3, this, card_range]
  have hS2card : (S2.card : ℝ) = ∑ k ∈ range nb, (⌊Y / ((k : ℝ) + b) - a + 1⌋₊ : ℝ) := by
    have e : S2 = ((range M) ×ˢ ((range K).filter (fun k : ℕ => (k : ℝ) + b ≤ T))).filter
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y) := by
      ext ⟨m, k⟩; simp only [hS2, hS, mem_filter, mem_product]; tauto
    have e2 : (range K).filter (fun k : ℕ => (k : ℝ) + b ≤ T) = range nb := by
      ext k; simp only [mem_filter, mem_range, hmem_b]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        refine ⟨?_, h⟩
        have : (0 + a) * ((k : ℝ) + b) ≤ Y := by
          have : a * ((k : ℝ) + b) ≤ T * T := by
            have ha' : a ≤ T := by linarith
            exact mul_le_mul ha' h (by positivity) hT0.le
          linarith
        exact hboxk 0 k (by simpa using this)
    rw [e, e2, card_filter_product_right (range M) (range nb)
      (fun (m k : ℕ) => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y)]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    have hkb : 0 < (k : ℝ) + b := by positivity
    have hZ : 0 ≤ Y / ((k : ℝ) + b) := by positivity
    have hfl : ⌊Y / ((k : ℝ) + b) - a + 1⌋₊ ≤ M := by
      rw [hM]
      have : Y / ((k : ℝ) + b) - a + 1 ≤ Y / b + 1 := by
        have : Y / ((k : ℝ) + b) ≤ Y / b :=
          div_le_div_of_nonneg_left hY0.le hb (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
        linarith
      calc ⌊Y / ((k : ℝ) + b) - a + 1⌋₊ ≤ ⌊Y / b + 1⌋₊ := Nat.floor_mono this
        _ = ⌊Y / b⌋₊ + 1 := Nat.floor_add_one (by positivity)
    have := filter_range_add_le ha1 hZ hfl
    have e3 : (range M).filter (fun m : ℕ => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y) =
        (range M).filter (fun m : ℕ => (m : ℝ) + a ≤ Y / ((k : ℝ) + b)) := by
      ext m; simp only [mem_filter]
      rw [le_div_iff₀ hkb]
    rw [e3, this, card_range]
  have hcard := card_union_add_card_inter S1 S2
  rw [hunion, hinter, card_product, card_range, card_range] at hcard
  have hcardR : (S.card : ℝ) = S1.card + S2.card - (na : ℝ) * nb := by
    have : (S.card : ℝ) + (na * nb : ℕ) = S1.card + S2.card := by exact_mod_cast hcard
    push_cast at this; linarith
  rw [hcardR, hS1card, hS2card]

private lemma floor_add_one_eq {w : ℝ} (hw : 0 ≤ w + 1) :
    (⌊w + 1⌋₊ : ℝ) = w + 1 / 2 - (Int.fract w - 1 / 2) := by
  rw [natFloor_eq_sub_fract hw, Int.fract_add_one]; ring

private lemma abs_seven_le (x1 x2 x3 x4 x5 x6 x7 : ℝ) :
    |x1 + x2 + x3 + x4 - x5 - x6 - x7| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by
  have h1 := abs_add_le x1 x2
  have h2 := abs_add_le (x1 + x2) x3
  have h3 := abs_add_le (x1 + x2 + x3) x4
  have h4 := abs_sub (x1 + x2 + x3 + x4) x5
  have h5 := abs_sub (x1 + x2 + x3 + x4 - x5) x6
  have h6 := abs_sub (x1 + x2 + x3 + x4 - x5 - x6) x7
  linarith

private lemma lattice_count_scaled {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ c : ℝ, ∀ Y : ℝ, 1 ≤ Y →
      |((((range (⌊Y / b⌋₊ + 1)) ×ˢ (range (⌊Y / a⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y)).card : ℝ) -
          Y * Real.log Y - c * Y| ≤ 12 + 10000 * Y ^ ((1 : ℝ) / 3) * (1 + Real.log Y) := by
  obtain ⟨ca, hca⟩ := harmonic_shift_expansion ha ha1
  obtain ⟨cb, hcb⟩ := harmonic_shift_expansion hb hb1
  refine ⟨ca + cb - 1, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  rw [lattice_card_eq ha ha1 hb hb1 hY]
  set T := √Y with hT
  have hT0 : 0 < T := Real.sqrt_pos.mpr hY0
  have hTT : T * T = Y := Real.mul_self_sqrt hY0.le
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_sqrt.mpr hY
  set na := ⌊T - a + 1⌋₊ with hna
  set nb := ⌊T - b + 1⌋₊ with hnb
  set Ha := ∑ m ∈ range na, 1 / ((m : ℝ) + a) with hHa
  set Hb := ∑ k ∈ range nb, 1 / ((k : ℝ) + b) with hHb
  set Ψ1 := ∑ m ∈ range na, (Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2) with hΨ1
  set Ψ2 := ∑ k ∈ range nb, (Int.fract (Y / ((k : ℝ) + b) - a) - 1 / 2) with hΨ2
  set ψa := Int.fract (T - a) - 1 / 2 with hψa
  set ψb := Int.fract (T - b) - 1 / 2 with hψb
  have hsum1 : ∑ m ∈ range na, (⌊Y / ((m : ℝ) + a) - b + 1⌋₊ : ℝ) =
      Y * Ha + (1 / 2 - b) * na - Ψ1 := by
    have h : ∀ m ∈ range na, (⌊Y / ((m : ℝ) + a) - b + 1⌋₊ : ℝ) = Y * (1 / ((m : ℝ) + a)) +
        (1 / 2 - b) - (Int.fract (Y / ((m : ℝ) + a) - b) - 1 / 2) := by
      intro m _
      have hw : 0 ≤ Y / ((m : ℝ) + a) - b + 1 := by
        have : 0 ≤ Y / ((m : ℝ) + a) := by positivity
        linarith
      rw [floor_add_one_eq hw]; ring
    rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, hHa, hΨ1]
    ring
  have hsum2 : ∑ k ∈ range nb, (⌊Y / ((k : ℝ) + b) - a + 1⌋₊ : ℝ) =
      Y * Hb + (1 / 2 - a) * nb - Ψ2 := by
    have h : ∀ k ∈ range nb, (⌊Y / ((k : ℝ) + b) - a + 1⌋₊ : ℝ) = Y * (1 / ((k : ℝ) + b)) +
        (1 / 2 - a) - (Int.fract (Y / ((k : ℝ) + b) - a) - 1 / 2) := by
      intro k _
      have hw : 0 ≤ Y / ((k : ℝ) + b) - a + 1 := by
        have : 0 ≤ Y / ((k : ℝ) + b) := by positivity
        linarith
      rw [floor_add_one_eq hw]; ring
    rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, hHb, hΨ2]
    ring
  have hnaR : (na : ℝ) = T - a + 1 / 2 - ψa := by
    rw [hna, show T - a + 1 = (T - a) + 1 by ring, floor_add_one_eq (by linarith)]
  have hnbR : (nb : ℝ) = T - b + 1 / 2 - ψb := by
    rw [hnb, show T - b + 1 = (T - b) + 1 by ring, floor_add_one_eq (by linarith)]
  set Ra := Ha - Real.log T - ca + ψa / T with hRa
  set Rb := Hb - Real.log T - cb + ψb / T with hRb
  have hRa' : |Ra| ≤ 5 / T ^ 2 := hca T hT1
  have hRb' : |Rb| ≤ 5 / T ^ 2 := hcb T hT1
  have hlogY : Real.log Y = 2 * Real.log T := by
    rw [← hTT, Real.log_mul hT0.ne' hT0.ne']; ring
  have hYT : Y * (ψa / T) = T * ψa := by rw [← hTT]; field_simp
  have hYT' : Y * (ψb / T) = T * ψb := by rw [← hTT]; field_simp
  set A' := 1 / 2 - a - ψa with hA'
  set B' := 1 / 2 - b - ψb with hB'
  have hident : Y * Ha + (1 / 2 - b) * na - Ψ1 + (Y * Hb + (1 / 2 - a) * nb - Ψ2) -
      (na : ℝ) * nb - Y * Real.log Y - (ca + cb - 1) * Y =
      Y * Ra + Y * Rb + (1 / 2 - b) * A' + (1 / 2 - a) * B' - A' * B' - Ψ1 - Ψ2 := by
    rw [hnaR, hnbR, hlogY, hRa, hRb, hA', hB', mul_add, mul_add, mul_sub, mul_sub, hYT, hYT']
    rw [← hTT]
    ring
  rw [hsum1, hsum2, hident]
  -- bounds
  have hψa1 : |A'| ≤ 1 := by
    rw [hA', hψa, abs_le]
    constructor <;> linarith [Int.fract_nonneg (T - a), Int.fract_lt_one (T - a)]
  have hψb1 : |B'| ≤ 1 := by
    rw [hB', hψb, abs_le]
    constructor <;> linarith [Int.fract_nonneg (T - b), Int.fract_lt_one (T - b)]
  have hYR : |Y * Ra| ≤ 5 := by
    rw [abs_mul, abs_of_pos hY0]
    calc Y * |Ra| ≤ Y * (5 / T ^ 2) := mul_le_mul_of_nonneg_left hRa' hY0.le
      _ = 5 := by rw [← hTT]; field_simp
  have hYR' : |Y * Rb| ≤ 5 := by
    rw [abs_mul, abs_of_pos hY0]
    calc Y * |Rb| ≤ Y * (5 / T ^ 2) := mul_le_mul_of_nonneg_left hRb' hY0.le
      _ = 5 := by rw [← hTT]; field_simp
  have hnaT : (na : ℝ) ≤ 2 * √Y := by
    rw [hna, ← hT]
    have := Nat.floor_le (by linarith : (0:ℝ) ≤ T - a + 1)
    linarith
  have hnbT : (nb : ℝ) ≤ 2 * √Y := by
    rw [hnb, ← hT]
    have := Nat.floor_le (by linarith : (0:ℝ) ≤ T - b + 1)
    linarith
  have hΨ1b := abs_sum_hyperbola_sawtooth_le (b := b) ha ha1 hY hnaT
  have hΨ2b := abs_sum_hyperbola_sawtooth_le (b := a) hb hb1 hY hnbT
  rw [← hΨ1] at hΨ1b
  rw [← hΨ2] at hΨ2b
  have h1 : |(1 / 2 - b) * A'| ≤ 1 / 2 := by
    rw [abs_mul]
    have : |1 / 2 - b| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith only [hb, hb1]
    calc |1 / 2 - b| * |A'| ≤ 1 / 2 * 1 := mul_le_mul this hψa1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have h2 : |(1 / 2 - a) * B'| ≤ 1 / 2 := by
    rw [abs_mul]
    have : |1 / 2 - a| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith only [ha, ha1]
    calc |1 / 2 - a| * |B'| ≤ 1 / 2 * 1 := mul_le_mul this hψb1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have h3 : |A' * B'| ≤ 1 := by
    rw [abs_mul]
    calc |A'| * |B'| ≤ 1 * 1 := mul_le_mul hψa1 hψb1 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine (abs_seven_le _ _ _ _ _ _ _).trans ?_
  linarith only [hYR, hYR', h1, h2, h3, hΨ1b, hΨ2b]

end Hyperbola


/-! ### The divisor function in a reduced residue class -/

section Progression

-- Swapping the divisor sum.
private lemma sum_filter_card_divisors (q r N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => n % q = r), (n.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 N, (((Icc 1 (N / d)).filter (fun e => (d * e) % q = r)).card : ℝ) := by
  have h1 : ∀ n ∈ (Icc 1 N).filter (fun n => n % q = r), (n.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, -⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Icc.mp hn1
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, (Nat.le_of_dvd hn0 hd).trans hnN⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  apply card_bij (fun e _ => d * e)
  · intro e he
    simp only [mem_filter, mem_Icc] at he ⊢
    obtain ⟨⟨he1, heN⟩, hr⟩ := he
    refine ⟨⟨⟨Nat.mul_pos hd0 he1, ?_⟩, hr⟩, dvd_mul_right d e⟩
    calc d * e ≤ d * (N / d) := Nat.mul_le_mul_left d heN
      _ ≤ N := Nat.mul_div_le N d
  · intro e1 _ e2 _ h; exact Nat.eq_of_mul_eq_mul_left hd0 h
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hr⟩, e, rfl⟩ := hn
    refine ⟨e, ?_, rfl⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.pos_of_mul_pos_left hn1, ?_⟩, hr⟩
    rw [Nat.le_div_iff_mul_le hd0, mul_comm]; exact hnN

-- Solving `d * e ≡ b` for `e`.
private lemma exists_residue {q : ℕ} [NeZero q] {b α : ℕ} (hα : α.Coprime q) :
    ∃ β < q, ∀ d e : ℕ, d % q = α % q → ((d * e) % q = b % q ↔ e % q = β) := by
  have hu : IsUnit ((α : ZMod q)) := (ZMod.isUnit_iff_coprime α q).mpr hα
  refine ⟨((α : ZMod q)⁻¹ * (b : ZMod q)).val, ZMod.val_lt _, fun d e hd => ?_⟩
  have hdα : ((d : ℕ) : ZMod q) = (α : ZMod q) := (ZMod.natCast_eq_natCast_iff' d α q).mpr hd
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hdα]
  have hval : ∀ x : ZMod q, (e % q = x.val ↔ (e : ZMod q) = x) := by
    intro x
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt x)]
  rw [hval]
  constructor
  · intro h; rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro h; rw [h, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

-- Non-coprime `d` never solves `d * e ≡ b` when `b` is coprime to `q`.
private lemma not_mod_eq_of_not_coprime {q b d : ℕ} (hb : b.Coprime q) (hd : ¬ d.Coprime q)
    (e : ℕ) :
    (d * e) % q ≠ b % q := by
  intro h
  apply hd
  have h1 : Nat.gcd d q ∣ b := by
    have : Nat.gcd d q ∣ (d * e) % q := by
      rw [Nat.dvd_mod_iff (Nat.gcd_dvd_right d q)]
      exact (Nat.gcd_dvd_left d q).trans (dvd_mul_right d e)
    rw [h] at this
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right d q)).mp this
  have h2 : Nat.gcd d q ∣ Nat.gcd b q := Nat.dvd_gcd h1 (Nat.gcd_dvd_right d q)
  rw [hb] at h2
  exact Nat.dvd_one.mp h2

-- The positive representative of a residue.
private def posRep (q β : ℕ) : ℕ := if β = 0 then q else β

private lemma posRep_pos {q β : ℕ} (hq : 1 ≤ q) : 1 ≤ posRep q β := by
  unfold posRep; split_ifs with h <;> omega

private lemma posRep_le {q β : ℕ} (hβ : β < q) : posRep q β ≤ q := by
  unfold posRep; split_ifs <;> omega

private lemma posRep_mod {q β : ℕ} (hβ : β < q) : posRep q β % q = β := by
  unfold posRep; split_ifs with h
  · rw [Nat.mod_self, h]
  · exact Nat.mod_eq_of_lt hβ

-- Reindexing a sum over a residue class.
private lemma sum_progression_eq {q β : ℕ} (hq : 1 ≤ q) (hβ : β < q) {Z : ℝ} (hZ : 0 ≤ Z)
    (G : ℕ → ℝ) :
    ∑ e ∈ (Icc 1 ⌊Z⌋₊).filter (fun e => e % q = β), G e =
      ∑ j ∈ range ⌊(Z - posRep q β) / q + 1⌋₊, G (posRep q β + q * j) := by
  set p := posRep q β with hp
  have hp1 : 1 ≤ p := posRep_pos hq
  have hpq : p ≤ q := posRep_le hβ
  have hpm : p % q = β := posRep_mod hβ
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hw : 0 ≤ (Z - p) / q + 1 := by
    have : (p : ℝ) ≤ q := by exact_mod_cast hpq
    rw [div_add_one hqR.ne']; apply div_nonneg _ hqR.le; linarith
  have hkey : ∀ j : ℕ, j < ⌊(Z - p) / q + 1⌋₊ ↔ ((p + q * j : ℕ) : ℝ) ≤ Z := by
    intro j
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hw]
    push_cast
    rw [← sub_nonneg, show (Z - p) / q + 1 - (j + 1) = (Z - (p + q * j)) / q by field_simp; ring,
      div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩) <;> [linarith; linarith]
    · intro h; left; exact ⟨by linarith, hqR.le⟩
  symm
  apply sum_nbij' (fun j => p + q * j) (fun e => (e - p) / q)
  · intro j hj
    simp only [mem_range, mem_filter, mem_Icc] at hj ⊢
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · exact Nat.le_floor ((hkey j).mp hj)
    · rw [Nat.add_mul_mod_self_left, hpm]
  · intro e he
    simp only [mem_range, mem_filter, mem_Icc] at he ⊢
    obtain ⟨⟨he1, heZ⟩, hem⟩ := he
    have hpe : p ≤ e := by
      rw [hp]; unfold posRep; split_ifs with h0
      · have : q ∣ e := Nat.dvd_of_mod_eq_zero (h0 ▸ hem)
        exact Nat.le_of_dvd (by omega) this
      · rw [← hem]; exact Nat.mod_le e q
    have hdvd : q ∣ e - p := by
      have : e % q = p % q := by rw [hem, hpm]
      exact (Nat.modEq_iff_dvd' hpe).mp this.symm
    rw [hkey]
    have : p + q * ((e - p) / q) = e := by rw [Nat.mul_div_cancel' hdvd]; omega
    rw [this]
    exact (Nat.le_floor_iff hZ).mp heZ
  · intro j _
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left j (by omega)]
  · intro e he
    simp only [mem_filter, mem_Icc] at he
    obtain ⟨⟨he1, heZ⟩, hem⟩ := he
    have hpe : p ≤ e := by
      rw [hp]; unfold posRep; split_ifs with h0
      · have : q ∣ e := Nat.dvd_of_mod_eq_zero (h0 ▸ hem)
        exact Nat.le_of_dvd (by omega) this
      · rw [← hem]; exact Nat.mod_le e q
    have hdvd : q ∣ e - p := by
      have : e % q = p % q := by rw [hem, hpm]
      exact (Nat.modEq_iff_dvd' hpe).mp this.symm
    rw [Nat.mul_div_cancel' hdvd]; omega
  · intro j _; rfl

-- Column form of the lattice count.
private lemma lattice_card_eq_sum {a b Y : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) (hY : 0 ≤ Y) :
    ((((range (⌊Y / b⌋₊ + 1)) ×ˢ (range (⌊Y / a⌋₊ + 1))).filter
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + a) * ((p.2 : ℝ) + b) ≤ Y)).card : ℝ) =
      ∑ m ∈ range (⌊Y / b⌋₊ + 1), (⌊Y / ((m : ℝ) + a) - b + 1⌋₊ : ℝ) := by
  rw [card_filter_product (range (⌊Y / b⌋₊ + 1)) (range (⌊Y / a⌋₊ + 1))
    (fun (m k : ℕ) => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y)]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  have hma : 0 < (m : ℝ) + a := by positivity
  have hZ : 0 ≤ Y / ((m : ℝ) + a) := by positivity
  have hfl : ⌊Y / ((m : ℝ) + a) - b + 1⌋₊ ≤ ⌊Y / a⌋₊ + 1 := by
    have : Y / ((m : ℝ) + a) - b + 1 ≤ Y / a + 1 := by
      have : Y / ((m : ℝ) + a) ≤ Y / a :=
        div_le_div_of_nonneg_left hY ha (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      linarith
    calc ⌊Y / ((m : ℝ) + a) - b + 1⌋₊ ≤ ⌊Y / a + 1⌋₊ := Nat.floor_mono this
      _ = ⌊Y / a⌋₊ + 1 := Nat.floor_add_one (by positivity)
  have e3 : (range (⌊Y / a⌋₊ + 1)).filter (fun k : ℕ => ((m : ℝ) + a) * ((k : ℝ) + b) ≤ Y) =
      (range (⌊Y / a⌋₊ + 1)).filter (fun k : ℕ => (k : ℝ) + b ≤ Y / ((m : ℝ) + a)) := by
    ext k; simp only [mem_filter]
    rw [le_div_iff₀ hma, mul_comm]
  rw [e3, filter_range_add_le hb1 hZ hfl, card_range]

-- A floor that vanishes.
private lemma natFloor_sub_add_one_eq_zero {Z b : ℝ} (h : Z < b) : ⌊Z - b + 1⌋₊ = 0 := by
  rw [Nat.floor_eq_zero]; linarith

-- The sum over one residue class of `d`, in the scaled lattice form.
private lemma residue_sum_eq {q : ℕ} (hq : 1 ≤ q) {pa pb : ℕ} (hpa : 1 ≤ pa) (hpaq : pa ≤ q)
    (hpb : 1 ≤ pb) (hpbq : pb ≤ q) {y : ℝ} (hy : 0 ≤ y) :
    ∑ m ∈ range ⌊(y - pa) / q + 1⌋₊, (⌊(y / ((pa + q * m : ℕ) : ℝ) - pb) / q + 1⌋₊ : ℝ) =
      ((((range (⌊(y / q ^ 2) / ((pb : ℝ) / q)⌋₊ + 1)) ×ˢ
        (range (⌊(y / q ^ 2) / ((pa : ℝ) / q)⌋₊ + 1))).filter
        (fun p : ℕ × ℕ => ((p.1 : ℝ) + pa / q) * ((p.2 : ℝ) + pb / q) ≤ y / q ^ 2)).card : ℝ) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hpaR : (1:ℝ) ≤ pa := by exact_mod_cast hpa
  have hpbR : (1:ℝ) ≤ pb := by exact_mod_cast hpb
  have hpaqR : (pa:ℝ) ≤ q := by exact_mod_cast hpaq
  have hpbqR : (pb:ℝ) ≤ q := by exact_mod_cast hpbq
  have ha : 0 < (pa : ℝ) / q := by positivity
  have hb : 0 < (pb : ℝ) / q := by positivity
  have hb1 : (pb : ℝ) / q ≤ 1 := by rw [div_le_one hqR]; exact hpbqR
  rw [lattice_card_eq_sum ha hb hb1 (by positivity)]
  -- termwise identification
  have hterm : ∀ m : ℕ, (⌊(y / ((pa + q * m : ℕ) : ℝ) - pb) / q + 1⌋₊ : ℝ) =
      (⌊(y / q ^ 2) / ((m : ℝ) + pa / q) - pb / q + 1⌋₊ : ℝ) := by
    intro m
    congr 2
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (0:ℝ) < (pa : ℝ) + q * m := by positivity
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  -- both ranges cover all nonzero terms
  set F : ℕ → ℝ := fun m => (⌊(y / q ^ 2) / ((m : ℝ) + pa / q) - pb / q + 1⌋₊ : ℝ) with hF
  set R := ⌊(y - pa) / q + 1⌋₊ + (⌊(y / q ^ 2) / ((pb : ℝ) / q)⌋₊ + 1) with hR
  have hzero1 : ∀ m, ⌊(y - pa) / q + 1⌋₊ ≤ m → F m = 0 := by
    intro m hm
    have hw : 0 ≤ (y - pa) / q + 1 := by
      rw [div_add_one hqR.ne']; apply div_nonneg _ hqR.le; linarith
    have hlt : (y - pa) / q + 1 < (m : ℝ) + 1 := by
      have h2 : ⌊(y - pa) / q + 1⌋₊ < m + 1 := Nat.lt_succ_of_le hm
      have := (Nat.floor_lt hw).mp h2
      push_cast at this; exact this
    have hm' : y < pa + q * m := by
      have : (y - pa) / q < m := by linarith
      rw [div_lt_iff₀ hqR] at this; linarith
    change (⌊(y / q ^ 2) / ((m : ℝ) + pa / q) - pb / q + 1⌋₊ : ℝ) = 0
    rw [natFloor_sub_add_one_eq_zero, Nat.cast_zero]
    have hpos : 0 < (m : ℝ) + pa / q := by positivity
    rw [div_lt_iff₀ hpos]
    have e : pb / q * ((m : ℝ) + pa / q) = pb * (pa + q * m) / q ^ 2 := by field_simp; ring
    rw [e, div_lt_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hzero2 : ∀ m, ⌊(y / q ^ 2) / ((pb : ℝ) / q)⌋₊ + 1 ≤ m → F m = 0 := by
    intro m hm
    have hlt : (y / q ^ 2) / ((pb : ℝ) / q) < m := by
      have := Nat.lt_floor_add_one ((y / q ^ 2) / ((pb : ℝ) / q))
      have : ((⌊(y / q ^ 2) / ((pb : ℝ) / q)⌋₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this; linarith
    change (⌊(y / q ^ 2) / ((m : ℝ) + pa / q) - pb / q + 1⌋₊ : ℝ) = 0
    rw [natFloor_sub_add_one_eq_zero, Nat.cast_zero]
    have hpos : 0 < (m : ℝ) + pa / q := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hb] at hlt
    nlinarith
  have hs1 : ∑ m ∈ range ⌊(y - pa) / q + 1⌋₊, F m = ∑ m ∈ range R, F m := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro m hm hm'
    simp only [mem_range, not_lt] at hm hm'
    exact hzero1 m hm'
  have hs2 : ∑ m ∈ range (⌊(y / q ^ 2) / ((pb : ℝ) / q)⌋₊ + 1), F m = ∑ m ∈ range R, F m := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro m hm hm'
    simp only [mem_range, not_lt] at hm hm'
    exact hzero2 m hm'
  rw [hs1, hs2]

private lemma coprime_mod_iff {q d : ℕ} : q.Coprime (d % q) ↔ q.Coprime d := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm q (d % q), ← Nat.gcd_rec q d]

-- The divisor sum in a reduced class as a sum of lattice counts.
private lemma divisor_sum_eq_lattice {q b : ℕ} (hq : 1 ≤ q) (hb : b.Coprime q) (β : ℕ → ℕ)
    (hβ : ∀ α, α.Coprime q → β α < q ∧
      ∀ d e : ℕ, d % q = α % q → ((d * e) % q = b % q ↔ e % q = β α)) {y : ℝ} (hy : 0 ≤ y) :
    ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), (n.divisors.card : ℝ) =
      ∑ α ∈ (range q).filter (fun α => q.Coprime α),
        ((((range (⌊(y / q ^ 2) / ((posRep q (β α) : ℝ) / q)⌋₊ + 1)) ×ˢ
          (range (⌊(y / q ^ 2) / ((posRep q α : ℝ) / q)⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + posRep q α / q) * ((p.2 : ℝ) + posRep q (β α) / q) ≤
            y / q ^ 2)).card : ℝ) := by
  rw [sum_filter_card_divisors]
  have hmaps : ∀ d ∈ Icc 1 ⌊y⌋₊, d % q ∈ range q := fun d _ => mem_range.mpr (Nat.mod_lt d hq)
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_filter_add_sum_filter_not (range q)
    (fun α => q.Coprime α)]
  have hzero : ∑ α ∈ (range q).filter (fun α => ¬ q.Coprime α),
      ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d % q = α),
        (((Icc 1 (⌊y⌋₊ / d)).filter (fun e => (d * e) % q = b % q)).card : ℝ) = 0 := by
    apply sum_eq_zero
    intro α hα
    apply sum_eq_zero
    intro d hd
    have hα' := (mem_filter.mp hα).2
    have hdα := (mem_filter.mp hd).2
    have hnc : ¬ d.Coprime q := by
      intro h; apply hα'; rw [← hdα]; exact coprime_mod_iff.mpr h.symm
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro e _; exact not_mod_eq_of_not_coprime hb hnc e
  rw [hzero, add_zero]
  refine sum_congr rfl fun α hα => ?_
  have hαq : α < q := mem_range.mp (mem_filter.mp hα).1
  have hcop : α.Coprime q := (mem_filter.mp hα).2.symm
  obtain ⟨hβq, hβe⟩ := hβ α hcop
  have hpa1 := posRep_pos (β := α) hq
  have hpaq := posRep_le hαq
  have hpb1 := posRep_pos (β := β α) hq
  have hpbq := posRep_le hβq
  rw [← residue_sum_eq hq hpa1 hpaq hpb1 hpbq hy]
  -- first rewrite each count
  have hcount : ∀ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d % q = α),
      (((Icc 1 (⌊y⌋₊ / d)).filter (fun e => (d * e) % q = b % q)).card : ℝ) =
        (⌊(y / d - posRep q (β α)) / q + 1⌋₊ : ℝ) := by
    intro d hd
    have hdα := (mem_filter.mp hd).2
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdR : (0:ℝ) < d := by exact_mod_cast hd1
    have e1 : (Icc 1 (⌊y⌋₊ / d)).filter (fun e => (d * e) % q = b % q) =
        (Icc 1 ⌊y / d⌋₊).filter (fun e => e % q = β α) := by
      rw [← Nat.floor_div_natCast]
      ext e
      simp only [mem_filter]
      rw [hβe d e (by rw [hdα, Nat.mod_eq_of_lt hαq])]
    rw [e1]
    have := sum_progression_eq hq hβq (by positivity : (0:ℝ) ≤ y / d) (fun _ => (1:ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one, card_range] at this
    exact this
  rw [sum_congr rfl hcount]
  have := sum_progression_eq hq hαq hy (fun d => (⌊(y / d - posRep q (β α)) / q + 1⌋₊ : ℝ))
  rw [this]

private lemma sum_card_divisors_filter_le {q r N : ℕ} :
    ∑ n ∈ (Icc 1 N).filter (fun n => n % q = r), (n.divisors.card : ℝ) ≤ (N : ℝ) ^ 2 := by
  calc ∑ n ∈ (Icc 1 N).filter (fun n => n % q = r), (n.divisors.card : ℝ)
      ≤ ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) := by
        apply sum_le_sum; intro n hn
        have : n.divisors.card ≤ N := (Nat.card_divisors_le_self n).trans (mem_Icc.mp hn).2
        exact_mod_cast this
    _ = (N : ℝ) ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

private lemma rpow_third_mul_log_le {y ε : ℝ} (hy : 1 ≤ y) (hε : 0 < ε) :
    y ^ ((1 : ℝ) / 3) * (1 + Real.log y) ≤ (1 + 1 / ε) * y ^ ((1 : ℝ) / 3 + ε) := by
  have hy0 : 0 < y := by linarith
  have hlog : Real.log y ≤ y ^ ε / ε := Real.log_le_rpow_div hy0.le hε
  have h1 : 1 ≤ y ^ ε := Real.one_le_rpow hy hε.le
  have hsplit : y ^ ((1 : ℝ) / 3 + ε) = y ^ ((1 : ℝ) / 3) * y ^ ε := Real.rpow_add hy0 _ _
  rw [hsplit]
  have hp : 0 < y ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hy0 _
  have : 1 + Real.log y ≤ (1 + 1 / ε) * y ^ ε := by
    have : y ^ ε / ε = (1 / ε) * y ^ ε := by ring
    nlinarith
  nlinarith

private lemma divisor_sum_progression {q b : ℕ} (hq : 1 ≤ q) (hb : b.Coprime q) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), (n.divisors.card : ℝ) -
          (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y - c * y| ≤
        B * y ^ ((1 : ℝ) / 3 + ε) := by
  have : NeZero q := ⟨by omega⟩
  have hres : ∀ α : ℕ, ∃ β : ℕ, α.Coprime q → β < q ∧
      ∀ d e : ℕ, d % q = α % q → ((d * e) % q = b % q ↔ e % q = β) := by
    intro α
    by_cases h : α.Coprime q
    · obtain ⟨β, hβ, hβ'⟩ := exists_residue (b := b) h
      exact ⟨β, fun _ => ⟨hβ, hβ'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose β hβ using hres
  set A := (range q).filter (fun α => q.Coprime α) with hA
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hq1R : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlat : ∀ α : ℕ, ∃ c : ℝ, α ∈ A → ∀ Y : ℝ, 1 ≤ Y →
      |((((range (⌊Y / ((posRep q (β α) : ℝ) / q)⌋₊ + 1)) ×ˢ
          (range (⌊Y / ((posRep q α : ℝ) / q)⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + posRep q α / q) * ((p.2 : ℝ) + posRep q (β α) / q) ≤
            Y)).card : ℝ) - Y * Real.log Y - c * Y| ≤
        12 + 10000 * Y ^ ((1 : ℝ) / 3) * (1 + Real.log Y) := by
    intro α
    by_cases hα : α ∈ A
    · have hαq : α < q := mem_range.mp (mem_filter.mp hα).1
      have hcop : α.Coprime q := (mem_filter.mp hα).2.symm
      have hβq := (hβ α hcop).1
      have hpa1 : (1:ℝ) ≤ posRep q α := by exact_mod_cast posRep_pos (β := α) hq
      have hpaq : (posRep q α : ℝ) ≤ q := by exact_mod_cast posRep_le hαq
      have hpb1 : (1:ℝ) ≤ posRep q (β α) := by exact_mod_cast posRep_pos (β := β α) hq
      have hpbq : (posRep q (β α) : ℝ) ≤ q := by exact_mod_cast posRep_le hβq
      obtain ⟨c, hc⟩ := lattice_count_scaled (a := (posRep q α : ℝ) / q)
        (b := (posRep q (β α) : ℝ) / q) (by positivity) (by rw [div_le_one hqR]; exact hpaq)
        (by positivity) (by rw [div_le_one hqR]; exact hpbq)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose cl hcl using hlat
  set c := ∑ α ∈ A, (cl α - 2 * Real.log q) / (q : ℝ) ^ 2 with hc
  refine ⟨c, fun ε hε => ⟨q * 12 + q * 10000 * (1 + 1 / ε) + 2 * (q : ℝ) ^ 4 + |c| * q ^ 2,
    fun y hy => ?_⟩⟩
  have hy0 : 0 < y := by linarith
  have hp1 : 1 ≤ y ^ ((1 : ℝ) / 3 + ε) := Real.one_le_rpow hy (by positivity)
  have hrl := rpow_third_mul_log_le hy hε
  have hφ : (Nat.totient q : ℝ) = A.card := by rw [hA, Nat.totient_eq_card_coprime]
  have hAq : (A.card : ℝ) ≤ q := by
    have : A.card ≤ q := (card_filter_le _ _).trans (card_range q).le
    exact_mod_cast this
  rcases le_or_gt ((q : ℝ) ^ 2) y with hbig | hsmall
  · -- large y: Y = y / q^2 ≥ 1
    rw [divisor_sum_eq_lattice hq hb β hβ hy0.le]
    set Y := y / (q : ℝ) ^ 2 with hYdef
    have hY1 : 1 ≤ Y := by rw [hYdef, le_div_iff₀ (by positivity)]; linarith
    have hYy : Y ≤ y := by
      rw [hYdef, div_le_iff₀ (by positivity)]
      have : (1:ℝ) ≤ (q:ℝ) ^ 2 := one_le_pow₀ hq1R
      nlinarith
    have hlogY : Real.log Y = Real.log y - 2 * Real.log q := by
      rw [hYdef, Real.log_div hy0.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hident : ∑ α ∈ A, ((((range (⌊Y / ((posRep q (β α) : ℝ) / q)⌋₊ + 1)) ×ˢ
          (range (⌊Y / ((posRep q α : ℝ) / q)⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + posRep q α / q) * ((p.2 : ℝ) + posRep q (β α) / q) ≤
            Y)).card : ℝ) - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y - c * y =
        ∑ α ∈ A, (((((range (⌊Y / ((posRep q (β α) : ℝ) / q)⌋₊ + 1)) ×ˢ
          (range (⌊Y / ((posRep q α : ℝ) / q)⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + posRep q α / q) * ((p.2 : ℝ) + posRep q (β α) / q) ≤
            Y)).card : ℝ) - Y * Real.log Y - cl α * Y) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hφ, hc, sum_mul,
        hlogY]
      have e : ∀ α ∈ A, (cl α - 2 * Real.log q) / (q : ℝ) ^ 2 * y =
          cl α * Y - 2 * Real.log q * Y := by
        intro α _; rw [hYdef]; ring
      rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, hYdef]
      ring
    rw [hident]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ α ∈ A, |((((range (⌊Y / ((posRep q (β α) : ℝ) / q)⌋₊ + 1)) ×ˢ
          (range (⌊Y / ((posRep q α : ℝ) / q)⌋₊ + 1))).filter
          (fun p : ℕ × ℕ => ((p.1 : ℝ) + posRep q α / q) * ((p.2 : ℝ) + posRep q (β α) / q) ≤
            Y)).card : ℝ) - Y * Real.log Y - cl α * Y| ≤
        12 + 10000 * y ^ ((1 : ℝ) / 3) * (1 + Real.log y) := by
      intro α hα
      refine (hcl α hα Y hY1).trans ?_
      have h1 : Y ^ ((1 : ℝ) / 3) ≤ y ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by linarith) hYy (by norm_num)
      have h2 : Real.log Y ≤ Real.log y := Real.log_le_log (by linarith) hYy
      have h3 : 0 ≤ Real.log Y := Real.log_nonneg hY1
      have h4 : 0 ≤ Y ^ ((1 : ℝ) / 3) := by positivity
      nlinarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hpos : 0 ≤ 12 + 10000 * y ^ ((1 : ℝ) / 3) * (1 + Real.log y) := by
      have := Real.log_nonneg hy; positivity
    have : (A.card : ℝ) * (12 + 10000 * y ^ ((1 : ℝ) / 3) * (1 + Real.log y)) ≤
        q * (12 + 10000 * y ^ ((1 : ℝ) / 3) * (1 + Real.log y)) :=
      mul_le_mul_of_nonneg_right hAq hpos
    refine this.trans ?_
    have hq0 : (0:ℝ) ≤ q := hqR.le
    have hc0 : 0 ≤ |c| * (q : ℝ) ^ 2 := by positivity
    have hq4 : 0 ≤ 2 * (q : ℝ) ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrl (by positivity : (0:ℝ) ≤ q * 10000)]
  · -- small y: crude bound
    have hD := sum_card_divisors_filter_le (q := q) (r := b % q) (N := ⌊y⌋₊)
    have hD0 : 0 ≤ ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q),
        (n.divisors.card : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hN : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    have hN0 : (0:ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
    have hy2 : y ^ 2 ≤ (q : ℝ) ^ 4 := by
      have : y ^ 2 ≤ ((q : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hy0.le hsmall.le 2
      calc y ^ 2 ≤ ((q : ℝ) ^ 2) ^ 2 := this
        _ = (q : ℝ) ^ 4 := by ring
    have hDq : ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q),
        (n.divisors.card : ℝ) ≤ (q : ℝ) ^ 4 := by
      have : (⌊y⌋₊ : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hN0 hN 2
      linarith
    have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
    have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
    have hφq : (Nat.totient q : ℝ) / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hφ]
      have : (1:ℝ) ≤ q := hq1R
      nlinarith
    have hφ0 : 0 ≤ (Nat.totient q : ℝ) / (q : ℝ) ^ 2 := by positivity
    have hmain : 0 ≤ (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y := by positivity
    have hmain' : (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y ≤ (q : ℝ) ^ 4 := by
      have h1 : (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y ≤ 1 * y * y := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hφq hy0.le) hlogy hlog0 (by positivity)
      nlinarith
    have hcy : |c * y| ≤ |c| * (q : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos hy0]
      exact mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg c)
    have hB0 : 0 ≤ (q : ℝ) * 12 + q * 10000 * (1 + 1 / ε) := by positivity
    calc |∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), (n.divisors.card : ℝ) -
          (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y - c * y|
        ≤ |∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), (n.divisors.card : ℝ) -
          (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y| + |c * y| := abs_sub _ _
      _ ≤ (q : ℝ) ^ 4 + (q : ℝ) ^ 4 + |c| * (q : ℝ) ^ 2 := by
          have : |∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), (n.divisors.card : ℝ) -
              (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * y * Real.log y| ≤ (q : ℝ) ^ 4 := by
            rw [abs_le]; constructor <;> linarith
          linarith
      _ ≤ ((q : ℝ) * 12 + q * 10000 * (1 + 1 / ε) + 2 * (q : ℝ) ^ 4 + |c| * q ^ 2) * 1 := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)

end Progression

/-! ### The kernel of $q_{B_\kappa}\tau$ against $\tau$ -/

section Kernel

-- Local factor of the kernel.
private noncomputable def kfac (κ : ℕ → ℕ) (p e : ℕ) : ℝ :=
  if e = 0 then 1 else if e = κ p then -((κ p : ℝ) + 1) else if e = κ p + 1 then (κ p : ℝ) else 0

private noncomputable def bFreeKernel (κ : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else n.factorization.prod fun p e => kfac κ p e

private noncomputable def kernelAF (κ : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ⟨bFreeKernel κ, by simp [bFreeKernel]⟩

private lemma kernelAF_apply (κ : ℕ → ℕ) (n : ℕ) : kernelAF κ n = bFreeKernel κ n := rfl

private lemma kernelAF_isMultiplicative (κ : ℕ → ℕ) : (kernelAF κ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [kernelAF_apply, bFreeKernel], fun {m n} hm hn hmn => ?_⟩
  simp only [kernelAF_apply, bFreeKernel, mul_ne_zero hm hn, hm, hn, ite_false]
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors _

private lemma bFreeKernel_prime_pow (κ : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    bFreeKernel κ (p ^ i) = kfac κ p i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [bFreeKernel, kfac]
  · rw [bFreeKernel, ite_eq_right (pow_ne_zero i hp.ne_zero), hp.factorization_pow,
      Finsupp.prod_single_index]
    simp [kfac]

-- The `B`-free indicator as a product over the factorization.
private lemma bFreeIndicator_eq_prod {κ : ℕ → ℕ} (hκ : ∀ p : ℕ, p.Prime → 1 ≤ κ p) {n : ℕ}
    (hn : n ≠ 0) :
    bFreeIndicator κ n = n.factorization.prod fun p e => if e < κ p then 1 else 0 := by
  classical
  have hiff : (∀ p : ℕ, p.Prime → ¬ p ^ κ p ∣ n) ↔
      ∀ p ∈ n.factorization.support, n.factorization p < κ p := by
    constructor
    · intro h p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
      by_contra hc
      exact h p hpp ((hpp.pow_dvd_iff_le_factorization hn).mpr (not_lt.mp hc))
    · intro h p hpp hd
      have hle := (hpp.pow_dvd_iff_le_factorization hn).mp hd
      by_cases hs : p ∈ n.factorization.support
      · exact absurd (h p hs) (not_lt.mpr hle)
      · rw [Finsupp.notMem_support_iff.mp hs] at hle
        have := hκ p hpp
        omega
  rw [Finsupp.prod]
  change (if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ κ p ∣ n then (1 : ℤ) else 0) = _
  by_cases h : ∀ p ∈ n.factorization.support, n.factorization p < κ p
  · rw [ite_eq_left ⟨hn, hiff.mpr h⟩]
    exact (prod_eq_one fun p hp => by rw [ite_eq_left (h p hp)]).symm
  · rw [ite_eq_right (fun h' => h (hiff.mp h'.2))]
    push Not at h
    obtain ⟨p, hp, hpk⟩ := h
    exact (prod_eq_zero hp (by rw [ite_eq_right (not_lt.mpr hpk)])).symm

private lemma bFreeIndicator_isMultiplicative {κ : ℕ → ℕ} (hκ : ∀ p : ℕ, p.Prime → 1 ≤ κ p) :
    (bFreeIndicator κ).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨bFreeIndicator_one hκ, fun {m n} hm hn hmn => ?_⟩
  rw [bFreeIndicator_eq_prod hκ (mul_ne_zero hm hn), bFreeIndicator_eq_prod hκ hm,
    bFreeIndicator_eq_prod hκ hn, Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors _

private lemma bFreeIndicator_prime_pow' {κ : ℕ → ℕ} (hκ : ∀ p : ℕ, p.Prime → 1 ≤ κ p) {p : ℕ}
    (hp : p.Prime) (i : ℕ) : bFreeIndicator κ (p ^ i) = if i < κ p then 1 else 0 := by
  rw [bFreeIndicator_eq_prod hκ (pow_ne_zero i hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (by rw [ite_eq_left (by have := hκ p hp; omega : 0 < κ p)])]

private lemma kfac_eq (κ : ℕ → ℕ) {p : ℕ} (hκ : 1 ≤ κ p) (j : ℕ) :
    kfac κ p j = (if j = 0 then 1 else 0) + (if j = κ p then -((κ p : ℝ) + 1) else 0) +
      (if j = κ p + 1 then (κ p : ℝ) else 0) := by
  unfold kfac
  by_cases h0 : j = 0
  · subst h0; simp [show (0:ℕ) ≠ κ p by omega]
  · by_cases h1 : j = κ p
    · subst h1; simp [h0]
    · by_cases h2 : j = κ p + 1
      · subst h2; simp
      · simp [h0, h1, h2]

private lemma sum_kfac (κ : ℕ → ℕ) {p : ℕ} (hκ : 1 ≤ κ p) (i : ℕ) :
    ∑ j ∈ range (i + 1), kfac κ p j * (((i - j : ℕ) : ℝ) + 1) =
      (if i < κ p then (1 : ℝ) else 0) * ((i : ℝ) + 1) := by
  simp only [kfac_eq κ hκ, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_range]
  set k := κ p with hk
  rcases lt_trichotomy i k with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    simp
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (lt_irrefl _)]
    simp
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega)]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring

-- `q τ = g * τ`.
private lemma bFreeIndicator_mul_card_divisors {κ : ℕ → ℕ}
    (hκ : ∀ p : ℕ, p.Prime → 1 ≤ κ p) (n : ℕ) :
    (bFreeIndicator κ n : ℝ) * n.divisors.card =
      ∑ d ∈ n.divisors, bFreeKernel κ d * (n / d).divisors.card := by
  set τR : ArithmeticFunction ℝ :=
    ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  set qR : ArithmeticFunction ℝ :=
    ((bFreeIndicator κ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
  have hτ : τR.IsMultiplicative := isMultiplicative_sigma.natCast
  have hq : qR.IsMultiplicative := (bFreeIndicator_isMultiplicative hκ).intCast
  have heq : qR.pmul τR = kernelAF κ * τR := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (hq.pmul hτ) _
      ((kernelAF_isMultiplicative κ).mul hτ)]
    intro p i hp
    rw [pmul_apply, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => kernelAF κ x * τR y),
      Nat.sum_divisors_prime_pow hp]
    simp only [qR, τR, intCoe_apply, natCoe_apply, sigma_zero_apply_prime_pow hp,
      bFreeIndicator_prime_pow' hκ hp, kernelAF_apply, bFreeKernel_prime_pow κ hp]
    have hdiv : ∀ j ∈ range (i + 1), p ^ i / p ^ j = p ^ (i - j) := fun j hj =>
      Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hj)) hp.pos
    rw [sum_congr rfl fun j hj => by rw [hdiv j hj, sigma_zero_apply_prime_pow hp]]
    push_cast
    rw [sum_kfac κ (hκ p hp) i]
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) heq
  simp only [pmul_apply, qR, τR, intCoe_apply, natCoe_apply, sigma_zero_apply] at this
  rw [this, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => kernelAF κ x * ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) :
      ArithmeticFunction ℝ) y)]
  simp only [natCoe_apply, sigma_zero_apply, kernelAF_apply]


private lemma abs_kfac_le (κ : ℕ → ℕ) (p e : ℕ) (he : 1 ≤ e) :
    |kfac κ p e| ≤ if κ p ≤ e then ((e : ℝ) + 1) else 0 := by
  unfold kfac
  rw [ite_eq_right (by omega : e ≠ 0)]
  by_cases h1 : e = κ p
  · subst h1; rw [ite_eq_left rfl, ite_eq_left le_rfl, abs_neg, abs_of_pos (by positivity)]
  · rw [ite_eq_right h1]
    by_cases h2 : e = κ p + 1
    · rw [ite_eq_left h2, ite_eq_left (by omega), abs_of_nonneg (by positivity)]
      subst h2; push_cast; linarith
    · rw [ite_eq_right h2, abs_zero]; split_ifs <;> positivity

private lemma summable_bFreeKernel {κ : ℕ → ℕ} {K : ℕ} (hK : 1 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) {σ : ℝ} (hσ : 1 / (K : ℝ) < σ) :
    Summable fun n : ℕ => |bFreeKernel κ n| * (n : ℝ) ^ (-σ) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hσ0 : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have hKσ : 1 < (K : ℝ) * σ := by
    rw [div_lt_iff₀ (by positivity)] at hσ; linarith
  set F : ArithmeticFunction ℂ := ⟨fun n => ((|bFreeKernel κ n| * (n : ℝ) ^ (-σ) : ℝ) : ℂ),
    by simp [bFreeKernel]⟩ with hF
  have hFapp : ∀ n, F n = ((|bFreeKernel κ n| * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := fun n => rfl
  have hmulK := kernelAF_isMultiplicative κ
  have hFmul : F.IsMultiplicative := by
    refine ⟨?_, fun {m n} hmn => ?_⟩
    · rw [hFapp]
      have := hmulK.map_one
      rw [kernelAF_apply] at this
      simp [this]
    · rw [hFapp, hFapp, hFapp]
      have := hmulK.map_mul_of_coprime hmn
      rw [kernelAF_apply, kernelAF_apply, kernelAF_apply] at this
      rw [this, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), abs_mul]
      push_cast; ring
  set r : ℝ := (2 : ℝ) ^ (-σ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set b : ℕ → ℝ := fun p => (p : ℝ) ^ (-((K : ℝ) * σ)) with hb
  set d : ℕ → ℝ := fun k => ((k : ℝ) + 2) * (2 : ℝ) ^ (((K : ℝ) - 1) * σ) * r ^ k with hd
  have hbs : Summable b := Real.summable_nat_rpow.mpr (by linarith)
  have hds : Summable d := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖ < 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    have h2 := summable_geometric_of_lt_one hr0 hr1
    have h3 : Summable fun k : ℕ => ((k : ℝ) + 2) * r ^ k := by
      have := h1.add (h2.mul_left 2)
      refine this.congr fun k => ?_
      simp only [pow_one]; ring
    refine (h3.mul_right ((2 : ℝ) ^ (((K : ℝ) - 1) * σ))).congr fun k => ?_
    simp only [hd]; ring
  have hb0 : ∀ n, 0 ≤ b n := fun n => by simp only [hb]; positivity
  have hd0 : ∀ n, 0 ≤ d n := fun n => by simp only [hd]; positivity
  have hbound : ∀ p k : ℕ, p.Prime → ‖F (p ^ (k + 1))‖ ≤ b p * d k := by
    intro p k hp
    rw [hFapp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      bFreeKernel_prime_pow κ hp]
    have hk := abs_kfac_le κ p (k + 1) (by omega)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpow : (((p ^ (k + 1) : ℕ) : ℝ)) ^ (-σ) = (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; push_cast; ring
    rw [hpow]
    by_cases hKk : K ≤ k + 1
    · -- p^{-(k+1)σ} ≤ p^{-Kσ} 2^{(K-1)σ} r^k
      have hkR : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hKk
      have e1 : (p : ℝ) ^ (-(((k : ℝ) + 1) * σ)) =
          (p : ℝ) ^ (-((K : ℝ) * σ)) * (p : ℝ) ^ (-(((k : ℝ) + 1 - K) * σ)) := by
        rw [← Real.rpow_add hp0]; congr 1; ring
      have e2 : (p : ℝ) ^ (-(((k : ℝ) + 1 - K) * σ)) ≤ (2 : ℝ) ^ (-(((k : ℝ) + 1 - K) * σ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by nlinarith)
      have e3 : (2 : ℝ) ^ (-(((k : ℝ) + 1 - K) * σ)) = (2 : ℝ) ^ (((K : ℝ) - 1) * σ) * r ^ k := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hk' : |kfac κ p (k + 1)| ≤ (k : ℝ) + 2 := by
        refine hk.trans ?_; split_ifs <;> push_cast <;> linarith
      calc |kfac κ p (k + 1)| * (p : ℝ) ^ (-(((k : ℝ) + 1) * σ))
          ≤ ((k : ℝ) + 2) *
              ((p : ℝ) ^ (-((K : ℝ) * σ)) * ((2 : ℝ) ^ (((K : ℝ) - 1) * σ) * r ^ k)) := by
            rw [e1]
            apply mul_le_mul hk' _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (e2.trans_eq e3) (by positivity)
        _ = b p * d k := by simp only [hb, hd]; ring
    · have hκk : ¬ κ p ≤ k + 1 := fun h => hKk ((hmin p hp).trans h)
      rw [ite_eq_right hκk] at hk
      have : kfac κ p (k + 1) = 0 := abs_nonpos_iff.mp hk
      rw [this, abs_zero, zero_mul]
      exact mul_nonneg (hb0 p) (hd0 k)
  have := summable_of_prime_power_bound hFmul hbs hds hb0 hd0 hbound
  refine this.congr fun n => ?_
  rw [hFapp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma tsum_bFreeKernel_coprime {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) (ξ : ℕ) :
    ∑' n : ℕ, (if n.Coprime ξ then bFreeKernel κ n / n else 0) =
      ∏' p : Nat.Primes, if (p : ℕ).Coprime ξ then
        (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1)) else 1 := by
  set f : ℕ → ℝ := fun n => if n.Coprime ξ then bFreeKernel κ n / n else 0 with hfdef
  have hκ : ∀ p, p.Prime → 1 ≤ κ p := fun p hp => (by omega : 1 ≤ K).trans (hmin p hp)
  have hg1 : bFreeKernel κ 1 = 1 := by
    have := (kernelAF_isMultiplicative κ).map_one; rwa [kernelAF_apply] at this
  have hf1 : f 1 = 1 := by simp [hfdef, hg1]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    have hg := (kernelAF_isMultiplicative κ).map_mul_of_coprime hmn
    rw [kernelAF_apply, kernelAF_apply, kernelAF_apply] at hg
    simp only [hfdef, Nat.coprime_mul_iff_left]
    by_cases h1 : m.Coprime ξ <;> by_cases h2 : n.Coprime ξ
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, hg, Nat.cast_mul]
      rw [mul_div_mul_comm]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
    · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hsum : Summable (fun n => ‖f n‖) := by
    have h := summable_bFreeKernel (σ := 1) (by omega : 1 ≤ K) hmin (by
      rw [div_lt_one (by positivity)]; linarith)
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) h
    simp only [hfdef]
    split_ifs
    · rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.rpow_neg_one, div_eq_mul_inv]
    · rw [norm_zero]; positivity
  have hf0 : f 0 = 0 := by simp [hfdef, bFreeKernel]
  rw [← EulerProduct.eulerProduct_tprod hf1 hmul hsum hf0]
  apply tprod_congr
  intro p
  have hpp := p.prop
  by_cases hp : (p : ℕ).Coprime ξ
  · rw [ite_eq_left hp]
    have hval : ∀ e : ℕ, f ((p : ℕ) ^ e) = kfac κ p e / (p : ℝ) ^ e := by
      intro e
      simp only [hfdef, ite_eq_left (Nat.Coprime.pow_left e hp), bFreeKernel_prime_pow κ hpp,
        Nat.cast_pow]
    have hsupp : ∀ e ∉ range (κ p + 2), f ((p : ℕ) ^ e) = 0 := by
      intro e he
      rw [mem_range, not_lt] at he
      rw [hval]
      unfold kfac
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_div]
    rw [tsum_eq_sum hsupp]
    simp only [hval, kfac_eq κ (hκ p hpp), add_div, ite_div, zero_div, sum_add_distrib,
      sum_ite_eq', mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [pow_zero, div_one]
    ring
  · rw [ite_eq_right hp]
    rw [tsum_eq_single 0]
    · simp [hfdef, hg1]
    · intro e he
      simp only [hfdef]
      rw [ite_eq_right]
      intro h
      apply hp
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self (p : ℕ) he) h

end Kernel

/-! ### Assembly -/

private lemma bFreeKernel_zero (κ : ℕ → ℕ) : bFreeKernel κ 0 = 0 := by
  simp [bFreeKernel]

private lemma sum_filter_divisors_eq (ξ a N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => n % ξ = a), ∑ d ∈ n.divisors, F d (n / d) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ (Icc 1 (N / d)).filter (fun m => (d * m) % ξ = a), F d m := by
  rw [sum_comm' (t' := Icc 1 N) (s' := fun d => ((Icc 1 N).filter (fun n => n % ξ = a)).filter
    (fun n => d ∣ n))]
  · refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    apply sum_nbij' (fun n => n / d) (fun m => d * m)
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      obtain ⟨⟨⟨hn1, hnN⟩, hr⟩, k, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left k hd0]
      refine ⟨⟨Nat.pos_of_mul_pos_left hn1, ?_⟩, hr⟩
      rw [Nat.le_div_iff_mul_le hd0, mul_comm]; exact hnN
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, hmN⟩, hr⟩ := hm
      refine ⟨⟨⟨Nat.mul_pos hd0 hm1, ?_⟩, hr⟩, dvd_mul_right d m⟩
      calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmN
        _ ≤ N := Nat.mul_div_le N d
    · intro n hn
      simp only [mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro m _
      exact Nat.mul_div_cancel_left m hd0
    · intro n hn
      rfl
  · intro n d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hn1, hnN⟩, hr⟩, hdn, -⟩
      exact ⟨⟨⟨⟨hn1, hnN⟩, hr⟩, hdn⟩,
        ⟨Nat.pos_of_dvd_of_pos hdn hn1, (Nat.le_of_dvd hn1 hdn).trans hnN⟩⟩
    · rintro ⟨⟨⟨⟨hn1, hnN⟩, hr⟩, hdn⟩, -⟩
      exact ⟨⟨⟨hn1, hnN⟩, hr⟩, hdn, by omega⟩

-- Tail of a dominated series.
private lemma abs_tsum_sub_sum_le {f w : ℕ → ℝ} (hw : Summable w) (hw0 : ∀ d, 0 ≤ w d)
    (hfs : Summable f) (hf0 : f 0 = 0) (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfw : ∀ d, N < d → |f d| ≤ C * w d) :
    |∑' d, f d - ∑ d ∈ Icc 1 N, f d| ≤ C * ∑' d, w d := by
  have hsplit := hfs.sum_add_tsum_nat_add (N + 1)
  have hI : ∑ d ∈ range (N + 1), f d = ∑ d ∈ Icc 1 N, f d := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hf0, zero_add]
    rfl
  rw [← hsplit, hI, add_sub_cancel_left]
  have htail : Summable (fun i => f (i + (N + 1))) := (summable_nat_add_iff (N + 1)).mpr hfs
  have hwtail : Summable (fun i => w (i + (N + 1))) := (summable_nat_add_iff (N + 1)).mpr hw
  calc |∑' i, f (i + (N + 1))| ≤ ∑' i, |f (i + (N + 1))| := by
        have := norm_tsum_le_tsum_norm (f := fun i => f (i + (N + 1)))
          (by simpa only [Real.norm_eq_abs] using htail.abs)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' i, C * w (i + (N + 1)) :=
        Summable.tsum_le_tsum (fun i => hfw _ (by omega)) htail.abs (hwtail.mul_left C)
    _ = C * ∑' i, w (i + (N + 1)) := tsum_mul_left
    _ ≤ C * ∑' d, w d := by
        apply mul_le_mul_of_nonneg_left _ hC
        have := hw.sum_add_tsum_nat_add (N + 1)
        have h0 : 0 ≤ ∑ d ∈ range (N + 1), w d := sum_nonneg fun d _ => hw0 d
        linarith

private lemma lhs_eq {κ : ℕ → ℕ} (hκ : ∀ p : ℕ, p.Prime → 1 ≤ κ p) {a ξ : ℕ} (β : ℕ → ℕ)
    (hβ : ∀ d, d.Coprime ξ → ∀ m, ((d * m) % ξ = a ↔ m % ξ = β d % ξ))
    (hnc : ∀ d, ¬ d.Coprime ξ → ∀ m, (d * m) % ξ ≠ a) (x : ℝ) :
    ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % ξ = a), (bFreeIndicator κ n : ℝ) * n.divisors.card =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (if d.Coprime ξ then bFreeKernel κ d *
        ∑ m ∈ (Icc 1 ⌊x / d⌋₊).filter (fun m => m % ξ = β d % ξ), (m.divisors.card : ℝ)
        else 0) := by
  rw [sum_congr rfl fun n _ => bFreeIndicator_mul_card_divisors hκ n,
    sum_filter_divisors_eq ξ a ⌊x⌋₊ (fun d m => bFreeKernel κ d * (m.divisors.card : ℝ))]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, ← Nat.floor_div_natCast]
  split_ifs with h
  · congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext m; simp only [mem_filter]; rw [hβ d h m]
  · rw [filter_false_of_mem (fun m _ => hnc d h m), sum_empty, mul_zero]

private lemma assembly {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) {a ξ : ℕ} (haξ : a < ξ) (hcop : a.Coprime ξ)
    {η : ℝ} (hη : 1 / (K : ℝ) ≤ η) (hη3 : 1 / 3 ≤ η) (hη2 : η ≤ 1 / 2) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ =>
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % ξ = a),
            (bFreeIndicator κ n : ℝ) * n.divisors.card) -
          (Nat.totient ξ : ℝ) / (ξ : ℝ) ^ 2 *
            (∏' p : Nat.Primes, if (p : ℕ).Coprime ξ then
              (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1)) else 1) *
            x * Real.log x - c * x) =O[atTop]
        fun x => x ^ (η + ε) := by
  have hξ : 1 ≤ ξ := by omega
  have : NeZero ξ := ⟨by omega⟩
  have hκ : ∀ p, p.Prime → 1 ≤ κ p := fun p hp => (by omega : 1 ≤ K).trans (hmin p hp)
  have ham : a % ξ = a := Nat.mod_eq_of_lt haξ
  -- residues
  have hres : ∀ d : ℕ, ∃ β : ℕ, d.Coprime ξ → β < ξ ∧ β.Coprime ξ ∧
      ∀ m, ((d * m) % ξ = a ↔ m % ξ = β) := by
    intro d
    by_cases hd : d.Coprime ξ
    · obtain ⟨β, hβ, hβ'⟩ := exists_residue (b := a) hd
      have hiff : ∀ m, ((d * m) % ξ = a ↔ m % ξ = β) := fun m => by
        rw [← hβ' d m rfl, ham]
      refine ⟨β, fun _ => ⟨hβ, ?_, hiff⟩⟩
      by_contra hnc
      have h1 := not_mod_eq_of_not_coprime hcop hnc d
      rw [mul_comm, ham] at h1
      exact h1 ((hiff β).mpr (Nat.mod_eq_of_lt hβ))
    · exact ⟨0, fun h => absurd h hd⟩
  choose β hβ using hres
  -- constants for each residue
  have hconst : ∀ r : ℕ, ∃ c : ℝ, r.Coprime ξ → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % ξ = r % ξ), (n.divisors.card : ℝ) -
          (Nat.totient ξ : ℝ) / (ξ : ℝ) ^ 2 * y * Real.log y - c * y| ≤
        B * y ^ ((1 : ℝ) / 3 + ε) := by
    intro r
    by_cases hr : r.Coprime ξ
    · obtain ⟨c, hc⟩ := divisor_sum_progression hξ hr
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose cr hcr using hconst
  set g := bFreeKernel κ with hg
  set f1 : ℕ → ℝ := fun d => if d.Coprime ξ then g d / d else 0 with hf1
  set f2 : ℕ → ℝ := fun d => if d.Coprime ξ then g d * Real.log d / d else 0 with hf2
  set f3 : ℕ → ℝ := fun d => if d.Coprime ξ then g d * cr (β d) / d else 0 with hf3
  set Φ : ℝ := (Nat.totient ξ : ℝ) / (ξ : ℝ) ^ 2 with hΦ
  refine ⟨-Φ * ∑' d, f2 d + ∑' d, f3 d, fun ε hε => ?_⟩
  set ε1 := min ε (1 / 4) with hε1
  have hε10 : 0 < ε1 := lt_min hε (by norm_num)
  have hε1ε : ε1 ≤ ε := min_le_left _ _
  have hε14 : ε1 ≤ 1 / 4 := min_le_right _ _
  set σ := η + ε1 / 2 with hσ
  set δ := ε1 / 4 with hδ
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hσK : 1 / (K : ℝ) < σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ 1 := by rw [hσ]; linarith
  have hσδ : σ + δ ≤ 1 := by rw [hσ, hδ]; linarith
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set w : ℕ → ℝ := fun d => |g d| * (d : ℝ) ^ (-σ) with hw
  have hws : Summable w := summable_bFreeKernel (by omega) hmin hσK
  have hw0 : ∀ d, 0 ≤ w d := fun d => by simp only [hw]; positivity
  set Sσ := ∑' d, w d with hSσ
  have hSσ0 : 0 ≤ Sσ := tsum_nonneg hw0
  -- residue bounds
  have hB : ∀ r : ℕ, ∃ B : ℝ, r.Coprime ξ → ∀ y : ℝ, 1 ≤ y →
      |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % ξ = r % ξ), (n.divisors.card : ℝ) -
          Φ * y * Real.log y - cr r * y| ≤ B * y ^ ((1 : ℝ) / 3 + ε1 / 2) := by
    intro r
    by_cases hr : r.Coprime ξ
    · obtain ⟨B, hBr⟩ := hcr r hr (ε1 / 2) (by positivity)
      exact ⟨B, fun _ => hBr⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Bf hBf using hB
  set Bmax := ∑ r ∈ range ξ, |Bf r| with hBmax
  set Cmax := ∑ r ∈ range ξ, |cr r| with hCmax
  have hBmax0 : 0 ≤ Bmax := sum_nonneg fun _ _ => abs_nonneg _
  have hCmax0 : 0 ≤ Cmax := sum_nonneg fun _ _ => abs_nonneg _
  have hBle : ∀ r, r < ξ → |Bf r| ≤ Bmax := fun r hr =>
    single_le_sum (f := fun r => |Bf r|) (fun _ _ => abs_nonneg _) (mem_range.mpr hr)
  have hCle : ∀ r, r < ξ → |cr r| ≤ Cmax := fun r hr =>
    single_le_sum (f := fun r => |cr r|) (fun _ _ => abs_nonneg _) (mem_range.mpr hr)
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  -- the bound
  set M := Sσ * (Φ * (6 / ε1) + Cmax + Bmax) with hM
  apply IsBigO.of_bound M
  rw [eventually_atTop]
  refine ⟨1, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hbig : ∀ d : ℕ, N < d → x ≤ d := by
    intro d hd
    have : (N : ℝ) + 1 ≤ d := by exact_mod_cast hd
    linarith
  -- decomposition of the left side
  have hβ' : ∀ d, d.Coprime ξ → ∀ m, ((d * m) % ξ = a ↔ m % ξ = β d % ξ) := by
    intro d hd m
    rw [Nat.mod_eq_of_lt (hβ d hd).1]; exact (hβ d hd).2.2 m
  have hnc : ∀ d, ¬ d.Coprime ξ → ∀ m, (d * m) % ξ ≠ a := by
    intro d hd m; rw [← ham]; exact not_mod_eq_of_not_coprime hcop hd m
  rw [lhs_eq hκ β hβ' hnc x]
  set D : ℕ → ℝ := fun d => ∑ m ∈ (Icc 1 ⌊x / d⌋₊).filter (fun m => m % ξ = β d % ξ),
    (m.divisors.card : ℝ) with hD
  set E : ℕ → ℝ := fun d => D d - Φ * (x / d) * Real.log (x / d) - cr (β d) * (x / d) with hE
  have hterm : ∀ d ∈ Icc 1 N, (if d.Coprime ξ then g d * D d else 0) =
      Φ * x * Real.log x * f1 d - Φ * x * f2 d + x * f3 d +
        (if d.Coprime ξ then g d * E d else 0) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < d := by linarith
    simp only [hf1, hf2, hf3, hE]
    split_ifs
    · rw [Real.log_div hx0.ne' hd0.ne']
      field_simp
      ring
    · simp
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, ← mul_sum]
  rw [← tsum_bFreeKernel_coprime hK hmin ξ]
  set S1 := ∑ d ∈ Icc 1 N, f1 d
  set S2 := ∑ d ∈ Icc 1 N, f2 d
  set S3 := ∑ d ∈ Icc 1 N, f3 d
  set Er := ∑ d ∈ Icc 1 N, (if d.Coprime ξ then g d * E d else 0) with hEr
  have hG1 : ∑' n : ℕ, (if n.Coprime ξ then bFreeKernel κ n / n else 0) = ∑' d, f1 d := rfl
  rw [hG1]
  have hid : Φ * x * Real.log x * S1 - Φ * x * S2 + x * S3 + Er -
      Φ * (∑' d, f1 d) * x * Real.log x - (-Φ * ∑' d, f2 d + ∑' d, f3 d) * x =
      Φ * x * Real.log x * (S1 - ∑' d, f1 d) - Φ * x * (S2 - ∑' d, f2 d) +
        x * (S3 - ∑' d, f3 d) + Er := by ring
  rw [hid]
  -- pointwise facts
  have hg0 : g 0 = 0 := bFreeKernel_zero κ
  have hrpow_le : ∀ d : ℕ, 1 ≤ d → ∀ t : ℝ, t ≤ 0 → ((d : ℝ) ^ t ≤ 1) := fun d hd t ht =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) ht
  have hdiv_bound : ∀ d : ℕ, 1 ≤ d → |g d| / d = w d * (d : ℝ) ^ (σ - 1) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [hw]
    rw [mul_assoc, ← Real.rpow_add hd0, show -σ + (σ - 1) = -1 by ring, Real.rpow_neg_one,
      div_eq_mul_inv]
  -- summability
  have hf1s : Summable f1 := by
    refine Summable.of_norm_bounded hws fun d => ?_
    simp only [hf1, Real.norm_eq_abs]
    split_ifs
    · rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0; simp [hg0, hw]
      · rw [abs_div, Nat.abs_cast, hdiv_bound d hpos]
        exact mul_le_of_le_one_right (hw0 d) (hrpow_le d hpos _ (by linarith))
    · rw [abs_zero]; exact hw0 d
  have hlog_bound : ∀ d : ℕ, 1 ≤ d →
      |g d * Real.log d / d| ≤ (1 / δ) * w d * (d : ℝ) ^ (σ + δ - 1) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hl : Real.log d ≤ (d : ℝ) ^ δ / δ := Real.log_le_rpow_div hd0.le hδ0
    rw [abs_div, abs_mul, abs_of_nonneg hl0, Nat.abs_cast]
    calc |g d| * Real.log d / d ≤ |g d| * ((d : ℝ) ^ δ / δ) / d := by gcongr
      _ = (1 / δ) * w d * (d : ℝ) ^ (σ + δ - 1) := by
          simp only [hw]
          rw [mul_assoc (1 / δ), mul_assoc, ← Real.rpow_add hd0,
            show -σ + (σ + δ - 1) = δ - 1 by ring, Real.rpow_sub hd0, Real.rpow_one]
          field_simp
  have hf2s : Summable f2 := by
    refine Summable.of_norm_bounded (hws.mul_left (1 / δ)) fun d => ?_
    simp only [hf2, Real.norm_eq_abs]
    split_ifs
    · rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0; simp [hg0, hw]
      · refine (hlog_bound d hpos).trans ?_
        exact mul_le_of_le_one_right (by positivity) (hrpow_le d hpos _ (by linarith))
    · rw [abs_zero]; positivity
  have hf3s : Summable f3 := by
    refine Summable.of_norm_bounded (hws.mul_left Cmax) fun d => ?_
    simp only [hf3, Real.norm_eq_abs]
    split_ifs with hcd
    · rcases Nat.eq_zero_or_pos d with h0 | hpos
      · subst h0; simp [hg0, hw]
      · rw [abs_div, abs_mul, Nat.abs_cast, mul_div_right_comm, hdiv_bound d hpos]
        have h1 : (d : ℝ) ^ (σ - 1) ≤ 1 := hrpow_le d hpos _ (by linarith)
        have h2 := hCle (β d) (hβ d hcd).1
        calc w d * (d : ℝ) ^ (σ - 1) * |cr (β d)| ≤ w d * 1 * Cmax := by
              gcongr
          _ = Cmax * w d := by ring
    · rw [abs_zero]; positivity
  -- tails
  have hT1 : |S1 - ∑' d, f1 d| ≤ x ^ (σ - 1) * Sσ := by
    rw [abs_sub_comm]
    refine abs_tsum_sub_sum_le hws hw0 hf1s (by simp [hf1, hg0]) N (by positivity) ?_
    intro d hd
    have hd1 : 1 ≤ d := by omega
    have hxd := hbig d hd
    simp only [hf1]
    split_ifs
    · rw [abs_div, Nat.abs_cast, hdiv_bound d hd1, mul_comm (x ^ (σ - 1))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hxd (by linarith))
        (hw0 d)
    · rw [abs_zero]; exact mul_nonneg (by positivity) (hw0 d)
  have hT2 : |S2 - ∑' d, f2 d| ≤ (1 / δ) * x ^ (σ + δ - 1) * Sσ := by
    rw [abs_sub_comm]
    refine abs_tsum_sub_sum_le hws hw0 hf2s (by simp [hf2, hg0]) N (by positivity) ?_
    intro d hd
    have hd1 : 1 ≤ d := by omega
    have hxd := hbig d hd
    simp only [hf2]
    split_ifs
    · refine (hlog_bound d hd1).trans ?_
      have : (d : ℝ) ^ (σ + δ - 1) ≤ x ^ (σ + δ - 1) :=
        Real.rpow_le_rpow_of_nonpos hx0 hxd (by linarith)
      calc 1 / δ * w d * (d : ℝ) ^ (σ + δ - 1) ≤ 1 / δ * w d * x ^ (σ + δ - 1) := by
            gcongr
        _ = 1 / δ * x ^ (σ + δ - 1) * w d := by ring
    · rw [abs_zero]; exact mul_nonneg (by positivity) (hw0 d)
  have hT3 : |S3 - ∑' d, f3 d| ≤ Cmax * x ^ (σ - 1) * Sσ := by
    rw [abs_sub_comm]
    refine abs_tsum_sub_sum_le hws hw0 hf3s (by simp [hf3, hg0]) N (by positivity) ?_
    intro d hd
    have hd1 : 1 ≤ d := by omega
    have hxd := hbig d hd
    simp only [hf3]
    split_ifs with hcd
    · rw [abs_div, abs_mul, Nat.abs_cast, mul_div_right_comm, hdiv_bound d hd1]
      have h1 : (d : ℝ) ^ (σ - 1) ≤ x ^ (σ - 1) :=
        Real.rpow_le_rpow_of_nonpos hx0 hxd (by linarith)
      have h2 := hCle (β d) (hβ d hcd).1
      calc w d * (d : ℝ) ^ (σ - 1) * |cr (β d)| ≤ w d * x ^ (σ - 1) * Cmax := by
            gcongr
        _ = Cmax * x ^ (σ - 1) * w d := by ring
    · rw [abs_zero]; exact mul_nonneg (by positivity) (hw0 d)
  -- error term
  have hEb : |Er| ≤ Bmax * x ^ σ * Sσ := by
    rw [hEr]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hbd : ∀ d ∈ Icc 1 N, |(if d.Coprime ξ then g d * E d else 0)| ≤ Bmax * x ^ σ * w d := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hdx : (d : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hd).2) hNx
      have hy1 : 1 ≤ x / d := by rw [le_div_iff₀ hd0]; linarith
      split_ifs with hcd
      · have hβd := hβ d hcd
        have hEd := hBf (β d) hβd.2.1 (x / d) hy1
        rw [abs_mul]
        have hEd' : |E d| ≤ Bmax * (x / d) ^ σ := by
          refine hEd.trans ?_
          have h1 : Bf (β d) ≤ Bmax := (le_abs_self _).trans (hBle (β d) hβd.1)
          have h2 : (x / d) ^ ((1 : ℝ) / 3 + ε1 / 2) ≤ (x / d) ^ σ :=
            Real.rpow_le_rpow_of_exponent_le hy1 (by rw [hσ]; linarith)
          have h3 : 0 ≤ (x / d) ^ ((1 : ℝ) / 3 + ε1 / 2) := by positivity
          calc Bf (β d) * (x / d) ^ ((1 : ℝ) / 3 + ε1 / 2)
              ≤ Bmax * (x / d) ^ ((1 : ℝ) / 3 + ε1 / 2) :=
                mul_le_mul_of_nonneg_right h1 h3
            _ ≤ Bmax * (x / d) ^ σ := mul_le_mul_of_nonneg_left h2 hBmax0
        calc |g d| * |E d| ≤ |g d| * (Bmax * (x / d) ^ σ) :=
              mul_le_mul_of_nonneg_left hEd' (abs_nonneg _)
          _ = Bmax * x ^ σ * w d := by
              simp only [hw]
              rw [Real.div_rpow hx0.le hd0.le, Real.rpow_neg hd0.le]
              ring
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hBmax0 (by positivity)) (hw0 d)
    refine (sum_le_sum hbd).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hBmax0 (by positivity))
    exact hws.sum_le_tsum _ (fun d _ => hw0 d)
  -- combine
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxσ : x * x ^ (σ - 1) = x ^ σ := by
    rw [mul_comm, ← Real.rpow_add_one hx0.ne']; ring_nf
  have hxσδ : x * x ^ (σ + δ - 1) = x ^ σ * x ^ δ := by
    rw [mul_comm, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]; ring_nf
  set t := x ^ (ε1 / 2) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hx (by positivity)
  have hlogt : Real.log x ≤ (2 / ε1) * t := by
    have := Real.log_le_rpow_div hx0.le (by positivity : 0 < ε1 / 2)
    rw [ht]; calc Real.log x ≤ x ^ (ε1 / 2) / (ε1 / 2) := this
      _ = 2 / ε1 * x ^ (ε1 / 2) := by field_simp
  have hδt : x ^ δ ≤ t := Real.rpow_le_rpow_of_exponent_le hx (by rw [hδ]; linarith)
  have hxs0 : 0 < x ^ σ := Real.rpow_pos_of_pos hx0 _
  have hfin : x ^ σ * t ≤ x ^ (η + ε) := by
    rw [ht, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by rw [hσ]; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hA1 : |Φ * x * Real.log x * (S1 - ∑' d, f1 d)| ≤ Φ * Real.log x * (x ^ σ * Sσ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Φ * x * Real.log x * |S1 - ∑' d, f1 d| ≤ Φ * x * Real.log x * (x ^ (σ - 1) * Sσ) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = Φ * Real.log x * ((x * x ^ (σ - 1)) * Sσ) := by ring
      _ = Φ * Real.log x * (x ^ σ * Sσ) := by rw [hxσ]
  have hA2 : |Φ * x * (S2 - ∑' d, f2 d)| ≤ Φ * (1 / δ) * (x ^ σ * x ^ δ) * Sσ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Φ * x * |S2 - ∑' d, f2 d| ≤ Φ * x * ((1 / δ) * x ^ (σ + δ - 1) * Sσ) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
      _ = Φ * (1 / δ) * (x * x ^ (σ + δ - 1)) * Sσ := by ring
      _ = Φ * (1 / δ) * (x ^ σ * x ^ δ) * Sσ := by rw [hxσδ]
  have hA3 : |x * (S3 - ∑' d, f3 d)| ≤ Cmax * x ^ σ * Sσ := by
    rw [abs_mul, abs_of_pos hx0]
    calc x * |S3 - ∑' d, f3 d| ≤ x * (Cmax * x ^ (σ - 1) * Sσ) :=
          mul_le_mul_of_nonneg_left hT3 hx0.le
      _ = Cmax * (x * x ^ (σ - 1)) * Sσ := by ring
      _ = Cmax * x ^ σ * Sσ := by rw [hxσ]
  have htri : |Φ * x * Real.log x * (S1 - ∑' d, f1 d) - Φ * x * (S2 - ∑' d, f2 d) +
      x * (S3 - ∑' d, f3 d) + Er| ≤ |Φ * x * Real.log x * (S1 - ∑' d, f1 d)| +
        |Φ * x * (S2 - ∑' d, f2 d)| + |x * (S3 - ∑' d, f3 d)| + |Er| := by
    have h1 := abs_sub (Φ * x * Real.log x * (S1 - ∑' d, f1 d)) (Φ * x * (S2 - ∑' d, f2 d))
    have h2 := abs_add_le (Φ * x * Real.log x * (S1 - ∑' d, f1 d) - Φ * x * (S2 - ∑' d, f2 d))
      (x * (S3 - ∑' d, f3 d))
    have h3 := abs_add_le (Φ * x * Real.log x * (S1 - ∑' d, f1 d) - Φ * x * (S2 - ∑' d, f2 d) +
      x * (S3 - ∑' d, f3 d)) Er
    linarith
  refine htri.trans ?_
  have hδinv : 1 / δ = 4 / ε1 := by rw [hδ]; field_simp
  have hkey : Φ * Real.log x * (x ^ σ * Sσ) + Φ * (1 / δ) * (x ^ σ * x ^ δ) * Sσ +
      Cmax * x ^ σ * Sσ + Bmax * x ^ σ * Sσ ≤ M * (x ^ σ * t) := by
    rw [hM, hδinv]
    have e1 : Φ * Real.log x * (x ^ σ * Sσ) ≤ Φ * ((2 / ε1) * t) * (x ^ σ * Sσ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogt hΦ0) (by positivity)
    have e2 : Φ * (4 / ε1) * (x ^ σ * x ^ δ) * Sσ ≤ Φ * (4 / ε1) * (x ^ σ * t) * Sσ := by
      apply mul_le_mul_of_nonneg_right _ hSσ0
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδt hxs0.le) (by positivity)
    have e3 : Cmax * x ^ σ * Sσ ≤ Cmax * (x ^ σ * t) * Sσ := by
      apply mul_le_mul_of_nonneg_right _ hSσ0
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hxs0.le ht1) hCmax0
    have e4 : Bmax * x ^ σ * Sσ ≤ Bmax * (x ^ σ * t) * Sσ := by
      apply mul_le_mul_of_nonneg_right _ hSσ0
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hxs0.le ht1) hBmax0
    have e5 : Φ * ((2 / ε1) * t) * (x ^ σ * Sσ) + Φ * (4 / ε1) * (x ^ σ * t) * Sσ +
        Cmax * (x ^ σ * t) * Sσ + Bmax * (x ^ σ * t) * Sσ =
        Sσ * (Φ * (6 / ε1) + Cmax + Bmax) * (x ^ σ * t) := by ring
    linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  calc |Φ * x * Real.log x * (S1 - ∑' d, f1 d)| + |Φ * x * (S2 - ∑' d, f2 d)| +
        |x * (S3 - ∑' d, f3 d)| + |Er|
      ≤ Φ * Real.log x * (x ^ σ * Sσ) + Φ * (1 / δ) * (x ^ σ * x ^ δ) * Sσ +
        Cmax * x ^ σ * Sσ + Bmax * x ^ σ * Sσ := by linarith
    _ ≤ M * (x ^ σ * t) := hkey
    _ ≤ M * x ^ (η + ε) := mul_le_mul_of_nonneg_left hfin hM0

@[expose] public section

/-- **Asymptotic for the divisor function summed over $B_\kappa$-free integers in a progression.**
Let $\kappa$ be a function from the natural numbers to the natural numbers and let $K$ be the
minimum of $\kappa(p)$ over the primes $p$: $\kappa(p) \ge K$ for every prime $p$, with equality
for some prime. Assume $K \ge 2$ and $K \ne 3$. Let $a$ and $\xi$ be natural numbers with
$a < \xi$ and $\gcd(a, \xi) = 1$. Let $q_{B_\kappa}$ be the indicator of $B_\kappa$-free
integers, $\tau(n)$ the number of positive divisors of $n$ and $\varphi$ Euler's totient
function, and put

$$C_{\kappa,\xi} = \prod_{p \nmid \xi} \Bigl(1 - \frac{\kappa(p) + 1}{p^{\kappa(p)}} +
\frac{\kappa(p)}{p^{\kappa(p)+1}}\Bigr),$$

the product running over the primes $p$ that do not divide $\xi$. Let $\eta = 1/2$ if $K = 2$
and $\eta = 1/3$ if $K \ge 4$. Then there is a real constant $\tilde c$ such that for every
$\varepsilon > 0$, as $x \to \infty$,

$$\sum_{\substack{1 \le n \le x \\ n \equiv a \pmod{\xi}}} q_{B_\kappa}(n) \tau(n) =
\frac{\varphi(\xi)}{\xi^2} C_{\kappa,\xi} \, x \log x + \tilde c x + O(x^{\eta + \varepsilon}).$$

The case $K = 3$ is not covered by the paper's statement and is excluded.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Corollary 3, Equation (15) (`integers-2024-A75-cor-3`). -/
public theorem bFree_divisor_sum_progression_asymptotic {κ : ℕ → ℕ} {K : ℕ} (hK : 2 ≤ K)
    (hK3 : K ≠ 3) (hmin : ∀ p : ℕ, p.Prime → K ≤ κ p) (hatt : ∃ p : ℕ, p.Prime ∧ κ p = K)
    {a ξ : ℕ} (haξ : a < ξ) (hcop : a.Coprime ξ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ =>
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % ξ = a),
            (bFreeIndicator κ n : ℝ) * n.divisors.card) -
          (Nat.totient ξ : ℝ) / (ξ : ℝ) ^ 2 *
            (∏' p : Nat.Primes, if (p : ℕ).Coprime ξ then
              (1 - (κ p + 1) / (p : ℝ) ^ κ p + κ p / (p : ℝ) ^ (κ p + 1)) else 1) *
            x * Real.log x - c * x) =O[atTop]
        fun x => x ^ ((if K = 2 then (1 : ℝ) / 2 else 1 / 3) + ε) := by
  by_cases h2 : K = 2
  · subst h2
    simpa only [ite_true] using assembly le_rfl hmin haξ hcop (η := 1 / 2) (by norm_num)
      (by norm_num) le_rfl
  · have hK4 : 4 ≤ K := by omega
    have hKR : (4 : ℝ) ≤ K := by exact_mod_cast hK4
    simpa only [h2, ite_false] using assembly hK hmin haξ hcop (η := 1 / 3)
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) le_rfl (by norm_num)

end

end MetaMathlibExt
