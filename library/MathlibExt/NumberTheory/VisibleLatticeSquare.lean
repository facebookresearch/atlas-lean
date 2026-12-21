/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density of visible lattice points in a positive square

Möbius inversion over common divisors counts the ordered coprime pairs. The terms after
normalization are dominated by the summable reciprocal squares. The Möbius Dirichlet series
at two gives the resulting constant.

## References

* J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Lemma 17.2 and Theorem 17.3,
  pp. 1–2, <https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius

/-- **Visible points in the positive square.** Count the ordered pairs $(a,b)$ with
$1\le a,b\le N$ and $\gcd(a,b)=1$.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Lemma 17.2 and the counting
argument for Theorem 17.3, pp. 1–2, <https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>. -/
@[expose] public def visibleSquareCount (N : ℕ) : ℕ :=
  (((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun u : ℕ × ℕ ↦ u.1.Coprime u.2)).card

private lemma sum_indicator (N a b : ℕ) (ha : a ∈ Ioc 0 N) (hb : b ∈ Ioc 0 N) :
    (if a.Coprime b then (1 : ℝ) else 0) =
      ∑ d ∈ Ioc 0 N, if d ∣ a ∧ d ∣ b then (μ d : ℝ) else 0 := by
  have hpos := Nat.gcd_pos_of_pos_left b (mem_Ioc.mp ha).1
  have he : (Ioc 0 N).filter (fun d ↦ d ∣ a ∧ d ∣ b) = (a.gcd b).divisors := by
    ext d; simp only [mem_filter, mem_Ioc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_,H⟩; exact ⟨H,hpos.ne'⟩
    · rintro ⟨⟨h1,h2⟩,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (mem_Ioc.mp ha).1,
        (Nat.le_of_dvd (mem_Ioc.mp hb).1 h2).trans (mem_Ioc.mp hb).2⟩,h1,h2⟩
  have H := congrArg (fun f : ArithmeticFunction ℝ ↦ f (a.gcd b))
    (coe_zeta_mul_coe_moebius (R := ℝ))
  rw [← sum_filter, he]; symm
  simpa only [coe_zeta_mul_apply, intCoe_apply, ArithmeticFunction.one_apply, Nat.Coprime] using H

/-- **Exact visible-square count.** The visible-point count in $[1,N]^2$ is
$\sum_{d=1}^N\mu(d)\lfloor N/d\rfloor^2$.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Lemma 17.2, p. 1,
<https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>; the finite identity is derived here by Möbius inversion of its coprimality criterion. -/
public theorem visibleSquareCount_eq_sum (N : ℕ) : (visibleSquareCount N : ℝ) =
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ)^2 := by
  classical
  let S := Ioc 0 N
  let B := S ×ˢ S
  change ((B.filter _).card : ℝ) = _
  rw [← sum_boole]
  calc
    _ = ∑ u ∈ B, ∑ d ∈ S, if d ∣ u.1 ∧ d ∣ u.2 then (μ d : ℝ) else 0 := by
      apply sum_congr rfl; intro u hu
      exact sum_indicator N u.1 u.2 (mem_product.mp hu).1 (mem_product.mp hu).2
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have he : B.filter (fun u ↦ d ∣ u.1 ∧ d ∣ u.2) =
          (S.filter (d ∣ ·)) ×ˢ (S.filter (d ∣ ·)) := by ext u; simp [B, and_assoc, and_left_comm]
      rw [he, card_product, Nat.Ioc_filter_dvd_card_eq_div]; push_cast; ring

private lemma moebius_sum_at_two : ∑' n : ℕ, (μ n : ℝ) / (n : ℝ)^2 = 6 / Real.pi^2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have H := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at H
  have hh := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have ht : LSeries (fun n ↦ (μ n : ℂ)) 2 = ((6 / Real.pi^2 : ℝ) : ℂ) := by
    push_cast; apply (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mpr
    linear_combination 6 * H
  rw [ht] at hh
  have hr := Complex.hasSum_re hh
  apply HasSum.tsum_eq
  refine hr.congr_fun (fun n ↦ ?_)
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [LSeries.term, hn, ite_false]
    rw [show (n : ℂ) ^ (2 : ℂ) = ((n : ℝ) ^ 2 : ℂ) by norm_cast]
    norm_cast

/-- **Density of visible points in a square.** The proportion of ordered coprime pairs in
$\{1,\ldots,N\}^2$ tends to $6/\pi^2$ as $N$ tends to infinity.

Source: J. McKernan, UCSD Math 104B, Winter 2018, lecture 17, Theorem 17.3, pp. 1–2,
<https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Winter/104B/l_17.pdf>; the positive-square version is derived here. -/
public theorem tendsto_visibleSquareCount :
    Tendsto (fun N : ℕ ↦ (visibleSquareCount N : ℝ) / (N : ℝ)^2) atTop (𝓝 (6 / Real.pi^2)) := by
  let f (N d : ℕ) := (μ d : ℝ) * (((N/d : ℕ) : ℝ) / N)^2
  have hlim (d : ℕ) : Tendsto (fun N ↦ f N d) atTop (𝓝 ((μ d : ℝ)/(d : ℝ)^2)) := by
    have h := (tendsto_nat_floor_mul_div_atTop (a := (d : ℝ)⁻¹) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' : Tendsto (fun N : ℕ ↦ ((N/d : ℕ) : ℝ)/N) atTop (𝓝 (d : ℝ)⁻¹) := by
      simpa only [Function.comp_def, mul_comm (d : ℝ)⁻¹, ← div_eq_mul_inv,
        Nat.floor_div_eq_div] using h
    simpa only [f, inv_pow, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (μ d : ℝ))).mul (h'.pow 2)
  have hb : ∀ᶠ N : ℕ in atTop, ∀ d, ‖f N d‖ ≤ 1/(d : ℝ)^2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN d
    by_cases hd : d = 0
    · simp [f,hd]
    have hp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hP : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hq : ((N/d : ℕ) : ℝ)/N ≤ 1/d := by
      rw [div_le_div_iff₀ hP hp]; simpa only [one_mul, ← Nat.cast_mul] using
        (show ((N/d : ℕ) : ℝ)*d ≤ N by exact_mod_cast Nat.div_mul_le_self N d)
    have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (((N/d : ℕ) : ℝ)/N))]
    calc _ ≤ 1 * (((N/d : ℕ) : ℝ)/N)^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
         _ ≤ _ := by
           rw [one_mul, show 1/(d : ℝ)^2 = (1/(d : ℝ))^2 by ring]
           exact pow_le_pow_left₀ (by positivity) hq 2
  have H := tendsto_tsum_of_dominated_convergence (f := f) (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2)) hlim hb
  rw [moebius_sum_at_two] at H
  apply H.congr; intro N
  change ∑' d, f N d = _
  rw [tsum_eq_sum (s := Ioc 0 N) (fun d hd ↦ ?_), visibleSquareCount_eq_sum, sum_div]
  · apply sum_congr rfl; intro d _; dsimp [f]; ring
  · by_cases H : d = 0
    · simp [f,H]
    · have : N < d := by simpa [mem_Ioc, Nat.pos_of_ne_zero H] using hd
      simp [f,Nat.div_eq_of_lt this]

end MathlibExt.NumberTheory
