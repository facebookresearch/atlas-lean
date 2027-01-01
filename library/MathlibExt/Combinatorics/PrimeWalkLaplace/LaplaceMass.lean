/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplacePeriodicTail
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Mass in a fixed unit progression

The simple pole for the von Mangoldt function in a unit residue class gives the limit of
the zeroth moment. Higher differences have limiting constants given by factorial ratios.
-/

open Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

/-- The common step `X⁻¹⁶` used in the finite differences. -/
@[expose] public def step (X : ℝ) := (X ^ 16)⁻¹

/-- The mass at `n` of order `j` and scale `X` is the von Mangoldt function times
`h (1 - n^(-h))^j / n^(1+h)`, where `h = step X`. -/
@[expose] public def mass (X : ℝ) (j n : ℕ) : ℝ :=
  step X * weight (1 + step X) (step X) j n * ArithmeticFunction.vonMangoldt n

/-- The step tends to zero through positive values as the scale tends to infinity. -/
public lemma tendsto_step : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by decide : 16 ≠ 0))

/-- At a positive scale the step is positive. -/
public lemma step_pos {X : ℝ} (hx : 0 < X) : 0 < step X := by unfold step; positivity

/-- Every mass at positive scale is nonnegative. -/
public lemma mass_nonneg {X : ℝ} (hx : 0 < X) (j n : ℕ) : 0 ≤ mass X j n :=
  mul_nonneg (mul_nonneg (step_pos hx).le (weight_bounds _ (step_pos hx).le _ _).1)
    vonMangoldt_nonneg

/-- For every positive scale and natural order the mass is summable. -/
public lemma summable_mass {X : ℝ} (hx : 0 < X) (j : ℕ) : Summable (mass X j) := by
  have hh := step_pos hx
  have hs := lt_add_of_pos_right (1 : ℝ) hh
  have hf : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ↑(1 + step X) :=
    LSeriesSummable_vonMangoldt hs
  rw [← Complex.summable_ofReal]
  simpa only [mass, Complex.ofReal_mul, mul_assoc] using
    (summable_weight (zero_lt_one.trans hs) hh.le j hf).mul_left (step X : ℂ)

private def ratio (r j : ℕ) : ℝ :=
  (r.factorial : ℝ) * j.factorial / (r + j + 1).factorial

private lemma ratio_succ (r j : ℕ) :
    ratio r j - ratio (r + 1) j = ratio r (j + 1) := by
  unfold ratio
  rw [show r + 1 + j = r + j + 1 by omega, ← Nat.add_assoc r j 1, Nat.factorial_succ (r + j + 1),
    Nat.factorial_succ r, Nat.factorial_succ j]
  push_cast
  have h : (0 : ℝ) < (r + j + 1).factorial := by positivity
  field_simp
  ring

variable {q : ℕ} [NeZero q] {a : ZMod q}

private lemma limit_base (ha : IsUnit a) (r : ℕ) :
    Tendsto (fun h : ℝ => (h : ℂ) *
      moment (fun n => (residueClass a n : ℂ)) (1 + (r + 1 : ℝ) * h) h 0)
      (𝓝[>] 0) (𝓝 ((ratio r 0 : ℂ) / q.totient)) := by
  have ht : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  have ht' : Tendsto (fun h : ℝ => (↑(1 + (r + 1 : ℝ) * h) : ℂ)) (𝓝[>] 0)
      (𝓝[{s : ℂ | 1 ≤ s.re}] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (ht.const_mul (r + 1 : ℂ)).const_add 1
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Set.mem_Ioi] at hh
      exact (lt_add_of_pos_right _ (by positivity : 0 < (r + 1 : ℝ) * h)).le
  have hh := ht.mul (((continuousOn_LFunctionResidueClassAux a) 1
    (show (1 : ℂ) ∈ {s : ℂ | 1 ≤ s.re} by simp)).tendsto.comp ht')
  rw [zero_mul] at hh
  have hlim := hh.add_const ((ratio r 0 : ℂ) / q.totient)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  rw [Set.mem_Ioi] at hp
  have hs := lt_add_of_pos_right (1 : ℝ) (by positivity : 0 < (r + 1 : ℝ) * h)
  rw [Function.comp_apply, eqOn_LFunctionResidueClassAux ha (x := _) (show
    (↑(1 + (r + 1 : ℝ) * h) : ℂ) ∈ {s : ℂ | 1 < s.re} from hs),
    moment_zero (zero_lt_one.trans hs)]
  have hr : ratio r 0 = 1 / (r + 1 : ℝ) := by
    simp only [ratio, Nat.add_zero, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hr]
  push_cast
  rw [add_sub_cancel_left]
  field_simp
  ring

private lemma limit_moment (ha : IsUnit a) (j r : ℕ) :
    Tendsto (fun h : ℝ => (h : ℂ) *
      moment (fun n => (residueClass a n : ℂ)) (1 + (r + 1 : ℝ) * h) h j)
      (𝓝[>] 0) (𝓝 ((ratio r j : ℂ) / q.totient)) := by
  induction j generalizing r with
  | zero => exact limit_base ha r
  | succ j ih =>
    have he := (ih r).sub (ih (r + 1))
    rw [← sub_div, ← Complex.ofReal_sub, ratio_succ] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with h hp
    rw [Set.mem_Ioi] at hp
    have hs := lt_add_of_pos_right (1 : ℝ) (by positivity : 0 < (r + 1 : ℝ) * h)
    have hf : LSeriesSummable (fun n => (residueClass a n : ℂ)) ↑(1 + (r + 1 : ℝ) * h) := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      apply (abscissaOfAbsConv_residueClass_le_one a).trans_lt
      rw [Complex.ofReal_re]
      exact_mod_cast hs
    rw [moment_succ (zero_lt_one.trans hs) hp.le j hf, mul_sub, Nat.cast_add_one]
    ring_nf

/-- For a fixed unit `a` modulo a positive `q`, the total mass of order `j` on its
residue class tends to `1 / ((j+1) φ(q))` as the scale tends to infinity. -/
public theorem tendsto_mass_class (ha : IsUnit a) (j : ℕ) :
    Tendsto (fun X => ∑' n : ℕ, if (n : ZMod q) = a then mass X j n else 0) atTop
      (𝓝 (1 / (j + 1 : ℝ) / q.totient)) := by
  have he := (limit_moment ha j 0).comp tendsto_step
  have hr : ratio 0 j = 1 / (j + 1 : ℝ) := by
    simp only [ratio, Nat.zero_add, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  rw [← tendsto_ofReal_iff]
  rw [hr] at he
  rw [Complex.ofReal_div _ (q.totient : ℝ), Complex.ofReal_natCast]
  apply he.congr
  intro X
  simp only [Function.comp_apply, Nat.cast_zero, zero_add, one_mul, moment, ← tsum_mul_left,
    Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : (n : ZMod q) = a <;> simp [residueClass, mass, mul_assoc, hn]


/-- At each fixed natural order the total mass tends to `1 / (j+1)`. -/
public lemma tendsto_mass (j : ℕ) :
    Tendsto (fun X => ∑' n, mass X j n) atTop (𝓝 (1 / (j + 1 : ℝ))) := by
  simpa [Subsingleton.elim (α := ZMod 1) _ 1] using
    tendsto_mass_class (q := 1) isUnit_one j

/-- The von Mangoldt mass of positive scale at any index is at most `h Λ(n)/n`,
where `h = step X`. -/
public lemma mass_le {X : ℝ} (hx : 0 < X) (j n : ℕ) :
    mass X j n ≤ step X * (ArithmeticFunction.vonMangoldt n / n) := by
  have hh := step_pos hx
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mass]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he : (n : ℝ) ≤ (n : ℝ) ^ (1 + step X) := by
    exact (Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))
  rw [mass, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  refine (mul_le_mul_of_nonneg_right (weight_bounds _ hh.le _ _).2 vonMangoldt_nonneg).trans ?_
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) he

open Real in
private lemma small_mass {X : ℝ} (hx : 2 ≤ X) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ exp X) :
    ∑ n ∈ S, mass X j n ≤ step X * X * (1 + 2 * X) := by
  let N := ⌊exp X⌋₊ + 1
  have hp : 0 < X := by linarith
  have hh := step_pos hp
  have hN : Real.log N ≤ 2 * X := by
    have ho : (N : ℝ) ≤ exp X + 1 := by
      simpa [N] using add_le_add_left (Nat.floor_le (exp_pos X).le) (1 : ℝ)
    have h1 : 2 ≤ exp X := by linarith [add_one_le_exp X]
    rw [← log_exp (2 * X)]
    apply log_le_log (by unfold N; positivity)
    rw [two_mul, exp_add]
    nlinarith
  have ht : S ⊆ range N :=
    fun n hn => mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (hS n hn)))
  calc
    _ ≤ ∑ n ∈ S, step X * X * (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      refine (mass_le hp j n).trans ?_
      rw [mul_assoc, ← div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (vonMangoldt_le_log.trans ?_) (by positivity)) hh.le
      rcases eq_or_ne n 0 with rfl | h
      · simpa using hp.le
      exact (log_le_log (by positivity) (hS n hn)).trans (log_exp X).le
    _ ≤ ∑ n ∈ range N, step X * X * (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_inv_range_le N).trans (by linarith)) (by positivity)

/-- For large real `X`, the mass at any natural order on any finite set containing no
prime greater than `exp X` is at most `1 / X`. This includes arbitrary nonprime indices,
by `ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div` at modulus one. -/
public theorem exceptional_mass :
    ∀ᶠ X : ℝ in atTop, ∀ (j : ℕ) (S : Finset ℕ), (∀ n ∈ S, n.Prime → (n : ℝ) ≤ Real.exp X) →
      ∑ n ∈ S, mass X j n ≤ X⁻¹ := by
  let f (n : ℕ) := (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ)
  have hf : Summable f := by
    simpa [f, residueClass, Subsingleton.elim (α := ZMod 1) _ 1] using
      summable_residueClass_non_primes_div (1 : ZMod 1)
  have hf0 (n : ℕ) : 0 ≤ f n := by
    unfold f
    split_ifs <;> exact div_nonneg (by first | exact vonMangoldt_nonneg | exact le_rfl)
      (by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (∑' n, f n)] with X hx hX
  intro j S hS
  have hp : 0 < X := by linarith
  have hh := step_pos hp
  rw [← sum_filter_add_sum_filter_not S Nat.Prime]
  refine (add_le_add (small_mass (by linarith : 2 ≤ X) j _ fun n hn =>
    hS n (mem_filter.mp hn).1 (mem_filter.mp hn).2) ?_).trans
    (b := step X * X * (1 + 2 * X) + step X * X) ?_
  · calc
      _ ≤ ∑ n ∈ S with ¬n.Prime, step X * f n := by
        apply sum_le_sum
        intro n hn
        simpa [f, (mem_filter.mp hn).2] using mass_le hp j n
      _ ≤ step X * X := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((hf.sum_le_tsum _ fun n _ => hf0 n).trans hX) hh.le
  · unfold step
    rw [mul_assoc, ← mul_add]
    apply (inv_mul_le_iff₀ (by positivity : 0 < X ^ 16)).mpr
    rw [pow_succ X 15, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    have h : X ^ 3 ≤ X ^ 15 := pow_le_pow_right₀ (by linarith) (by decide)
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg X)]) h

end

end MathlibExt.Combinatorics.PrimeWalk
