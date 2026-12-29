/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Reciprocal phases on short packets

Patch a positive reciprocal near zero before applying the second derivative test.
On any interval of natural numbers in `[Z / 2, Z R²]`, the sum of the characters
`𝐞 (C / t)` has norm at most `Z / R` when `Z² / 4 ≤ C ≤ R² Z²`, `R ≥ 42`,
and `Z ≥ R^16`. For natural numbers `D ≤ d < e ≤ 2D` with separation and frequency
in `[1,R]`, this applies on `X < d t ≤ X R²` if `R ≥ 42`, `X ≥ R^34`
and `0 < D ≤ R √X`.
No lower bound on the packet length is needed, allowing a shorter
final packet.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Real Filter Topology Finset
open scoped FourierTransform

/-- For integers `0 < a < b` and real `C > 0`, the sum of `exp(2πi C / n)` over integers in `[a,b]`
has norm at most `(C / a² + 2) (4 / √(2 C / b³) + 3)` by the second derivative test
`MetaMathlibExt.norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two`. -/
theorem reciprocal_bound {a b : ℤ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (C : ℝ) (hc : 0 < C) :
    ‖∑ n ∈ Icc a b, Complex.exp (2 * Real.pi * Complex.I * ((C / (n : ℝ) : ℝ) : ℂ))‖ ≤
      (C / (a : ℝ) ^ 2 + 2) * (4 / Real.sqrt (2 * C / (b : ℝ) ^ 3) + 3) := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb := ha.trans hab'
  let bump : ContDiffBump ((b : ℝ)) :=
    ⟨b - a / 2, b - a / 4, by linarith, by linarith⟩
  let f : ℝ → ℝ := fun t => bump t * (C / t)
  have hf : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases h : t = 0
    · subst t
      have he : f =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show 0 < (a : ℝ) / 4 by positivity)] with x hx
        have h0 : bump x = 0 := by
          by_contra hn
          have hm : x ∈ Function.support bump := hn
          rw [bump.support_eq,Metric.mem_ball, Real.dist_eq] at hm
          change |x - (b : ℝ)| < (b : ℝ) - a / 4 at hm
          linarith [(abs_lt.mp hm).1]
        simp [f, h0]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact bump.contDiffAt.mul (contDiffAt_const.div contDiffAt_id h)
  have he (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : f =ᶠ[𝓝 x] fun t => C / t := by
    have hm : x ∈ Metric.ball (b : ℝ) bump.rIn := by
      rw [Metric.mem_ball, Real.dist_eq]
      change |x - (b : ℝ)| < (b : ℝ) - a / 2
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    filter_upwards [Metric.isOpen_ball.mem_nhds hm] with t ht
    simp [f, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)]
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) :
      deriv f =ᶠ[𝓝 x] fun y => -C / y ^ 2 := by
    filter_upwards [(he x hx).eventuallyEq_nhds, lt_mem_nhds (ha.trans_le hx.1)] with y hy hy0
    rw [hy.deriv_eq]
    simp
  have h₂ (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : deriv (deriv f) x = 2 * C / x ^ 3 := by
    rw [(h₁ x hx).deriv_eq]
    have hx0 := ha.trans_le hx.1
    change deriv ((fun _ : ℝ => -C) / (fun y : ℝ => y^2)) x = _
    rw [((hasDerivAt_const x (-C)).div (hasDerivAt_pow 2 x) (by positivity)).deriv]
    norm_num
    field_simp
  have hr : 0 < 2 * C / (b : ℝ) ^ 3 := by positivity
  have hr' (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) : 2 * C / (b : ℝ) ^ 3 ≤ deriv (deriv f) x := by
    rw [h₂ x hx]
    have := ha.trans_le hx.1
    gcongr
    exact hx.2
  have s := MetaMathlibExt.norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hab hf hr (.inl hr')
  have esum : ∑ n ∈ Icc a b, Complex.exp (2 * Real.pi * Complex.I * ((C / (n : ℝ) : ℝ) : ℂ)) =
      ∑ n ∈ Icc a b, Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ)) := by
    apply sum_congr rfl
    intro z hz
    rw [(he z (by rw [Set.mem_Icc]; exact_mod_cast mem_Icc.mp hz)).eq_of_nhds]
  rw [esum]
  refine s.trans ?_
  rw [(h₁ b (Set.right_mem_Icc.mpr hab'.le)).eq_of_nhds,
    (h₁ a (Set.left_mem_Icc.mpr hab'.le)).eq_of_nhds]
  have hle : C / (b : ℝ) ^ 2 ≤ C / (a : ℝ) ^ 2 := by gcongr
  have h0 : 0 ≤ C / (b : ℝ) ^ 2 := by positivity
  have hbd : |-C / (b : ℝ) ^ 2 - -C / (a : ℝ) ^ 2| ≤ C / (a : ℝ) ^ 2 := by
    rw [neg_div, neg_div, abs_le]
    constructor <;> linarith
  gcongr

private lemma reciprocal_scale {a b C Z R : ℝ} (hR : 42 ≤ R) (hZ : R ^ 16 ≤ Z)
    (ha : Z ≤ 2 * a) (hb : b ≤ Z * R ^ 2) (hb₀ : 0 < b)
    (hc : Z ^ 2 ≤ 4 * C) (hc' : C ≤ R ^ 2 * Z ^ 2) :
    (C / a ^ 2 + 2) * (4 / √(2 * C / b ^ 3) + 3) ≤ Z / R := by
  have hr : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have ha₀ : 0 < a := by linarith
  have hC : 0 < C := by nlinarith
  have h1 : C / a ^ 2 + 2 ≤ 6 * R ^ 2 := by
    have h : C / a ^ 2 ≤ 4 * R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc
        C ≤ R ^ 2 * Z ^ 2 := hc'
        _ ≤ R ^ 2 * (2 * a) ^ 2 := by gcongr
        _ = _ := by ring
    nlinarith
  have hsq : R ^ 4 / Z ≤ √(2 * C / b ^ 3) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (R ^ 4) ^ 2 * (Z * R ^ 2) ^ 3 := by gcongr
      _ = (2 * R ^ 14) * (Z ^ 3 / 2) := by ring
      _ ≤ Z * (Z ^ 3 / 2) := by
        gcongr
        calc
          _ ≤ R ^ 2 * R ^ 14 := by gcongr; nlinarith
          _ = R ^ 16 := by ring
          _ ≤ Z := hZ
      _ = 2 * (Z ^ 2 / 4) * Z ^ 2 := by ring
      _ ≤ 2 * C * Z ^ 2 := by gcongr; linarith
  have h2 : 4 / √(2 * C / b ^ 3) + 3 ≤ 7 * (Z / R ^ 4) := by
    have h : 1 ≤ Z / R ^ 4 := (one_le_div (by positivity)).2
      ((pow_le_pow_right₀ hr (by decide : 4 ≤ 16)).trans hZ)
    calc
      _ ≤ 4 / (R ^ 4 / Z) + 3 := by gcongr
      _ = 4 * (Z / R ^ 4) + 3 := by field_simp
      _ ≤ _ := by linarith
  calc
    _ ≤ 6 * R ^ 2 * (7 * (Z / R ^ 4)) := by gcongr
    _ = 42 * (Z / R ^ 2) := by field_simp; norm_num
    _ ≤ R * (Z / R ^ 2) := by gcongr
    _ = Z / R := by field_simp

/-- A positive reciprocal phase on any interval of natural numbers between
`Z / 2` and `Z R²`. If `42 ≤ R`, `R^16 ≤ Z`, and `Z² / 4 ≤ C ≤ R² Z²`,
the norm of the sum is at most `Z / R`, including empty and singleton intervals. -/
theorem reciprocal_interval {s : Finset ℕ} (hs : Set.OrdConnected (s : Set ℕ))
    {C Z R : ℝ} (hR : 42 ≤ R) (hZ : R ^ 16 ≤ Z)
    (ht : ∀ t ∈ s, Z ≤ 2 * (t : ℝ) ∧ (t : ℝ) ≤ Z * R ^ 2)
    (hc : Z ^ 2 ≤ 4 * C) (hc' : C ≤ R ^ 2 * Z ^ 2) :
    ‖∑ t ∈ s, (𝐞 (C / t) : ℂ)‖ ≤ Z / R := by
  have hr : 0 < R := by linarith
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hC : 0 < C := by nlinarith
  obtain h | h := s.eq_empty_or_nonempty
  · rw [h, sum_empty, norm_zero]
    positivity
  let a := s.min' h
  let b := s.max' h
  have ha := s.min'_mem h
  have hb := s.max'_mem h
  have he : s = Icc a b := by
    ext t
    rw [mem_Icc]
    exact ⟨fun h' => ⟨s.min'_le _ h', s.le_max' _ h'⟩, fun h' => hs.out ha hb h'⟩
  have ha' : Z ≤ 2 * (a : ℝ) := (ht _ ha).1
  have hb' : (b : ℝ) ≤ Z * R ^ 2 := (ht _ hb).2
  have ha₀ : 0 < (a : ℝ) := by linarith
  rw [he]
  rcases (show a ≤ b from s.min'_le _ hb).eq_or_lt with hab | hab
  · rw [hab, Icc_self, sum_singleton, Circle.norm_coe]
    exact (one_le_div hr).mpr ((le_self_pow₀ (by linarith) (by decide : (16 : ℕ) ≠ 0)).trans hZ)
  have hb₀ : 0 < (b : ℝ) := ha₀.trans (by exact_mod_cast hab)
  have hbnd := reciprocal_bound (a := (a : ℤ)) (b := (b : ℤ))
    (by exact_mod_cast ha₀) (by exact_mod_cast hab) C hC
  have eq : ∑ t ∈ Icc a b, (𝐞 (C / t) : ℂ) =
      ∑ t ∈ Icc (a : ℤ) (b : ℤ), Complex.exp (2 * π * Complex.I * ((C / (t : ℝ) : ℝ) : ℂ)) := by
    refine sum_bij' (fun t _ => (t : ℤ)) (fun t _ => t.toNat)
      (by simp only [mem_Icc]; intros; omega) (by simp only [mem_Icc]; intros; omega)
      (by intros; simp) (by simp only [mem_Icc]; intros; omega) ?_
    intro t _
    rw [fourierChar_apply]
    push_cast
    ring_nf
  rw [eq]
  refine hbnd.trans ?_
  rw [Int.cast_natCast, Int.cast_natCast]
  exact reciprocal_scale hR hZ ha' hb' hb₀ hc hc'


/-- At the upper endpoint `D = R √X` and below, the complementary scale
`X / D` is at least `R^16` when `D > 0`, `R ≥ 1`, and `X ≥ R^34`. -/
theorem complementary_scale {R D X : ℝ} (hr : 1 ≤ R) (hx : R ^ 34 ≤ X)
    (hd : 0 < D) (hD : D ≤ R * √X) : R ^ 16 ≤ X / D := by
  have h₀ : 0 ≤ R := by linarith
  have hx₀ : 0 ≤ X := le_trans (by positivity) hx
  have hs : R ^ 17 ≤ √X := le_sqrt_of_sq_le (by rw [← pow_mul]; exact hx)
  rw [le_div_iff₀ hd]
  calc
    _ ≤ R ^ 16 * (R * √X) := by gcongr
    _ = R ^ 17 * √X := by ring
    _ ≤ √X * √X := by gcongr
    _ = X := Real.mul_self_sqrt hx₀

/-- Let `s` be a finite interval of natural numbers with `X < d t ≤ X R²` for every `t ∈ s`.
Suppose `R ≥ 42`, `X ≥ R^34`, `0 < D ≤ R √X`, `1 ≤ h ≤ R` and the natural factors satisfy
`D ≤ d < e ≤ 2D` and `e - d ≤ R`. The sum over `s` of the character at `h X² / (d t)` times
the conjugate character at `h X² / (e t)` has norm at most `X / D / R`. -/
theorem packet_correlation {s : Finset ℕ} (hs : Set.OrdConnected (s : Set ℕ))
    {X R D h : ℝ} (hr : 42 ≤ R) (hx : R ^ 34 ≤ X) (hd : 0 < D)
    (hD : D ≤ R * √X) (hh : 1 ≤ h) (hh' : h ≤ R)
    {d e : ℕ} (hd₁ : D ≤ d) (he₂ : (e : ℝ) ≤ 2 * D)
    (hde : d < e) (hg : (e : ℝ) - d ≤ R)
    (ht : ∀ t ∈ s, X < (d : ℝ) * t ∧ (d : ℝ) * t ≤ X * R ^ 2) :
    ‖∑ t ∈ s, (𝐞 (h * X ^ 2 / (d * (t : ℝ))) : ℂ) *
        star (𝐞 (h * X ^ 2 / (e * (t : ℝ))) : ℂ)‖ ≤ X / D / R := by
  have hr₀ : 0 < R := by linarith
  have hx₀ : 0 < X := lt_of_lt_of_le (by positivity) hx
  have h₁ : 1 ≤ (e : ℝ) - d := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hde
  have hd₀ : 0 < (d : ℝ) := hd.trans_le hd₁
  have he₀ : 0 < (e : ℝ) := by linarith
  let C := h * X ^ 2 * (e - (d : ℝ)) / (d * (e : ℝ))
  have hC : (X / D) ^ 2 ≤ 4 * C := by
    calc
      _ = 4 * (1 * X ^ 2 * 1 / ((2 * D) * (2 * D))) := by field_simp; norm_num
      _ ≤ 4 * C := by unfold C; gcongr; linarith
  have hC' : C ≤ R ^ 2 * (X / D) ^ 2 := by
    calc
      _ ≤ R * X ^ 2 * R / (D * D) := by unfold C; gcongr; linarith
      _ = _ := by ring
  have hZ := complementary_scale (by linarith) hx hd hD
  have hts (t : ℕ) (hmem : t ∈ s) :
      X / D ≤ 2 * t ∧ (t : ℝ) ≤ X / D * R ^ 2 := by
    obtain ⟨ht₁, ht₂⟩ := ht t hmem
    constructor
    · rw [div_le_iff₀ hd, mul_comm (2 * _), ← mul_assoc, mul_comm D]
      exact ht₁.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
    exact (mul_le_mul_of_nonneg_right hd₁ (by positivity)).trans ht₂
  refine le_trans (le_of_eq (congrArg norm ?_)) (reciprocal_interval hs hr hZ hts hC hC')
  refine sum_congr rfl fun t hmem => ?_
  have ht₀ : 0 < (t : ℝ) := by
    have := (ht t hmem).1
    exact pos_of_mul_pos_right (hx₀.trans this) hd₀.le
  rw [Circle.star_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 2
  unfold C
  field_simp
  exact (sub_eq_add_neg _ _).symm

end MathlibExt.NumberTheory.QuotientPrimeStrip
