/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.CharacterDisk
public import MathlibExt.NumberTheory.PrimeCounting.Uniform.RealExceptionalZero
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# A uniform zero-free region for Dirichlet L-functions

Apply the weighted logarithmic derivative inequality on disks at heights zero,
$t$ and $2t$. In the quadratic case, a nonreal zero of small height and its
conjugate both contribute. Only real quadratic zeros require the power gap.
-/

open Complex Metric
open scoped ComplexConjugate
noncomputable section

namespace DirichletCharacter

variable {q : ℕ} [NeZero q] {M d t : ℝ}

private def point (d t : ℝ) : ℂ := ↑(1 + d) + t * I

private lemma point_re (d t : ℝ) : (point d t).re = 1 + d := by simp [point]

private lemma point_mem (hd : 0 < d) (hu : d ≤ 1 / 100) (t : ℝ) :
    point d t ∈ closedBall (17 / 16 + t * I) (1 / 12) := by
  rw [mem_closedBall, dist_eq, point, add_sub_add_right_eq_sub]
  norm_cast
  rw [← ofReal_ofNat, ← ofReal_ofNat, ← ofReal_div, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

private lemma zero_left (χ : DirichletCharacter ℂ q) (hd : 0 < d) (t : ℝ)
    (z : ℂ) (_ : z ∈ closedBall (17 / 16 + t * I) (1 / 6))
    (hz : χ.regularL z = 0) : z.re < (point d t).re := by
  have h : z.re < 1 := lt_of_not_ge fun e ↦ χ.regularL_ne_zero_of_one_le_re e hz
  rw [point_re]
  linarith

private lemma bound_at_point (χ : DirichletCharacter ℂ q)
    (h : DiskBound χ.regularL (17 / 16 + t * I) M)
    (hd : 0 < d) (hu : d ≤ 1 / 100) :
    -(logDeriv χ.LFunction (point d t)).re ≤ 144 * (M + 1) + d / (d^2 + t^2) := by
  have hb := h.neg_re_logDeriv_le (point_mem hd hu t) (zero_left χ hd t)
  by_cases hc : χ = 1
  · subst χ
    have hs : 1 < (point d t).re := by rw [point_re]; linarith
    have hn : point d t ≠ 1 := by intro e; rw [e, one_re] at hs; linarith
    rw [regularL_one, logDeriv_regularL_one hn
      (LFunction_ne_zero_of_one_le_re _ (.inr hn) hs.le), add_re] at hb
    have he : ((point d t - 1)⁻¹).re = d / (d^2 + t^2) := by
      rw [inv_re, normSq_apply]
      simp [point, sq]
    rw [he, LFunctionTrivChar] at hb
    linarith
  · rw [regularL_of_ne_one hc] at hb
    exact hb.trans (le_add_of_nonneg_right (by positivity))

private lemma at_twice_height (χ : DirichletCharacter ℂ q)
    (h : DiskBound (χ ^ 2 : DirichletCharacter ℂ q).regularL (17 / 16 + (2 * t : ℝ) * I) M)
    (hd : 0 < d) (hu : d ≤ 1 / 100) (hc : χ ^ 2 ≠ 1 ∨ d ≤ |t|) :
    -(logDeriv (χ ^ 2 : DirichletCharacter ℂ q).LFunction (point d (2 * t))).re ≤
      144 * (M + 1) + 1 / (5 * d) := by
  rcases hc with hc | ht
  · have hb := h.neg_re_logDeriv_le (point_mem hd hu _) (zero_left _ hd _)
    rw [regularL_of_ne_one hc] at hb
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  · refine (bound_at_point _ h hd hu).trans (add_le_add le_rfl ?_)
    have hsq : d^2 ≤ t^2 := by simpa using pow_le_pow_left₀ hd.le ht 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma close_zero {ρ : ℂ} (hd : 0 < d) (hu : d ≤ 1 / 100)
    (hl : 1 - d / 100 ≤ ρ.re) (hr : ρ.re < 1) :
    ρ ∈ closedBall (17 / 16 + ρ.im * I) (1 / 6) ∧
    100 / 101 / d ≤ ((point d ρ.im - ρ)⁻¹).re := by
  have hpos : 0 < 1 + d - ρ.re := by linarith
  constructor
  · rw [mem_closedBall, dist_eq]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [abs_of_neg (by linarith : ρ.re - 17 / 16 < 0)]
    linarith
  · have he : point d ρ.im - ρ = ↑(1 + d - ρ.re) := by apply Complex.ext <;> simp [point]
    rw [he, ← ofReal_inv, ofReal_re, ← one_div, div_le_div_iff₀ hd hpos]
    linarith

private lemma conjugate_zero {ρ : ℂ} (hd : 0 < d) (hu : d ≤ 1 / 100)
    (hl : 1 - d / 100 ≤ ρ.re) (hr : ρ.re < 1) (ht : |ρ.im| < d) :
    conj ρ ∈ closedBall (17 / 16 + ρ.im * I) (1 / 6) ∧
    1 / (6 * d) ≤ ((point d ρ.im - conj ρ)⁻¹).re := by
  constructor
  · rw [mem_closedBall, dist_eq]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    norm_num
    rw [abs_of_neg (by linarith : ρ.re - 17 / 16 < 0)]
    have him := abs_lt.mp ht
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith
  · let a := 1 + d - ρ.re
    have ha : d ≤ a := by unfold a; linarith
    have hb : a ≤ 101/100*d := by unfold a; linarith
    have hp := hd.trans_le ha
    have hsq : ρ.im ^ 2 ≤ d ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht.le 2
    rw [inv_re, normSq_apply, show (point d ρ.im - conj ρ).re = a by simp [point, a],
      show (point d ρ.im - conj ρ).im = 2 * ρ.im by simp [point]; ring]
    rw [← sq a, ← sq (2 * ρ.im)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hp.le hb 2, mul_le_mul_of_nonneg_left ha hd.le]

private lemma only_real {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hc : χ ≠ 1) (hz : χ.LFunction ρ = 0)
    (h₀ : DiskBound (regularL (1 : DirichletCharacter ℂ 1)) (17 / 16 + ↑(0 : ℝ) * I) M)
    (h₁ : DiskBound χ.regularL (17 / 16 + ρ.im * I) M)
    (h₂ : DiskBound (χ ^ 2 : DirichletCharacter ℂ q).regularL
      (17 / 16 + ↑(2 * ρ.im) * I) M)
    (hd : 0 < d) (hu : d ≤ 1 / 100) (he : 8 * (144 * (M + 1)) * d ≤ 1 / 10)
    (hl : 1 - d / 100 ≤ ρ.re) : χ ^ 2 = 1 ∧ ρ.im = 0 := by
  have hr : ρ.re < 1 :=
    lt_of_not_ge fun h ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hc) h hz
  have hζ := bound_at_point _ h₀ hd hu
  rw [LFunction_modOne_eq, show point d 0 = ↑(1 + d) by simp [point],
    show d / (d^2 + (0 : ℝ)^2) = 1 / d by field_simp; ring] at hζ
  have h := logDeriv_three_four_one χ (show 1 < 1 + d by linarith) ρ.im
  rw [show (2 : ℂ) * ρ.im = ↑(2 * ρ.im) by push_cast; rfl] at h
  change 0 ≤ 3 * (-(logDeriv riemannZeta ↑(1 + d)).re) +
    4 * (-(logDeriv χ.LFunction (point d ρ.im)).re) +
    (-(logDeriv (χ ^ 2 : DirichletCharacter ℂ q).LFunction (point d (2 * ρ.im))).re) at h
  obtain ⟨hρ, hterm⟩ := close_zero hd hu hl hr
  have hz' : χ.regularL ρ = 0 := by rw [regularL_of_ne_one hc, hz]
  have he' : 8 * (144 * (M + 1)) ≤ 1 / 10 / d := (le_div_iff₀ hd).mpr he
  have hd' := one_div_pos.mpr hd
  have hsmall : χ ^ 2 = 1 ∧ |ρ.im| < d := by
    by_contra! hn
    have hχ := h₁.neg_re_logDeriv_le_of_zero (point_mem hd hu _) (zero_left χ hd _) hρ hz'
    rw [regularL_of_ne_one hc] at hχ
    have hχ₂ := at_twice_height χ h₂ hd hu (or_iff_not_imp_left.mpr (by simpa using hn))
    rw [show 1 / (5 * d) = 1/5 * (1/d) by ring] at hχ₂
    rw [show 100/101/d = 100/101 * (1/d) by ring] at hterm
    rw [show 1/10/d = 1/10 * (1/d) by ring] at he'
    linarith
  refine ⟨hsmall.1, ?_⟩
  by_contra ht
  obtain ⟨hτ, hpair⟩ := conjugate_zero hd hu hl hr hsmall.2
  have hzc : χ.regularL (conj ρ) = 0 := by
    rw [regularL_of_ne_one hc, LFunction_conj_of_sq_eq_one hc hsmall.1 (by linarith), hz,
      map_zero]
  have hχ := h₁.neg_re_logDeriv_le_of_two_zeros (point_mem hd hu _) (zero_left χ hd _)
    hρ hz' hτ hzc (mt conj_eq_iff_im.mp ht)
  rw [regularL_of_ne_one hc] at hχ
  have hχ₂ := bound_at_point _ h₂ hd hu
  have hp : d / (d^2 + (2 * ρ.im)^2) ≤ 1/d := by
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith [sq_nonneg (2 * ρ.im)]
  rw [show 1 / (6 * d) = 1/6 * (1/d) by ring] at hpair
  rw [show 100/101/d = 100/101 * (1/d) by ring] at hterm
  rw [show 1/10/d = 1/10 * (1/d) by ring] at he'
  linarith

open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted

private lemma principal {y a c : ℝ} (hc : 0 < c) (ha : 0 < a) (hac : a ≤ c / 10)
    (hζ : ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (2 + |s.im|) < s.re → riemannZeta s ≠ 0)
    (hy : 1 ≤ y) {s : ℂ} (ht : |s.im| ≤ 2 * Real.exp y)
    (hs : 0 < s.re) (hl : 1 - a / y ≤ s.re) (hn : s ≠ 1) :
    regularL (1 : DirichletCharacter ℂ q) s ≠ 0 := by
  have hy' : 0 < y := by linarith
  have hp : 0 < 2 + |s.im| := by positivity
  have he := Real.add_one_le_exp y
  have hu : Real.log (2 + |s.im|) ≤ 4 * y := by
    refine (Real.log_le_log hp (show 2 + |s.im| ≤ 4 * Real.exp y by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (Real.exp_pos y).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hd : a / y < c / Real.log (2 + |s.im|) := by
    rw [div_lt_div_iff₀ hy' (Real.log_pos (by linarith [abs_nonneg s.im]))]
    nlinarith [mul_le_mul_of_nonneg_left hu ha.le, mul_le_mul_of_nonneg_right hac hy'.le]
  have e := LFunction_changeLevel_eq_zero_iff (one_dvd q)
    (1 : DirichletCharacter ℂ 1) hs (.inr hn)
  rw [map_one, LFunction_modOne_eq] at e
  rw [regularL_one, LFunctionTrivChar₁, Function.update_of_ne hn]
  exact mul_ne_zero (sub_ne_zero.mpr hn) fun hz ↦ hζ s hn (by linarith) (e.mp hz)

/-- There is an absolute $0<a ≤ 1/100$ such that for all $y ≥ 1$ and characters $χ$ of
positive modulus $q ≤ e^y$, any zero $ρ$ of `regularL` with $|\Im ρ| ≤ 2e^y$ and $\Re ρ ≥
1-a/y$ is real and satisfies $χ ≠ 1$ and $χ^2=1$. The principal case uses
`riemannZeta_ne_zero_of_classical_zero_free_region`. -/
public theorem exists_uniform_zero_free_region :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 100 ∧ ∀ {y : ℝ}, 1 ≤ y →
      ∀ {n : ℕ} [NeZero n], (n : ℝ) ≤ Real.exp y → ∀ (χ : DirichletCharacter ℂ n)
        (ρ : ℂ), |ρ.im| ≤ 2 * Real.exp y → 1 - a / y ≤ ρ.re → χ.regularL ρ = 0 →
          χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 := by
  obtain ⟨A, hA, hD⟩ := exists_diskBound_regularL
  obtain ⟨c, hc, hζ⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  let k := min (min (1 / 100) c) (1 / (20000 * (A + 1)))
  have hA' : 0 < A := by linarith
  have hk : 0 < k := by unfold k; positivity
  have hku : k ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hkc : k ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have hkA : k * (20000 * (A + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨k / 100, by positivity, by linarith, ?_⟩
  intro y hy n _ hn χ ρ ht hl hz
  have hy' : 0 < y := by linarith
  have he : 1 ≤ Real.exp y := Real.one_le_exp hy'.le
  have hu : k / y ≤ 1 / 100 := (div_le_iff₀ hy').mpr (by linarith)
  rw [show k / 100 / y = k / y / 100 by ring] at hl
  have hχ : χ ≠ 1 := by
    rintro rfl
    apply principal hc (show 0 < k / 100 by positivity) (by linarith) hζ hy ht
      (by linarith) (by rwa [show k / 100 / y = k / y / 100 by ring]) _ hz
    intro e
    exact regularL_ne_zero_of_one_le_re _ (by rw [e, one_re]) hz
  rw [regularL_of_ne_one hχ] at hz
  refine ⟨hχ, only_real hχ hz (hD hy (by simpa using he) _ 0 (by rw [abs_zero]; positivity))
    (hD hy hn χ _ (by linarith)) (hD hy hn _ _ (by rw [abs_mul]; norm_num; linarith))
    (show 0 < k / y by positivity) hu ?_ hl⟩
  rw [← mul_div_assoc, div_le_iff₀ hy']
  nlinarith [mul_le_mul_of_nonneg_right hkA hy'.le, mul_le_mul_of_nonneg_left hy hk.le]

end DirichletCharacter
