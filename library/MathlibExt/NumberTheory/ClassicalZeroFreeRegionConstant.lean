/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundDlVP1899Holds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.Analysis.SpecialFunctions.Gamma.ImaginaryAxisProduct
import MathlibExt.NumberTheory.DeBruijnNewmanXi
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion

/-!
# The classical zero-free region constant and the lowest zeta zero

The classical zero-free region constant `C₈` of the Riemann zeta function
(`classicalZeroFreeRegionConstant`) is the infimum of the positive constants `R` such that `ζ` has
no zero `σ + it` with `|t| ≥ 2` and `σ > 1 - 1 / (R log |t|)`. The zero of `ζ` with the smallest
positive ordinate `γ₁` lies on the critical line, and it gives the lower bound `2 / log γ₁ ≤ C₈`.

The definitions formalize the record `constants/8a.md` of Optimization Constants in Mathematics
(crowdsourced repository teorth/optimizationproblems) at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.

## Main definition

* `IsLowestPositiveZetaZeroOrdinate`: the ordinate of the lowest zeta zero in the upper half-plane,
  when that zero lies on the critical line.

## Main result

* `lowerBound_lowestZero_unconditional_holds`: such an ordinate `γ₁` exists and `2 / log γ₁ ≤ C₈`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- `γ` is the ordinate of the lowest zeta zero in the upper half-plane and
that zero has real part `1/2`.

Binder map: the displayed zero is `1/2 + γ i`; the universal clause binds every
zeta zero of positive ordinate and makes `γ` lowest.  The guard `2 ≤ γ` places
the witness in the domain used by the optimized zero-free region and ensures
the logarithm in the lower bound is positive.
-/
def IsLowestPositiveZetaZeroOrdinate (γ : ℝ) : Prop :=
  2 ≤ γ ∧
    riemannZeta (Complex.mk (1 / 2) γ) = 0 ∧
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → γ ≤ s.im

/-- The symbolic lower-bound row.  The source's
`≈ 0.755106` and `γ₁ = 14.1347…` are not promoted to exact equalities.
-/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_lowestZero_unconditional : Prop :=
  ∃ γ₁ : ℝ,
    IsLowestPositiveZetaZeroOrdinate γ₁ ∧
      2 / Real.log γ₁ ≤ classicalZeroFreeRegionConstant

open Complex Filter MeasureTheory Metric RiemannXi Set
open MathlibExt.NumberTheory.DeBruijnNewman MathlibExt.NumberTheory.DeBruijnNewmanXiWanted
open scoped ComplexConjugate FourierTransform Real Topology

/-! ### Bounds for exponentials -/

private lemma exp_neg_natCast (n : ℕ) : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
  rw [← Real.exp_nat_mul, mul_neg_one]

private lemma exp_neg_natCast_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2) ^ n := by
  rw [exp_neg_natCast]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_half.le n

/-- A lower bound for `exp (-(n + f))` from the Taylor sum of `exp f` with its remainder bound. -/
private lemma le_exp_neg (n : ℕ) {f l : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hl0 : 0 ≤ l)
    (hl : l * (∑ m ∈ Finset.range 8, f ^ m / m.factorial +
      f ^ 8 * ((8 : ℕ) + 1) / ((8 : ℕ).factorial * (8 : ℕ))) ≤ 0.36787944116 ^ n) :
    l ≤ Real.exp (-(n + f)) := by
  rw [neg_add, Real.exp_add, Real.exp_neg f, exp_neg_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos f)]
  calc l * Real.exp f ≤ _ :=
        mul_le_mul_of_nonneg_left (Real.exp_bound' hf0 hf1 (n := 8) (by norm_num)) hl0
    _ ≤ _ := hl
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_neg_one_gt_d9.le n

/-- An upper bound for `exp (-(n + f))` from the Taylor sum of `exp f`. -/
private lemma exp_neg_le (n : ℕ) {f l : ℝ} (hf0 : 0 ≤ f) (hl0 : 0 ≤ l)
    (hl : 0.3678794412 ^ n ≤ l * ∑ m ∈ Finset.range 8, f ^ m / m.factorial) :
    Real.exp (-(n + f)) ≤ l := by
  rw [neg_add, Real.exp_add, Real.exp_neg f, exp_neg_natCast, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos f)]
  calc Real.exp (-1) ^ n ≤ 0.3678794412 ^ n :=
        pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_neg_one_lt_d9.le n
    _ ≤ _ := hl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hf0 8) hl0

/-! ### Newman's kernel on the half-line `u ≥ 0` -/

private lemma phiTerm_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ phiTerm u n := by
  have hm : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ (by simp)
  have h1 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 3 ≤ 2 * π * (n + 1 : ℝ) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h3 := mul_le_mul h2 h1 (Real.exp_nonneg _) (by positivity)
  refine mul_nonneg ?_ (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ π * (n + 1 : ℝ) ^ 2)]

/-- Every summand of the kernel after the first is at most a multiple of `exp (-4 π e^{4u})`. -/
private lemma phiTerm_succ_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    phiTerm u (n + 1) ≤ 32 * π ^ 2 * Real.exp (9 * u) *
      Real.exp (-(4 * π * Real.exp (4 * u))) * (1 / 1000) ^ n := by
  set Y : ℝ := Real.exp (4 * u) with hY
  have hY1 : 1 ≤ Y := Real.one_le_exp (by linarith)
  have hπ := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpoly : ((n + 1 : ℕ) + 1 : ℝ) ^ 4 ≤ 16 * Real.exp (2 * n) := by
    have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((n : ℝ) / 2)) 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (n / 2) = 2 * n by push_cast; ring] at h1
    push_cast
    nlinarith [h1]
  have hexp : Real.exp (-π * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * Y) ≤
      Real.exp (-(4 * π * Y)) * Real.exp (-(12 * n)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 3 ≤ π * Y := by nlinarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n : ℝ) ^ 2 + 4 * n)]
  have hpow : Real.exp (2 * n) * Real.exp (-(12 * n)) ≤ (1 / 1000) ^ n := by
    have h1 : Real.exp (2 * n) * Real.exp (-(12 * n)) = Real.exp (-(10 : ℕ)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_nonneg _)
      ((exp_neg_natCast_le 10).trans (by norm_num)) n
  calc phiTerm u (n + 1) ≤ 2 * π ^ 2 * ((n + 1 : ℕ) + 1 : ℝ) ^ 4 * Real.exp (9 * u) *
        Real.exp (-π * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * Y) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Real.exp_nonneg _)
    _ ≤ 2 * π ^ 2 * (16 * Real.exp (2 * n)) * Real.exp (9 * u) *
        (Real.exp (-(4 * π * Y)) * Real.exp (-(12 * n))) := by gcongr
    _ = 32 * π ^ 2 * Real.exp (9 * u) * Real.exp (-(4 * π * Y)) *
        (Real.exp (2 * n) * Real.exp (-(12 * n))) := by ring
    _ ≤ _ := by gcongr

/-- The first summand approximates the kernel from below, with an error of the size of the second
summand. -/
private lemma phi_mem_Icc {u : ℝ} (hu : 0 ≤ u) :
    phiTerm u 0 ≤ phi u ∧ phi u ≤ phiTerm u 0 +
      33 * π ^ 2 * Real.exp (9 * u) * Real.exp (-(4 * π * Real.exp (4 * u))) := by
  set K : ℝ := π ^ 2 * Real.exp (9 * u) * Real.exp (-(4 * π * Real.exp (4 * u))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hs := summable_phiTerm u
  have hr : (0 : ℝ) ≤ 1 / 1000 ∧ (1 : ℝ) / 1000 < 1 := by norm_num
  have h0 : phi u = phiTerm u 0 + ∑' n, phiTerm u (n + 1) := hs.tsum_eq_zero_add
  have h1 : 0 ≤ ∑' n, phiTerm u (n + 1) := tsum_nonneg fun n => phiTerm_nonneg hu _
  have h2 : ∑' n, phiTerm u (n + 1) ≤ 32 * K * (1 - 1 / 1000)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.1 hr.2, ← tsum_mul_left]
    refine ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun n => ?_)
      ((summable_geometric_of_lt_one hr.1 hr.2).mul_left _)
    exact (phiTerm_succ_le hu n).trans_eq (by rw [hK]; ring)
  norm_num at h2
  exact ⟨by linarith, by linarith⟩

private lemma phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi u :=
  (phiTerm_nonneg hu 0).trans (phi_mem_Icc hu).1

/-- A super-exponentially decaying bound for the kernel. -/
private lemma phi_le {u : ℝ} (hu : 0 ≤ u) :
    phi u ≤ 21 * Real.exp (9 * u) * Real.exp (-(π * Real.exp (4 * u))) := by
  have hπ := Real.pi_gt_three
  set E := Real.exp (-(π * Real.exp (4 * u))) with hE
  have h1 : Real.exp (-(4 * π * Real.exp (4 * u))) ≤ 1 / 500 * E := by
    have h2 : Real.exp (-(4 * π * Real.exp (4 * u))) ≤ Real.exp (-(9 : ℕ)) * E := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith [Real.one_le_exp (show 0 ≤ 4 * u by linarith)]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact (exp_neg_natCast_le 9).trans (by norm_num)
  have h3 : phiTerm u 0 ≤ 2 * π ^ 2 * Real.exp (9 * u) * E := by
    have h4 : -π * ((0 : ℕ) + 1 : ℝ) ^ 2 * Real.exp (4 * u) = -(π * Real.exp (4 * u)) := by
      push_cast; ring
    rw [phiTerm, h4]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    push_cast
    nlinarith [mul_pos Real.pi_pos (Real.exp_pos (5 * u))]
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 33 * π ^ 2 * Real.exp (9 * u))
  have h6 : (2 + 33 / 500) * π ^ 2 ≤ 21 := by nlinarith [Real.pi_lt_d2]
  have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ Real.exp (9 * u) * E)
  linarith [(phi_mem_Icc hu).2]

private lemma continuous_phi_abs : Continuous fun u : ℝ => phi |u| := by
  have h0 : ∀ n, Continuous fun u : ℝ => phiTerm |u| n := fun n => by unfold phiTerm; fun_prop
  have h1 : (fun u : ℝ => phi |u|) = fun u => phiTerm |u| 0 + ∑' n, phiTerm |u| (n + 1) :=
    funext fun u => (summable_phiTerm |u|).tsum_eq_zero_add
  rw [h1]
  refine (h0 0).add (continuous_tsum (u := fun n => 32 * π ^ 2 * (1 / 1000) ^ n)
    (fun n => h0 (n + 1)) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    fun n u => ?_)
  have hu := abs_nonneg u
  rw [Real.norm_of_nonneg (phiTerm_nonneg hu _)]
  refine (phiTerm_succ_le hu n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  nlinarith [Real.pi_gt_three, Real.add_one_le_exp (4 * |u|)]

/-! ### Exponential decay of `ξ` in vertical strips -/

/-- For `0 < x < 1`, Euler's beta integral bounds `|Γ(x + iy)|` by `Γ(x) |Γ(1 + iy)|`. -/
private lemma norm_Gamma_le_mul_norm_Gamma_one_add {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (y : ℝ) :
    ‖Gamma (x + y * I)‖ ≤ Real.Gamma x * ‖Gamma (1 + y * I)‖ := by
  set v : ℂ := ((1 - x : ℝ) : ℂ) with hv
  have hvre : 0 < v.re := by rw [hv, ofReal_re]; linarith
  set g : ℝ → ℝ := fun t => t ^ (x - 1) * (1 - t) ^ (-x) with hg
  have hB : ‖betaIntegral (x + y * I) v‖ ≤ ‖betaIntegral (x : ℂ) v‖ := by
    have h1 : betaIntegral (x : ℂ) v = ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
      rw [betaIntegral, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      simp only [hg]
      rw [ofReal_mul, ofReal_cpow ht.1.le, ofReal_cpow (by linarith [ht.2])]
      congr 2 <;> simp [hv]
    -- the modulus of the integrand depends only on the real part of the first argument
    have h2 : ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ ((x + y * I : ℂ) - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ =
        ∫ t in (0 : ℝ)..1, g t := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have h3 : (v - 1).re = -x := by simp [hv]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
        show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_nonneg (by linarith [ht.2]) (by rw [h3]; linarith), h3]
      simp [hg]
    rw [h1, norm_real, ← h2]
    exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_abs_self _)
  have e1 := Gamma_mul_Gamma_eq_betaIntegral (s := x + y * I) (t := v) (by simpa using hx0) hvre
  have e2 := Gamma_mul_Gamma_eq_betaIntegral (s := (x : ℂ)) (t := v) (by simpa using hx0) hvre
  rw [show (x + y * I + v : ℂ) = 1 + y * I by rw [hv]; push_cast; ring] at e1
  rw [show (x + v : ℂ) = 1 by rw [hv]; push_cast; ring, Gamma_one, one_mul] at e2
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hvre))
  calc ‖Gamma (x + y * I)‖ * ‖Gamma v‖ = ‖Gamma (1 + y * I)‖ * ‖betaIntegral (x + y * I) v‖ := by
        rw [← norm_mul, e1, norm_mul]
    _ ≤ ‖Gamma (1 + y * I)‖ * (Real.Gamma x * ‖Gamma v‖) := by
        rw [← Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx0).le, ← norm_real, ← Gamma_ofReal,
          ← norm_mul (Gamma x), e2]
        exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    _ = _ := by ring

private lemma norm_Gamma_one_add_mul_I_sq_le {y : ℝ} (hy : 1 ≤ |y|) :
    ‖Gamma (1 + y * I)‖ ^ 2 ≤ 4 * π * |y| * Real.exp (-(π * |y|)) := by
  have h1 : ∀ x : ℝ, conj (Gamma (1 + x * I)) = Gamma (1 - x * I) := fun x => by
    rw [← Gamma_conj]; simp [sub_eq_add_neg]
  have h2 : ‖Gamma (1 + y * I)‖ = ‖Gamma (1 + (|y| : ℝ) * I)‖ := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [← norm_conj, h1]
    simp [sub_eq_add_neg]
  have h3 : ‖Gamma (1 + (|y| : ℝ) * I)‖ ^ 2 = π * |y| / Real.sinh (π * |y|) := by
    have h4 := Gamma_one_add_mul_I_mul_Gamma_one_sub_mul_I |y| (by linarith)
    rw [← h1, mul_conj'] at h4
    exact_mod_cast h4
  have hπ := Real.pi_gt_three
  have h4 : Real.exp (π * |y|) / 4 ≤ Real.sinh (π * |y|) := by
    rw [Real.sinh_eq]
    have h5 : Real.exp (-(π * |y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.add_one_le_exp (π * |y|)]
  have h5 : 0 < Real.exp (π * |y|) := Real.exp_pos _
  rw [h2, h3, div_le_iff₀ (by linarith), Real.exp_neg]
  calc π * |y| = 4 * π * |y| * (Real.exp (π * |y|))⁻¹ * (Real.exp (π * |y|) / 4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma realGamma_le_eight {x : ℝ} (h1 : 1 / 8 ≤ x) (h2 : x ≤ 5 / 8) :
    Real.Gamma x ≤ 8 := by
  have hx : 0 < x := by linarith
  have h3 : Real.Gamma (x + 1) ≤ 1 := by
    have h4 := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1) (y := 2) (z := x + 1)
      (by simp) (by simp) ⟨by linarith, by linarith⟩
    simpa using h4
  rw [Real.Gamma_add_one hx.ne'] at h3
  nlinarith [Real.Gamma_pos_of_pos hx]

private lemma norm_Gammaℝ_le {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 5 / 4) (h3 : 43 ≤ |s.im|) :
    ‖Gammaℝ s‖ ≤ 8 * (0.39 * |s.im| * Real.exp (-(π * |s.im| / 4))) := by
  have hπ := Real.pi_gt_three
  have h4 : ‖(π : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    rw [show -s / 2 = ((-1 / 2 : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul]
    linarith
  have h5 := norm_Gamma_le_mul_norm_Gamma_one_add (x := s.re / 2) (by linarith) (by linarith)
    (s.im / 2)
  have h6 : |s.im / 2| = |s.im| / 2 := by rw [abs_div, abs_two]
  have h7 : ‖Gamma (1 + ((s.im / 2 : ℝ) : ℂ) * I)‖ ≤
      0.39 * |s.im| * Real.exp (-(π * |s.im| / 4)) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      ((norm_Gamma_one_add_mul_I_sq_le (by rw [h6]; linarith)).trans ?_)
    rw [h6, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * -(π * |s.im| / 4) = -(π * (|s.im| / 2)) by push_cast; ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    nlinarith [Real.pi_lt_d2]
  have h8 : ((s.re / 2 : ℝ) : ℂ) + ((s.im / 2 : ℝ) : ℂ) * I = s / 2 := by
    apply Complex.ext <;> simp
  rw [h8] at h5
  rw [Gammaℝ_def, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) h4).trans (h5.trans ?_)
  exact mul_le_mul (realGamma_le_eight (by linarith) (by linarith)) h7 (norm_nonneg _) (by norm_num)

/-- For `1/4 ≤ Re s ≤ 5/4` and `|Im s| ≥ 43`, `|ξ(s)| ≤ 10⁻⁷ exp (-(|Im s| - 43) / 2)`. -/
private lemma norm_riemannXi_le {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 5 / 4)
    (h3 : 43 ≤ |s.im|) :
    ‖riemannXi s‖ ≤ 1 / 10 ^ 7 * Real.exp (-(|s.im| - 43) / 2) := by
  have hΓ := norm_Gammaℝ_le h1 h2 h3
  set t : ℝ := |s.im| with ht
  have ht0 : 0 < t := by linarith
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at h1
  have hs1 : s ≠ 1 := by rintro rfl; norm_num [ht] at h3
  have hre : 0 < s.re := by linarith
  have hns : ‖s‖ ≤ 1.03 * t := by
    have := norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hre] at this
    linarith
  have hns1 : ‖s - 1‖ ≤ 1.02 * t := by
    have h4 := norm_le_abs_re_add_abs_im (s - 1)
    have h5 : |(s - 1).re| ≤ 3 / 4 := by rw [abs_le]; constructor <;> simp <;> linarith
    have h6 : |(s - 1).im| = t := by simp [ht]
    linarith
  have hζ : ‖riemannZeta s‖ ≤ 4.2 * t := by
    have h4 : t ≤ ‖s - 1‖ := by simpa [ht] using abs_im_le_norm (s - 1)
    have h5 : 1 / ‖s - 1‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h6 : ‖s‖ / s.re ≤ 4 * (1.03 * t) := by
      rw [div_le_iff₀ hre]
      nlinarith [norm_nonneg s]
    linarith [MetaMathlibExt.norm_riemannZeta_le_of_re_pos hre hs1]
  have hprod : ‖riemannXi s‖ ≤ 7 * t ^ 4 * Real.exp (-(π * t / 4)) := by
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1,
      show completedRiemannZeta s = riemannZeta s * Gammaℝ s by
        rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)],
      norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    calc ‖s‖ * ‖s - 1‖ / 2 * (‖riemannZeta s‖ * ‖Gammaℝ s‖)
        ≤ (1.03 * t) * (1.02 * t) / 2 *
          ((4.2 * t) * (8 * (0.39 * t * Real.exp (-(π * t / 4))))) := by gcongr
      _ = (1.03 * 1.02 / 2 * 4.2 * 8 * 0.39) * (t ^ 4 * Real.exp (-(π * t / 4))) := by ring
      _ ≤ 7 * (t ^ 4 * Real.exp (-(π * t / 4))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  -- `t ≤ 43 exp ((t - 43) / 43)` turns the power of `t` into an exponential
  have h4 : t ^ 4 ≤ 43 ^ 4 * Real.exp (4 * (t - 43) / 43) := by
    have h5 : t ≤ 43 * Real.exp ((t - 43) / 43) := by
      linarith [Real.add_one_le_exp ((t - 43) / 43)]
    refine (pow_le_pow_left₀ ht0.le h5 4).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have h5 : Real.exp (4 * (t - 43) / 43) * Real.exp (-(π * t / 4)) ≤
      Real.exp (-((33 : ℕ) + 0.75)) * Real.exp (-(t - 43) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [Real.pi_gt_d2]
  have h6 : Real.exp (-((33 : ℕ) + 0.75)) ≤ 1 / (7 * 43 ^ 4 * 10 ^ 7) :=
    exp_neg_le 33 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  calc ‖riemannXi s‖ ≤ 7 * (43 ^ 4 * Real.exp (4 * (t - 43) / 43)) * Real.exp (-(π * t / 4)) :=
        hprod.trans (by gcongr)
    _ = 7 * 43 ^ 4 * (Real.exp (4 * (t - 43) / 43) * Real.exp (-(π * t / 4))) := by ring
    _ ≤ 7 * 43 ^ 4 * (1 / (7 * 43 ^ 4 * 10 ^ 7) * Real.exp (-(t - 43) / 2)) := by
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
    _ = _ := by ring

/-! ### The trapezoid rule for `ξ` -/

/-- The integrand of the two-sided Fourier integral of `ξ`. -/
private noncomputable def kern (z : ℂ) (u : ℝ) : ℂ := (phi |u| : ℂ) * cexp (z * u)

private lemma continuous_kern (z : ℂ) : Continuous (kern z) :=
  (continuous_ofReal.comp continuous_phi_abs).mul (by fun_prop)

private lemma norm_kern_le (z : ℂ) (u : ℝ) :
    ‖kern z u‖ ≤ 21 * Real.exp ((9 + ‖z‖) ^ 2 / 92) * (1 + u ^ 2)⁻¹ := by
  have hu := abs_nonneg u
  have h1 : (z * u).re ≤ ‖z‖ * |u| := by
    simpa using re_le_norm (z * u)
  have h2 : Real.exp (-(π * Real.exp (4 * |u|))) ≤ Real.exp (-(24 * |u| ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4 * |u| by positivity),
      Real.pi_gt_three]
  have h3 : Real.exp (-|u| ^ 2) ≤ (1 + u ^ 2)⁻¹ := by
    rw [Real.exp_neg, sq_abs]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (u ^ 2)])
  rw [kern, norm_mul, norm_real, Real.norm_of_nonneg (phi_nonneg hu), norm_exp]
  calc phi |u| * Real.exp (z * u).re
      ≤ 21 * Real.exp (9 * |u|) * Real.exp (-(24 * |u| ^ 2)) * Real.exp (‖z‖ * |u|) :=
        mul_le_mul ((phi_le hu).trans (by gcongr)) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _)
          (by positivity)
    _ = 21 * Real.exp (9 * |u| - 24 * |u| ^ 2 + ‖z‖ * |u|) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_neg]; ring
    _ ≤ 21 * Real.exp ((9 + ‖z‖) ^ 2 / 92 + -|u| ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [sq_nonneg (46 * |u| - (9 + ‖z‖))]
    _ = 21 * Real.exp ((9 + ‖z‖) ^ 2 / 92) * Real.exp (-|u| ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

private lemma integrable_kern (z : ℂ) : Integrable (kern z) :=
  (integrable_inv_one_add_sq.const_mul _).mono' (continuous_kern z).aestronglyMeasurable
    (Eventually.of_forall (norm_kern_le z))

/-- The two-sided Fourier integral of `ξ`. -/
private lemma integral_kern (z : ℂ) : ∫ u, kern (2 * z) u = riemannXi (1 / 2 + z) / 4 := by
  have hi := integrable_kern (2 * z)
  have h1 := integral_comp_neg_Ioi 0 (kern (2 * z))
  have h2 : H 0 (-(2 * I * z)) * 2 = ∫ u, kern (2 * z) u := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn,
      ← neg_zero, ← h1, neg_zero, ← integral_add hi.comp_neg.integrableOn hi.integrableOn, H,
      ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [kern, abs_neg, abs_of_pos (mem_Ioi.mp hu), zero_mul, Real.exp_zero, one_mul]
    rw [show -(2 * I * z) * (u : ℂ) = -(2 * z * u * I) by ring, cos_neg, cos_mul_I, cosh]
    push_cast
    ring_nf
  have h3 := eight_mul_H_zero_eq_riemannXi (-(2 * I * z))
  rw [show 1 / 2 + I * -(2 * I * z) / 2 = 1 / 2 + z by linear_combination (-z) * I_sq] at h3
  rw [← h2, ← h3]
  ring

/-- The step of the trapezoid rule. -/
private noncomputable def step : ℝ := 27 / 500

private lemma step_pos : 0 < step := by norm_num [step]

private lemma fourier_kern (w : ℂ) (k : ℤ) :
    𝓕 (fun x : ℝ => kern (2 * w) (step * x)) (k : ℝ) =
      riemannXi (1 / 2 + (w - π * k / step * I)) / (4 * step) := by
  have hs : (step : ℂ) ≠ 0 := by exact_mod_cast step_pos.ne'
  have h1 : (fun v : ℝ => cexp (((-2 * π * v * k : ℝ) : ℂ) * I) • kern (2 * w) (step * v)) =
      fun v : ℝ => kern (2 * (w - π * k / step * I)) (step * v) := by
    funext v
    simp only [kern, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  rw [Real.fourier_real_eq_integral_exp_smul, h1,
    Measure.integral_comp_mul_left (kern (2 * (w - π * k / step * I))) step, integral_kern,
    abs_of_pos (inv_pos.mpr step_pos), real_smul]
  push_cast
  field_simp

private lemma isBigO_kern_step (z : ℂ) :
    (fun x : ℝ => kern z (step * x)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound
    (21 * Real.exp ((9 + ‖z‖) ^ 2 / 92) * (step ^ 2)⁻¹) ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  have hs := step_pos
  have h1 : ‖|x| ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg x), Real.norm_of_nonneg (by positivity)]
    norm_num
  refine (norm_kern_le z _).trans ?_
  rw [h1, mul_assoc _ (step ^ 2)⁻¹, ← mul_inv, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)

/-- Poisson summation for the kernel of `ξ`. -/
private lemma tsum_kern (w : ℂ)
    (hF : Summable fun k : ℤ => riemannXi (1 / 2 + (w - π * k / step * I))) :
    4 * step * ∑' n : ℤ, kern (2 * w) (step * n) =
      ∑' k : ℤ, riemannXi (1 / 2 + (w - π * k / step * I)) := by
  have hs : (step : ℂ) ≠ 0 := by exact_mod_cast step_pos.ne'
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (f := fun x : ℝ => kern (2 * w) (step * x))
    ((continuous_kern _).comp (continuous_const.mul continuous_id)) one_lt_two
    (isBigO_kern_step (2 * w)) (by simpa only [fourier_kern] using hF.div_const _) 0
  simp only [zero_add, fourier_kern, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at h
  rw [h, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  field_simp

private lemma tsum_int_eq {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℕ, (f (n + 1) + f (-(n + 1))) := by
  have h1 : Summable fun n : ℕ => f n := hf.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ => f (-(n + 1)) := hf.comp_injective fun a b h => by simpa using h
  have h3 : Summable fun n : ℕ => f (n + 1) := by simpa using (summable_nat_add_iff 1).mpr h1
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add, h3.tsum_add h2, ← add_assoc]
  simp

/-- The trapezoid sum for `ξ(1/2 + w)`, with the nodes `step * j`, `|j| ≤ 8`. -/
private noncomputable def trap (w : ℂ) : ℂ :=
  4 * step * (phi 0 + 2 * ∑ n ∈ Finset.range 8,
    (phi (step * (n + 1 : ℕ)) : ℂ) * cosh ((n + 1 : ℕ) * (2 * step * w)))

/-- The ordinate up to which the zeros of `ξ` are located. -/
private noncomputable def height : ℝ := π / (4 * step)

private lemma norm_cosh_le (z : ℂ) : ‖cosh z‖ ≤ Real.exp |z.re| := by
  have h1 : ‖cexp z‖ ≤ Real.exp |z.re| := by
    rw [norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
  have h2 : ‖cexp (-z)‖ ≤ Real.exp |z.re| := by
    rw [norm_exp, neg_re]; exact Real.exp_le_exp.mpr (neg_le_abs _)
  rw [cosh, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  linarith [norm_add_le (cexp z) (cexp (-z))]

/-- The terms of the trapezoid rule beyond the eighth node. -/
private lemma norm_node_le {w : ℂ} (hw1 : -(1 / 4) ≤ w.re) (hw2 : w.re ≤ 3 / 4) (n : ℕ) :
    ‖(phi (step * (n + 9 : ℕ)) : ℂ) * cosh ((n + 9 : ℕ) * (2 * step * w))‖ ≤
      1.5 / 10 ^ 6 * (1 / 2) ^ n := by
  set u : ℝ := step * (n + 9 : ℕ) with hu
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu1 : u = 0.486 + 0.054 * n := by rw [hu, step]; push_cast; ring
  have hu0 : 0 ≤ u := by rw [hu1]; positivity
  have h1 : ‖cosh ((n + 9 : ℕ) * (2 * step * w))‖ ≤ Real.exp (1.5 * u) := by
    refine (norm_cosh_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [show ((n + 9 : ℕ) : ℂ) * (2 * step * w) = ((2 * u : ℝ) : ℂ) * w by
      rw [hu]; push_cast; ring, re_ofReal_mul, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_le.mpr (⟨by linarith, hw2⟩ : -(3 / 4) ≤ w.re ∧ w.re ≤ 3 / 4)]
  have h2 : 6.9 * (1 + 0.216 * n) ≤ Real.exp (4 * u) := by
    have h3 : 6.9 ≤ Real.exp 1.944 :=
      le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
        (Real.sum_le_exp_of_nonneg (x := 1.944) (by norm_num) 7)
    rw [show 4 * u = 1.944 + 0.216 * n by rw [hu1]; ring, Real.exp_add]
    exact mul_le_mul h3 (by linarith [Real.add_one_le_exp (0.216 * (n : ℝ))]) (by positivity)
      (by positivity)
  have h3 : Real.exp (-((16 : ℕ) + 0.5)) ≤ 7 / 10 ^ 8 :=
    exp_neg_le 16 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [norm_mul, norm_real, Real.norm_of_nonneg (phi_nonneg hu0)]
  calc phi u * ‖cosh ((n + 9 : ℕ) * (2 * step * w))‖
      ≤ (21 * Real.exp (9 * u) * Real.exp (-(π * Real.exp (4 * u)))) * Real.exp (1.5 * u) :=
        mul_le_mul (phi_le hu0) h1 (norm_nonneg _) (by positivity)
    _ = 21 * Real.exp (9 * u + -(π * Real.exp (4 * u)) + 1.5 * u) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 21 * Real.exp (-((16 : ℕ) + 0.5) + -(n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        rw [hu1] at h2 ⊢
        push_cast
        nlinarith [Real.pi_gt_d2]
    _ ≤ 21 * (7 / 10 ^ 8 * (1 / 2) ^ n) := by
        rw [Real.exp_add]
        gcongr
        exact exp_neg_natCast_le n
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The terms of the dual sum in the trapezoid rule. -/
private lemma norm_dual_le {w : ℂ} (hw1 : -(1 / 4) ≤ w.re) (hw2 : w.re ≤ 3 / 4)
    (hw3 : |w.im| ≤ height + 1 / 4) (n : ℕ) {k : ℤ} (hk : |(k : ℝ)| = n + 1) :
    ‖riemannXi (1 / 2 + (w - π * k / step * I))‖ ≤ 1 / 10 ^ 7 * (1 / 2) ^ n := by
  set s : ℂ := 1 / 2 + (w - π * k / step * I) with hs
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (π * k / step * I : ℂ) = ((π * k / step : ℝ) : ℂ) * I := by push_cast; ring
  have hre : s.re = 1 / 2 + w.re := by rw [hs, h1]; simp
  have him : s.im = w.im - π * k / step := by rw [hs, h1]; simp
  have h2 : 43 + 2 * (n : ℝ) ≤ |s.im| := by
    have h3 : |π * k / step| = π / step * (n + 1) := by
      rw [mul_div_right_comm, abs_mul, hk, abs_of_pos (div_pos Real.pi_pos step_pos)]
    have h4 : |π * k / step| - |w.im| ≤ |s.im| := by
      rw [him, abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have h5 : 58.1 ≤ π / step := by
      rw [step, le_div_iff₀ (by norm_num)]
      linarith [Real.pi_gt_d4]
    rw [show height = π / step / 4 by rw [height]; ring] at hw3
    rw [h3] at h4
    nlinarith
  refine (norm_riemannXi_le (by linarith) (by linarith) (by linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_natCast_le n)

/-- **The trapezoid rule for `ξ`.** For `-1/4 ≤ Re w ≤ 3/4` and `|Im w| ≤ height + 1/4`, the
trapezoid sum approximates `ξ(1/2 + w)` within `2 * 10⁻⁶`. -/
private lemma norm_trap_sub_le {w : ℂ} (hw1 : -(1 / 4) ≤ w.re) (hw2 : w.re ≤ 3 / 4)
    (hw3 : |w.im| ≤ height + 1 / 4) :
    ‖trap w - riemannXi (1 / 2 + w)‖ ≤ 2 / 10 ^ 6 := by
  have hgeo : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n := summable_geometric_two
  have hsum : ∀ {f : ℕ → ℂ} {C : ℝ}, (∀ n, ‖f n‖ ≤ C * (1 / 2) ^ n) →
      Summable f ∧ ‖∑' n, f n‖ ≤ C * 2 := fun {f C} h => by
    refine ⟨.of_norm_bounded (hgeo.mul_left C) h, ?_⟩
    rw [← tsum_geometric_two, ← tsum_mul_left]
    exact tsum_of_norm_bounded (hgeo.mul_left C).hasSum h
  -- the dual sum
  set F : ℤ → ℂ := fun k => riemannXi (1 / 2 + (w - π * k / step * I)) with hF
  have hF1 : ∀ n : ℕ, ‖F (n + 1)‖ ≤ 1 / 10 ^ 7 * (1 / 2) ^ n := fun n =>
    norm_dual_le hw1 hw2 hw3 n (by push_cast; rw [abs_of_nonneg (by positivity)])
  have hF2 : ∀ n : ℕ, ‖F (-(n + 1))‖ ≤ 1 / 10 ^ 7 * (1 / 2) ^ n := fun n =>
    norm_dual_le hw1 hw2 hw3 n (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)])
  have hFs : Summable F := .of_nat_of_neg_add_one
    ((summable_nat_add_iff 1).mp (by simpa using (hsum hF1).1)) (hsum hF2).1
  have hF3 := (hsum (f := fun n : ℕ => F (n + 1) + F (-(n + 1))) (C := 2 / 10 ^ 7) fun n =>
    (norm_add_le _ _).trans (by linarith [hF1 n, hF2 n])).2
  -- the sum over the nodes
  set g : ℕ → ℂ := fun j => (phi (step * j) : ℂ) * cosh (j * (2 * step * w)) with hg
  have hg9 := hsum (f := fun n => g (n + 9)) (norm_node_le hw1 hw2)
  have hgs : Summable fun n => g (n + 1) :=
    (summable_nat_add_iff (f := fun n => g (n + 1)) 8).mp hg9.1
  have hkg : ∀ n : ℕ, kern (2 * w) (step * ((n + 1 : ℤ) : ℝ)) +
      kern (2 * w) (step * ((-(n + 1) : ℤ) : ℝ)) = 2 * g (n + 1) := fun n => by
    have h1 : (0 : ℝ) ≤ step * (n + 1) := mul_nonneg step_pos.le (by positivity)
    simp only [kern, hg, cosh]
    push_cast
    rw [show step * -((n : ℝ) + 1) = -(step * (n + 1)) by ring, abs_neg, abs_of_nonneg h1]
    ring_nf
  have hks : Summable fun n : ℤ => kern (2 * w) (step * n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_kern_step (2 * w)).comp_tendsto Int.tendsto_coe_cofinite)
  have hP := tsum_kern w hFs
  rw [tsum_int_eq hks, tsum_int_eq hFs] at hP
  simp only [hkg] at hP
  rw [tsum_mul_left, ← hgs.sum_add_tsum_nat_add 8,
    show kern (2 * w) (step * ((0 : ℤ) : ℝ)) = phi 0 by simp [kern],
    show F 0 = riemannXi (1 / 2 + w) by simp [hF]] at hP
  have hfin : trap w - riemannXi (1 / 2 + w) =
      ∑' n : ℕ, (F (n + 1) + F (-(n + 1))) - ((8 * step : ℝ) : ℂ) * ∑' n : ℕ, g (n + 9) := by
    rw [show trap w = 4 * step * (phi 0 + 2 * ∑ n ∈ Finset.range 8, g (n + 1)) from rfl]
    push_cast
    linear_combination hP
  rw [hfin]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_real, show 8 * step = 0.432 by norm_num [step], Real.norm_of_nonneg
    (by norm_num)]
  linarith [hg9.2]

/-! ### Values of Newman's kernel at the nodes -/

private lemma exp_step_mem_Icc :
    Real.exp 0.216 ∈ Icc 1.241102 1.241103 ∧ Real.exp 0.27 ∈ Icc 1.309964 1.309965 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 0.216) (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 0.27) (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_bound' (n := 8) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Enclosures of the kernel at the node `step * j`, from rational bounds `n + f₁`, `n + f₂` for
`π exp (0.216 j)` and `l₁`, `l₂` for `exp (-π exp (0.216 j))`. -/
private lemma phi_node (j n : ℕ) {f₁ f₂ l₁ l₂ L U : ℝ} (hn : 3 ≤ n) (hf₁ : 0 ≤ f₁)
    (hf₂ : 0 ≤ f₂) (hf₂' : f₂ ≤ 1) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hX₁ : n + f₁ ≤ 3.1415 * 1.241102 ^ j) (hX₂ : 3.1416 * 1.241103 ^ j ≤ n + f₂)
    (hE₁ : l₁ * (∑ m ∈ Finset.range 8, f₂ ^ m / m.factorial +
      f₂ ^ 8 * ((8 : ℕ) + 1) / ((8 : ℕ).factorial * (8 : ℕ))) ≤ 0.36787944116 ^ n)
    (hE₂ : 0.3678794412 ^ n ≤ l₂ * ∑ m ∈ Finset.range 8, f₁ ^ m / m.factorial)
    (hL : L ≤ 3.1415 * 1.309964 ^ j * (2 * (n + f₁) - 3) * l₁)
    (hU : 3.1416 * 1.309965 ^ j * (2 * (n + f₂) - 3) * l₂ +
      326 * (1.241103 ^ j * 1.309965 ^ j) * l₂ ^ 4 ≤ U) :
    phi (step * j) ∈ Icc L U := by
  set u : ℝ := step * j with hu
  have hu0 : 0 ≤ u := mul_nonneg step_pos.le (Nat.cast_nonneg j)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have ha : Real.exp (4 * u) = Real.exp 0.216 ^ j := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hu, step]; ring
  have hb : Real.exp (5 * u) = Real.exp 0.27 ^ j := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hu, step]; ring
  have hab : Real.exp (9 * u) = Real.exp (4 * u) * Real.exp (5 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := exp_step_mem_Icc
  replace a1 := (pow_le_pow_left₀ (by norm_num) a1 j).trans_eq ha.symm
  replace a2 := ha.trans_le (pow_le_pow_left₀ (Real.exp_nonneg _) a2 j)
  replace b1 := (pow_le_pow_left₀ (by norm_num) b1 j).trans_eq hb.symm
  replace b2 := hb.trans_le (pow_le_pow_left₀ (Real.exp_nonneg _) b2 j)
  set A := Real.exp (4 * u)
  set B := Real.exp (5 * u)
  have hA0 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have x1 : n + f₁ ≤ π * A := hX₁.trans (mul_le_mul hπ1.le a1 (by positivity) (by linarith))
  have x2 : π * A ≤ n + f₂ := (mul_le_mul hπ2.le a2 hA0.le (by norm_num)).trans hX₂
  have e1 : l₁ ≤ Real.exp (-(π * A)) :=
    (le_exp_neg n hf₂ hf₂' hl₁ hE₁).trans (Real.exp_le_exp.mpr (by linarith))
  have e2 : Real.exp (-(π * A)) ≤ l₂ :=
    (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le n hf₁ hl₂ hE₂)
  set E := Real.exp (-(π * A))
  have hE0 : 0 < E := Real.exp_pos _
  have hmain : phiTerm u 0 = π * B * (2 * (π * A) - 3) * E := by
    rw [phiTerm, show -π * ((0 : ℕ) + 1 : ℝ) ^ 2 * Real.exp (4 * u) = -(π * A) by
      push_cast; ring, hab]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := phi_mem_Icc hu0
  rw [hab, show Real.exp (-(4 * π * A)) = E ^ 4 by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, hmain] at h2
  rw [hmain] at h1
  have h3 : 0 ≤ 2 * ((n : ℝ) + f₁) - 3 := by linarith
  have h4 : 0 ≤ 2 * (π * A) - 3 := by linarith
  have h5 : 0 ≤ 2 * ((n : ℝ) + f₂) - 3 := by linarith
  have h6 : 33 * π ^ 2 ≤ 326 := by nlinarith
  exact ⟨hL.trans (le_trans (by gcongr) h1), h2.trans (le_trans (by gcongr) hU)⟩

private lemma phi_node_zero : phi 0 ∈ Icc 0.4456 0.447 := by
  have h := phi_node 0 3 (f₁ := 0.1415) (f₂ := 0.1416) (l₁ := 0.043213) (l₂ := 0.043218)
    (L := 0.4456) (U := 0.447)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  exact h

/-- Enclosures of the kernel at the first eight positive nodes. -/
private lemma phi_nodes :
    phi (step * (1 : ℕ)) ∈ Icc 0.4 0.4003 ∧ phi (step * (2 : ℕ)) ∈ Icc 0.28489 0.28498 ∧
    phi (step * (3 : ℕ)) ∈ Icc 0.1568 0.1569 ∧ phi (step * (4 : ℕ)) ∈ Icc 0.06378 0.06383 ∧
    phi (step * (5 : ℕ)) ∈ Icc 0.01803 0.01805 ∧ phi (step * (6 : ℕ)) ∈ Icc 0.003267 0.003274 ∧
    phi (step * (7 : ℕ)) ∈ Icc 0.000343 0.000345 ∧ phi (step * (8 : ℕ)) ∈ Icc 0 0.0000185 := by
  refine ⟨
    phi_node 1 3 (f₁ := 0.89892) (f₂ := 0.89905) (l₁ := 0.0202611) (l₂ := 0.0202639)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 2 4 (f₁ := 0.83895) (f₂ := 0.83913) (l₁ := 0.0079139) (l₂ := 0.0079154)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 3 6 (f₁ := 0.00564) (f₂ := 0.00585) (l₁ := 0.0024642) (l₂ := 0.0024649)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 4 7 (f₁ := 0.45361) (f₂ := 0.45388) (l₁ := 0.0005791) (l₂ := 0.0005794)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 5 9 (f₁ := 0.25069) (f₂ := 0.25103) (l₁ := 0.00009601) (l₂ := 0.00009605)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 6 11 (f₁ := 0.48105) (f₂ := 0.48148) (l₁ := 0.00001031) (l₂ := 0.00001033)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 7 14 (f₁ := 0.24916) (f₂ := 0.2497) (l₁ := 0.000000647) (l₂ := 0.000000649)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    phi_node 8 17 (f₁ := 0.68466) (f₂ := 0.68535) (l₁ := 0.0000000208) (l₂ := 0.0000000209)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-! ### Signs of the trapezoid sum on the edges of a rectangle -/

private lemma trap_eq (a t : ℝ) :
    trap (a + t * I) =
      ((4 * step * (phi 0 + 2 * ∑ n ∈ Finset.range 8, phi (step * (n + 1 : ℕ)) *
        (Real.cosh ((n + 1 : ℕ) * (2 * step * a)) * Real.cos ((n + 1 : ℕ) * (2 * step * t)))) :
          ℝ) : ℂ) +
      ((8 * step * ∑ n ∈ Finset.range 8, phi (step * (n + 1 : ℕ)) *
        (Real.sinh ((n + 1 : ℕ) * (2 * step * a)) * Real.sin ((n + 1 : ℕ) * (2 * step * t))) :
          ℝ) : ℂ) * I := by
  have h : ∀ j : ℕ, cosh (j * (2 * step * (a + t * I))) =
      ((Real.cosh (j * (2 * step * a)) * Real.cos (j * (2 * step * t)) : ℝ) : ℂ) +
        ((Real.sinh (j * (2 * step * a)) * Real.sin (j * (2 * step * t)) : ℝ) : ℂ) * I := by
    intro j
    rw [show (j : ℂ) * (2 * step * (a + t * I)) = ((j * (2 * step * a) : ℝ) : ℂ) +
      ((j * (2 * step * t) : ℝ) : ℂ) * I by push_cast; ring, cosh_add, cosh_mul_I, sinh_mul_I]
    push_cast
    ring
  have hsum : ∑ n ∈ Finset.range 8, (phi (step * (n + 1 : ℕ)) : ℂ) *
      cosh ((n + 1 : ℕ) * (2 * step * (a + t * I))) =
      ((∑ n ∈ Finset.range 8, phi (step * (n + 1 : ℕ)) * (Real.cosh ((n + 1 : ℕ) *
        (2 * step * a)) * Real.cos ((n + 1 : ℕ) * (2 * step * t))) : ℝ) : ℂ) +
      ((∑ n ∈ Finset.range 8, phi (step * (n + 1 : ℕ)) * (Real.sinh ((n + 1 : ℕ) *
        (2 * step * a)) * Real.sin ((n + 1 : ℕ) * (2 * step * t))) : ℝ) : ℂ) * I := by
    rw [ofReal_sum, ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [h]
    push_cast
    ring
  rw [trap, hsum]
  push_cast
  ring

private lemma trap_re (a t : ℝ) :
    (trap (a + t * I)).re = 4 * step * (phi 0 + 2 * ∑ n ∈ Finset.range 8,
      phi (step * (n + 1 : ℕ)) * (Real.cosh ((n + 1 : ℕ) * (2 * step * a)) *
        Real.cos ((n + 1 : ℕ) * (2 * step * t)))) := by
  rw [trap_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

private lemma trap_im (a t : ℝ) :
    (trap (a + t * I)).im = 8 * step * ∑ n ∈ Finset.range 8, phi (step * (n + 1 : ℕ)) *
      (Real.sinh ((n + 1 : ℕ) * (2 * step * a)) * Real.sin ((n + 1 : ℕ) * (2 * step * t))) := by
  rw [trap_eq, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

private lemma two_mul_step_mul_height : 2 * step * height = π / 2 := by
  have := step_pos.ne'
  rw [height]
  field_simp
  norm_num

/-- `sin (j θ) / sin θ` as a polynomial in `cos θ`, for `2 ≤ j ≤ 8`. -/
private lemma sin_natCast_mul (θ : ℝ) :
    Real.sin (2 * θ) = Real.sin θ * (2 * Real.cos θ) ∧
    Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) ∧
    Real.sin (4 * θ) = Real.sin θ * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ) ∧
    Real.sin (5 * θ) = Real.sin θ * (16 * Real.cos θ ^ 4 - 12 * Real.cos θ ^ 2 + 1) ∧
    Real.sin (6 * θ) = Real.sin θ * (32 * Real.cos θ ^ 5 - 32 * Real.cos θ ^ 3 +
      6 * Real.cos θ) ∧
    Real.sin (7 * θ) = Real.sin θ * (64 * Real.cos θ ^ 6 - 80 * Real.cos θ ^ 4 +
      24 * Real.cos θ ^ 2 - 1) ∧
    Real.sin (8 * θ) = Real.sin θ * (128 * Real.cos θ ^ 7 - 192 * Real.cos θ ^ 5 +
      80 * Real.cos θ ^ 3 - 8 * Real.cos θ) := by
  have hrec : ∀ k : ℝ, Real.sin ((k + 2) * θ) =
      2 * Real.cos θ * Real.sin ((k + 1) * θ) - Real.sin (k * θ) := fun k => by
    rw [show (k + 2) * θ = (k + 1) * θ + θ by ring, show k * θ = (k + 1) * θ - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have h2 := hrec 0
  have h3 := hrec 1
  have h4 := hrec 2
  have h5 := hrec 3
  have h6 := hrec 4
  have h7 := hrec 5
  have h8 := hrec 6
  norm_num at h2 h3 h4 h5 h6 h7 h8
  rw [h2] at h3 h4
  rw [h3] at h4 h5
  rw [h4] at h5 h6
  rw [h5] at h6 h7
  rw [h6] at h7 h8
  rw [h7] at h8
  exact ⟨by rw [h2]; ring, by rw [h3]; ring, by rw [h4]; ring, by rw [h5]; ring,
    by rw [h6]; ring, by rw [h7]; ring, by rw [h8]; ring⟩

/-- `sinh (j y) / sinh y` as a polynomial in `cosh y`, for `j = 3, 5, 7`. -/
private lemma sinh_natCast_mul (y : ℝ) :
    Real.sinh (3 * y) = Real.sinh y * (4 * Real.cosh y ^ 2 - 1) ∧
    Real.sinh (5 * y) = Real.sinh y * (16 * Real.cosh y ^ 4 - 12 * Real.cosh y ^ 2 + 1) ∧
    Real.sinh (7 * y) = Real.sinh y * (64 * Real.cosh y ^ 6 - 80 * Real.cosh y ^ 4 +
      24 * Real.cosh y ^ 2 - 1) := by
  have hrec : ∀ k : ℝ, Real.sinh ((k + 2) * y) =
      2 * Real.cosh y * Real.sinh ((k + 1) * y) - Real.sinh (k * y) := fun k => by
    rw [show (k + 2) * y = (k + 1) * y + y by ring, show k * y = (k + 1) * y - y by ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have h2 := hrec 0
  have h3 := hrec 1
  have h4 := hrec 2
  have h5 := hrec 3
  have h6 := hrec 4
  have h7 := hrec 5
  norm_num at h2 h3 h4 h5 h6 h7
  rw [h2] at h3 h4
  rw [h3] at h4 h5
  rw [h4] at h5 h6
  rw [h5] at h6 h7
  rw [h6] at h7
  exact ⟨by rw [h3]; ring, by rw [h5]; ring, by rw [h7]; ring⟩

private lemma sinh_le_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.sinh x ≤ x + x ^ 3 / 5 := by
  have hx : |x| = x := abs_of_nonneg h0
  have h2 := (abs_le.mp (Real.exp_bound (x := x) (by linarith) (n := 4) (by norm_num))).2
  have h3 := (abs_le.mp (Real.exp_bound (x := -x) (by rw [abs_neg]; linarith) (n := 4)
    (by norm_num))).1
  rw [abs_neg] at h3
  norm_num [Finset.sum_range_succ, Nat.factorial, hx] at h2 h3
  rw [Real.sinh_eq]
  nlinarith [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1)]

/-- The right edge, `Re s = 1`: `sin θ` times a polynomial in `cos θ` with positive
coefficients. -/
private lemma le_trap_im_right {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ height) :
    10 / 10 ^ 6 * t ≤ (trap ((1 / 2 : ℝ) + t * I)).im := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * step * t := ⟨_, rfl⟩
  have hθ' : θ = 0.108 * t := by rw [hθ, step]; ring
  have hθ0 : 0 ≤ θ := by rw [hθ']; positivity
  have hθ1 : θ ≤ π / 2 := by
    rw [hθ, ← two_mul_step_mul_height]
    exact mul_le_mul_of_nonneg_left h1 (by linarith [step_pos])
  have hsin : 0.0686 * t ≤ Real.sin θ := by
    have h2 : 0.636 ≤ 2 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
    refine le_trans ?_ (Real.mul_le_sin hθ0 hθ1)
    rw [hθ']
    nlinarith
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  -- the weights of the sines
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j = phi (step * j) * Real.sinh (j * step) :=
    ⟨_, fun _ => rfl⟩
  have hbd : ∀ {j : ℕ} {L U : ℝ}, (j : ℝ) ≤ 9 → 0 ≤ L → phi (step * j) ∈ Icc L U →
      L * (0.054 * j) ≤ c j ∧ c j ≤ U * (0.054 * j + (0.054 * j) ^ 3 / 5) := by
    intro j L U hj hL h
    have h2 : (j : ℝ) * step = 0.054 * j := by rw [step]; ring
    have h3 : (0 : ℝ) ≤ 0.054 * j := by positivity
    have h4 := Real.self_le_sinh_iff.mpr h3
    rw [hc, h2]
    exact ⟨mul_le_mul h.1 h4 h3 (hL.trans h.1),
      mul_le_mul h.2 (sinh_le_cubic h3 (by linarith)) (h3.trans h4) (hL.trans (h.1.trans h.2))⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_nodes
  have c1 := hbd (by norm_num) (by norm_num) p1
  have c2 := hbd (by norm_num) (by norm_num) p2
  have c3 := hbd (by norm_num) (by norm_num) p3
  have c4 := hbd (by norm_num) (by norm_num) p4
  have c5 := hbd (by norm_num) (by norm_num) p5
  have c6 := hbd (by norm_num) (by norm_num) p6
  have c7 := hbd (by norm_num) (by norm_num) p7
  have c8 := hbd (by norm_num) le_rfl p8
  norm_num at c1 c2 c3 c4 c5 c6 c7 c8
  have hsum : (trap ((1 / 2 : ℝ) + t * I)).im = 8 * step * (Real.sin θ *
      ((c 1 - c 3 + c 5 - c 7) + (2 * c 2 - 4 * c 4 + 6 * c 6 - 8 * c 8) * Real.cos θ +
        (4 * c 3 - 12 * c 5 + 24 * c 7) * Real.cos θ ^ 2 +
        (8 * c 4 - 32 * c 6 + 80 * c 8) * Real.cos θ ^ 3 +
        (16 * c 5 - 80 * c 7) * Real.cos θ ^ 4 + (32 * c 6 - 192 * c 8) * Real.cos θ ^ 5 +
        64 * c 7 * Real.cos θ ^ 6 + 128 * c 8 * Real.cos θ ^ 7)) := by
    obtain ⟨e2, e3, e4, e5, e6, e7, e8⟩ := sin_natCast_mul θ
    have h2 : 2 * step * (1 / 2) = step := by ring
    rw [trap_im, ← hθ, h2]
    simp only [← mul_assoc (phi _), ← hc, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul, zero_add]
    rw [e2, e3, e4, e5, e6, e7, e8]
    ring
  have hP : 5 / 10 ^ 4 ≤ (c 1 - c 3 + c 5 - c 7) +
      (2 * c 2 - 4 * c 4 + 6 * c 6 - 8 * c 8) * Real.cos θ +
      (4 * c 3 - 12 * c 5 + 24 * c 7) * Real.cos θ ^ 2 +
      (8 * c 4 - 32 * c 6 + 80 * c 8) * Real.cos θ ^ 3 +
      (16 * c 5 - 80 * c 7) * Real.cos θ ^ 4 + (32 * c 6 - 192 * c 8) * Real.cos θ ^ 5 +
      64 * c 7 * Real.cos θ ^ 6 + 128 * c 8 * Real.cos θ ^ 7 := by
    have k1 := mul_nonneg (show 0 ≤ 2 * c 2 - 4 * c 4 + 6 * c 6 - 8 * c 8 by linarith) hcos
    have k2 := mul_nonneg (show 0 ≤ 4 * c 3 - 12 * c 5 + 24 * c 7 by linarith) (pow_nonneg hcos 2)
    have k3 := mul_nonneg (show 0 ≤ 8 * c 4 - 32 * c 6 + 80 * c 8 by linarith) (pow_nonneg hcos 3)
    have k4 := mul_nonneg (show 0 ≤ 16 * c 5 - 80 * c 7 by linarith) (pow_nonneg hcos 4)
    have k5 := mul_nonneg (show 0 ≤ 32 * c 6 - 192 * c 8 by linarith) (pow_nonneg hcos 5)
    have k6 := mul_nonneg (show 0 ≤ 64 * c 7 by linarith) (pow_nonneg hcos 6)
    have k7 := mul_nonneg (show 0 ≤ 128 * c 8 by linarith) (pow_nonneg hcos 7)
    linarith
  rw [hsum, show 8 * step = 0.432 by norm_num [step]]
  linarith [mul_le_mul hsin hP (by norm_num) (le_trans (by positivity) hsin)]

/-- The top edge, `Im s = height`: only the odd nodes contribute, with alternating signs. -/
private lemma le_trap_im_top {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    10 / 10 ^ 6 * a ≤ (trap (a + height * I)).im := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * step * a := ⟨_, rfl⟩
  have hy' : y = 0.108 * a := by rw [hy, step]; ring
  have hy0 : 0 ≤ y := by rw [hy']; positivity
  have hy1 : y ≤ 0.054 := by rw [hy']; linarith
  have hsinh : y ≤ Real.sinh y := Real.self_le_sinh_iff.mpr hy0
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.cosh y ^ 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC, Real.cosh_sq]; nlinarith [sq_nonneg (Real.sinh y)]
  have hC2 : C ≤ 1.003 := by
    have h2 : Real.sinh y ≤ 0.0541 := by
      have := pow_le_pow_left₀ hy0 hy1 3
      norm_num at this ⊢
      linarith [sinh_le_cubic hy0 (by linarith)]
    rw [hC, Real.cosh_sq]
    nlinarith
  obtain ⟨p1, -, p3, -, p5, -, p7, -⟩ := phi_nodes
  have hsum : (trap (a + height * I)).im = 8 * step * (Real.sinh y *
      (phi (step * (1 : ℕ)) - phi (step * (3 : ℕ)) * (4 * C - 1) +
        phi (step * (5 : ℕ)) * (16 * C ^ 2 - 12 * C + 1) -
        phi (step * (7 : ℕ)) * (64 * C ^ 3 - 80 * C ^ 2 + 24 * C - 1))) := by
    obtain ⟨e2, e3, e4, e5, e6, e7, e8⟩ := sin_natCast_mul (π / 2)
    obtain ⟨f3, f5, f7⟩ := sinh_natCast_mul y
    rw [trap_im, ← hy, two_mul_step_mul_height]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at e2 e3 e4 e5 e6 e7 e8 ⊢
    rw [e2, e3, e4, e5, e6, e7, e8, f3, f5, f7, hC]
    left
    ring
  have u3 : phi (step * (3 : ℕ)) * (4 * C - 1) ≤ 0.1569 * 3.012 :=
    mul_le_mul p3.2 (by linarith) (by linarith) (by norm_num)
  have u5 : 0.01803 * 5 ≤ phi (step * (5 : ℕ)) * (16 * C ^ 2 - 12 * C + 1) :=
    mul_le_mul p5.1 (by nlinarith) (by norm_num) (le_trans (by norm_num) p5.1)
  have u7 : phi (step * (7 : ℕ)) * (64 * C ^ 3 - 80 * C ^ 2 + 24 * C - 1) ≤ 0.000345 * 7.2 := by
    have h2 := mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC2)
    refine mul_le_mul p7.2 ?_ ?_ (by norm_num)
    · nlinarith [mul_nonneg h2 (sub_nonneg.2 hC1)]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC1)) (sub_nonneg.2 hC1),
        mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC1)]
  have h2 := mul_le_mul hsinh (show 0.01 ≤ phi (step * (1 : ℕ)) - phi (step * (3 : ℕ)) *
    (4 * C - 1) + phi (step * (5 : ℕ)) * (16 * C ^ 2 - 12 * C + 1) - phi (step * (7 : ℕ)) *
    (64 * C ^ 3 - 80 * C ^ 2 + 24 * C - 1) by linarith [p1.1]) (by norm_num) (hy0.trans hsinh)
  rw [hsum, show 8 * step = 0.432 by norm_num [step]]
  linarith

/-- At the top of the critical segment the trapezoid sum is negative. -/
private lemma trap_re_height : (trap ((0 : ℝ) + height * I)).re ≤ -(3 / 10 ^ 4) := by
  have hrec : ∀ k : ℝ, Real.cos ((k + 2) * (π / 2)) = -Real.cos (k * (π / 2)) := fun k => by
    rw [show (k + 2) * (π / 2) = k * (π / 2) + π by ring, Real.cos_add_pi]
  have e2 := hrec 0
  have e3 := hrec 1
  have e4 := hrec 2
  have e5 := hrec 3
  have e6 := hrec 4
  have e7 := hrec 5
  have e8 := hrec 6
  norm_num at e2 e3 e4 e5 e6 e7 e8
  obtain ⟨-, p2, -, p4, -, p6, -, p8⟩ := phi_nodes
  rw [trap_re, two_mul_step_mul_height, show 4 * step = 0.216 by norm_num [step]]
  simp only [mul_zero, Real.cosh_zero, one_mul, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at p2 p4 p6 p8 ⊢
  rw [e8, e7, e6, e5, e4, e3, e2]
  linarith [phi_node_zero.2, p2.1, p4.2, p6.1, p8.2]

/-- Low on the critical line the trapezoid sum is positive. -/
private lemma le_trap_re {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2) :
    9 / 10 ^ 2 ≤ (trap ((0 : ℝ) + t * I)).re := by
  have h2 : ∀ {j : ℕ} {L U : ℝ}, (j : ℝ) ≤ 7 → 0 ≤ L → phi (step * j) ∈ Icc L U →
      0 ≤ phi (step * j) * Real.cos (j * (2 * step * t)) := by
    intro j L U hj hL h
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 : (j : ℝ) * (2 * step * t) = j * (0.108 * t) := by rw [step]; ring
    have h4 : (j : ℝ) * (0.108 * t) ≤ 7 * (0.108 * 2) := by gcongr
    refine mul_nonneg (hL.trans h.1) (Real.cos_nonneg_of_mem_Icc ?_)
    rw [h3]
    exact ⟨by linarith [Real.pi_pos, (by positivity : 0 ≤ (j : ℝ) * (0.108 * t))],
      by linarith [Real.pi_gt_d2]⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := phi_nodes
  have c1 := h2 (by norm_num) (by norm_num) p1
  have c2 := h2 (by norm_num) (by norm_num) p2
  have c3 := h2 (by norm_num) (by norm_num) p3
  have c4 := h2 (by norm_num) (by norm_num) p4
  have c5 := h2 (by norm_num) (by norm_num) p5
  have c6 := h2 (by norm_num) (by norm_num) p6
  have c7 := h2 (by norm_num) (by norm_num) p7
  have c8 := mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (((8 : ℕ) : ℝ) * (2 * step * t))) p8.1
  rw [trap_re, show 4 * step = 0.216 by norm_num [step]]
  simp only [mul_zero, Real.cosh_zero, one_mul, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num at p8 c1 c2 c3 c4 c5 c6 c7 c8 ⊢
  linarith [phi_node_zero.1, p8.2]

/-! ### Zeros of `ξ` below the height -/

private lemma riemannXi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [riemannXi, conj_ofNat]
  rcases eq_or_ne s 1 with rfl | h1
  · simp [riemannXi, conj_ofNat]
  rw [riemannXi_eq_mul_completedRiemannZeta (by simpa using h0)
    (fun h => h1 (by simpa using congrArg conj h)),
    riemannXi_eq_mul_completedRiemannZeta h0 h1, completedRiemannZeta_conj]
  simp [conj_ofNat]

private lemma riemannXi_ofReal_im (x : ℝ) : (riemannXi x).im = 0 :=
  conj_eq_iff_im.mp (by rw [← riemannXi_conj, conj_ofReal])

private lemma riemannXi_half_add_im (t : ℝ) : (riemannXi (1 / 2 + t * I)).im = 0 := by
  refine conj_eq_iff_im.mp ?_
  rw [← riemannXi_conj, ← riemannXi_one_sub]
  congr 1
  apply Complex.ext <;> norm_num

private lemma height_mem_Icc : height ∈ Icc 14 15 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  rw [height, show 4 * step = 0.216 by norm_num [step]]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- The error of the trapezoid rule. -/
private noncomputable def err (w : ℂ) : ℂ := trap w - riemannXi (1 / 2 + w)

private lemma differentiable_riemannXi_half_add :
    Differentiable ℂ fun w : ℂ => riemannXi (1 / 2 + w) :=
  differentiable_riemannXi.comp (by fun_prop)

private lemma differentiable_err : Differentiable ℂ err := by
  have h1 : Differentiable ℂ trap := by unfold trap; fun_prop
  exact h1.sub differentiable_riemannXi_half_add

private lemma convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage reLm).inter (ht.linear_preimage imLm)

private lemma add_mul_I_mem {s t : Set ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ t) :
    (a + b * I : ℂ) ∈ s ×ℂ t := by
  simpa [mem_reProdIm] using And.intro ha hb

/-- The error varies slowly on the rectangle to the right of the critical segment. -/
private lemma norm_err_sub_le {w z : ℂ} (hw : w ∈ Icc 0 (1 / 2) ×ℂ Icc 0 height)
    (hz : z ∈ Icc 0 (1 / 2) ×ℂ Icc 0 height) : ‖err z - err w‖ ≤ 8 / 10 ^ 6 * ‖z - w‖ := by
  refine (convex_reProdIm (convex_Icc _ _) (convex_Icc _ _)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => differentiable_err x) (fun x hx => ?_) hw hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1 / 4) (C := 2 / 10 ^ 6)
    (by norm_num) differentiable_err.diffContOnCl fun z hz => ?_).trans (by norm_num)
  rw [mem_sphere, dist_eq] at hz
  have h5 := abs_le.mp ((abs_re_le_norm (z - x)).trans hz.le)
  have h6 := abs_le.mp ((abs_im_le_norm (z - x)).trans hz.le)
  rw [sub_re] at h5
  rw [sub_im] at h6
  exact norm_trap_sub_le (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith [height_mem_Icc.1], by linarith⟩)

/-- The right edge of the rectangle. -/
private lemma le_riemannXi_im_right {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ height) :
    2 / 10 ^ 6 * t ≤ (riemannXi (1 / 2 + ((1 / 2 : ℝ) + t * I))).im := by
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have h2 := norm_err_sub_le (add_mul_I_mem ha ⟨le_rfl, h0.trans h1⟩) (add_mul_I_mem ha ⟨h0, h1⟩)
  rw [ofReal_zero, zero_mul, add_zero, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg h0] at h2
  have h3 := (abs_le.mp ((abs_im_le_norm _).trans h2)).2
  have h4 : (err (1 / 2 : ℝ)).im = 0 := by
    have h5 := trap_im (1 / 2) 0
    simp only [mul_zero, Real.sin_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
      add_zero] at h5
    rw [err, sub_im, h5, show 1 / 2 + ((1 / 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by push_cast; norm_num,
      riemannXi_ofReal_im, sub_zero]
  rw [sub_im, h4, sub_zero, err, sub_im] at h3
  linarith [le_trap_im_right h0 h1]

/-- The top edge of the rectangle. -/
private lemma le_riemannXi_im_top {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    2 / 10 ^ 6 * a ≤ (riemannXi (1 / 2 + (a + height * I))).im := by
  have ht : height ∈ Icc 0 height := ⟨by linarith [height_mem_Icc.1], le_rfl⟩
  have h2 := norm_err_sub_le (add_mul_I_mem ⟨le_rfl, h0.trans h1⟩ ht) (add_mul_I_mem ⟨h0, h1⟩ ht)
  rw [add_sub_add_right_eq_sub, ofReal_zero, sub_zero, norm_real, Real.norm_of_nonneg h0] at h2
  have h3 := (abs_le.mp ((abs_im_le_norm _).trans h2)).2
  have h4 : (err (0 + height * I)).im = 0 := by
    have h5 := trap_im 0 height
    simp only [mul_zero, Real.sinh_zero, zero_mul, Finset.sum_const_zero, ofReal_zero] at h5
    rw [err, sub_im, h5, zero_add, riemannXi_half_add_im, sub_zero]
  rw [sub_im, h4, sub_zero, err, sub_im] at h3
  linarith [le_trap_im_top h0 h1]

/-- **No zero of `ξ` off the critical line below the height:** `ξ(1/2 + w) ≠ 0` for
`0 < Re w < 1/2` and `0 < Im w < height`. -/
private lemma riemannXi_ne_zero_of_mem {w : ℂ} (hw : w ∈ Ioo 0 (1 / 2) ×ℂ Ioo 0 height) :
    riemannXi (1 / 2 + w) ≠ 0 := by
  -- `|exp (i ξ)| = exp (-Im ξ)` is at most `1` on the boundary of the rectangle
  intro h0
  have hpos : 0 < height := by linarith [height_mem_Icc.1]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  set U : Set ℂ := Ioo 0 (1 / 2) ×ℂ Ioo 0 height with hU
  set f : ℂ → ℂ := fun z => cexp (I * riemannXi (1 / 2 + z)) with hf
  have hnorm : ∀ z, ‖f z‖ = Real.exp (-(riemannXi (1 / 2 + z)).im) := fun z => by
    simp [hf, norm_exp]
  have hfd : DiffContOnCl ℂ f U :=
    (differentiable_riemannXi_half_add.const_mul I).cexp.diffContOnCl
  have hfr : ∀ z ∈ frontier U, ‖f z‖ ≤ 1 := fun z hz => by
    rw [hnorm, Real.exp_le_one_iff, neg_nonpos, ← re_add_im z]
    rw [hU, frontier_reProdIm, closure_Ioo hhalf.ne, closure_Ioo hpos.ne, frontier_Ioo hpos,
      frontier_Ioo hhalf] at hz
    rcases hz with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨h3 | h3, h1, h2⟩
    · rw [h3, show 1 / 2 + ((z.re : ℂ) + ((0 : ℝ) : ℂ) * I) = ((1 / 2 + z.re : ℝ) : ℂ) by
        push_cast; ring, riemannXi_ofReal_im]
    · rw [mem_singleton_iff.mp h3]
      exact le_trans (by positivity) (le_riemannXi_im_top h1 h2)
    · rw [h3, ofReal_zero, zero_add, riemannXi_half_add_im]
    · rw [mem_singleton_iff.mp h3]
      exact le_trans (by positivity) (le_riemannXi_im_right h1 h2)
  have hw1 : ‖f w‖ = 1 := by rw [hnorm, h0]; simp
  have hmax : IsMaxOn (norm ∘ f) U w := fun z hz => by
    simpa [hw1] using norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hfd hfr (subset_closure hz)
  have hz : (((1 / 2 : ℝ) : ℂ) + height * I) ∈ closure U := by
    rw [hU, closure_reProdIm, closure_Ioo hhalf.ne, closure_Ioo hpos.ne]
    exact add_mul_I_mem ⟨hhalf.le, le_rfl⟩ ⟨hpos.le, le_rfl⟩
  have h1 := norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_reProdIm (convex_Ioo _ _) (convex_Ioo _ _)).isPreconnected
    (isOpen_Ioo.reProdIm isOpen_Ioo) hfd hw hmax hz
  rw [Function.comp_apply, Function.const_apply, hw1, hnorm, Real.exp_eq_one_iff] at h1
  linarith [le_riemannXi_im_right hpos.le le_rfl]

/-- `ζ` and `ξ` have the same zeros off the real axis. -/
private lemma riemannZeta_eq_zero_iff {s : ℂ} (hs : s.im ≠ 0) :
    riemannZeta s = 0 ↔ riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hG : Gammaℝ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    simp [hn] at hs
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0]
  simp [hG, h0, sub_ne_zero.mpr h1]

/-- **The lowest zero of `ζ` in the upper half-plane lies on the critical line.** -/
private lemma exists_isLowestPositiveZetaZeroOrdinate :
    ∃ γ : ℝ, IsLowestPositiveZetaZeroOrdinate γ := by
  have hh := height_mem_Icc.1
  have hcont : Continuous fun t : ℝ => riemannXi (1 / 2 + t * I) :=
    differentiable_riemannXi.continuous.comp (by fun_prop)
  have herr : ∀ t : ℝ, 0 ≤ t → t ≤ height →
      |(trap ((0 : ℝ) + t * I)).re - (riemannXi (1 / 2 + t * I)).re| ≤ 2 / 10 ^ 6 := by
    intro t h0 h1
    have h2 := norm_trap_sub_le (w := (0 : ℝ) + t * I) (by norm_num) (by norm_num)
      (by simp [abs_of_nonneg h0]; linarith)
    rw [← sub_re]
    exact (abs_re_le_norm _).trans (by simpa using h2)
  have hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → 0 < (riemannXi (1 / 2 + t * I)).re := fun t h0 h1 => by
    linarith [le_trap_re h0 h1, (abs_le.mp (herr t h0 (by linarith))).2]
  have htop : (riemannXi (1 / 2 + height * I)).re < 0 := by
    linarith [trap_re_height, (abs_le.mp (herr height (by linarith) le_rfl)).1]
  -- the zeros on the critical segment form a nonempty compact set
  obtain ⟨γ, ⟨⟨hγ0, hγ1⟩, hγξ⟩, hγmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hcont continuous_const) :
      IsCompact (Icc 0 height ∩ {t : ℝ | riemannXi (1 / 2 + t * I) = 0})).exists_isLeast (by
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ height)
          (continuous_re.comp hcont).continuousOn
          (show (0 : ℝ) ∈ _ from ⟨htop.le, (hlow 0 le_rfl (by norm_num)).le⟩)
        exact ⟨t, ht, Complex.ext (by simpa using ht0) (by simpa using riemannXi_half_add_im t)⟩)
  rw [mem_ofPred_eq] at hγξ
  have hγ2 : 2 ≤ γ := by
    by_contra! h
    have h1 := hlow γ hγ0 h.le
    rw [hγξ] at h1
    simp at h1
  refine ⟨γ, hγ2, ?_, fun s hs him => ?_⟩
  · rw [riemannZeta_eq_zero_iff (by simp; linarith), show Complex.mk (1 / 2) γ = 1 / 2 + γ * I by
      apply Complex.ext <;> simp]
    exact hγξ
  · by_contra! hlt
    have hξ : riemannXi s = 0 := (riemannZeta_eq_zero_iff him.ne').mp hs
    obtain ⟨hr0, hr1⟩ := riemannXi_mem_strip hξ
    have hoff : ∀ z : ℂ, riemannXi z = 0 → 1 / 2 < z.re → z.re < 1 → z.im = s.im → False :=
      fun z hz h1 h2 h3 => riemannXi_ne_zero_of_mem (w := z - 1 / 2)
        ⟨⟨by norm_num; linarith, by norm_num; linarith⟩, by norm_num [h3, him],
          by norm_num [h3]; linarith⟩ (by rwa [add_sub_cancel])
    rcases lt_trichotomy s.re (1 / 2) with h | h | h
    · -- reflect in the critical line
      refine hoff (1 - conj s) ?_ ?_ ?_ (by simp)
      · rw [riemannXi_one_sub, riemannXi_conj, hξ, map_zero]
      · simp; linarith
      · simp; linarith
    · refine absurd (hγmin ⟨⟨him.le, by linarith⟩, ?_⟩) (not_le.mpr hlt)
      rwa [mem_ofPred_eq, show (1 / 2 + s.im * I : ℂ) = s by apply Complex.ext <;> simp [h]]
    · exact hoff s hξ h hr1 rfl

/-! ### The lower bound -/

open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted in
/-- The classical zero-free region gives an admissible constant. -/
private lemma admissibleConstants_nonempty : admissibleConstants.Nonempty := by
  obtain ⟨c, hc, h⟩ := riemannZeta_ne_zero_of_classical_zero_free_region
  refine ⟨2 / c, by positivity, fun s ⟨h1, h2⟩ => h s ?_ (lt_of_le_of_lt ?_ h2)⟩
  · rintro rfl
    norm_num at h1
  · have h3 : 0 < Real.log |s.im| := Real.log_pos (by linarith)
    have h4 : Real.log (2 + |s.im|) ≤ 2 * Real.log |s.im| := by
      have h5 := Real.log_pow |s.im| 2
      push_cast at h5
      rw [← h5]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h5 : 1 / (2 / c * Real.log |s.im|) ≤ c / Real.log (2 + |s.im|) := by
      rw [show 1 / (2 / c * Real.log |s.im|) = c / (2 * Real.log |s.im|) by field_simp]
      exact div_le_div_of_nonneg_left hc.le (Real.log_pos (by linarith)) h4
    rw [classicalZeroFreeThreshold]
    linarith

/--
The statement that for some `γ₁` with `IsLowestPositiveZetaZeroOrdinate γ₁` (`2 ≤ γ₁`,
`riemannZeta (Complex.mk (1 / 2) γ₁) = 0`, and `γ₁ ≤ s.im` for every zero `s` with `0 < s.im`),
`2 / log γ₁ ≤ classicalZeroFreeRegionConstant` (`lowerBound_lowestZero_unconditional`).

The catalogue Optimization Constants in Mathematics lists, for its constant C₈, the lower bound
2/log γ₁ ≈ 0.755106 with the comment: "Unconditional: γ1 = 14.1347… is the ordinate of the lowest
zero of ζ, and that zero has σ = 1/2, so any admissible R must satisfy 1/2 ≤ 1 − 1/(R log γ1)."

Source: Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems),
constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`,
https://github.com/teorth/optimizationproblems, known lower bounds.
-/
theorem lowerBound_lowestZero_unconditional_holds : lowerBound_lowestZero_unconditional := by
  obtain ⟨γ, hγ⟩ := exists_isLowestPositiveZetaZeroOrdinate
  refine ⟨γ, hγ, le_csInf admissibleConstants_nonempty fun R ⟨hR, hz⟩ => ?_⟩
  obtain ⟨h2, h0, -⟩ := hγ
  have hlog : 0 < Real.log γ := Real.log_pos (by linarith)
  have h1 : ¬ InClassicalZeroFreeRegion R (Complex.mk (1 / 2) γ) := fun h => hz _ h h0
  rw [InClassicalZeroFreeRegion, abs_of_pos (by linarith : 0 < (Complex.mk (1 / 2) γ).im),
    not_and, not_lt, classicalZeroFreeThreshold] at h1
  have h3 : 1 / (R * Real.log γ) ≤ 1 / 2 := by linarith [h1 h2]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h3
  rw [div_le_iff₀ hlog]
  linarith

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
