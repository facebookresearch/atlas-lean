/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Set.Prod
public import MathlibExt.NumberTheory.PerrinZeroUnique
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.NumberTheory.DiophantineApproximation.BakerDavenportAbsolute
import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
public import MathlibExt.NumberTheory.Height.Absolute
import MathlibExt.NumberTheory.Height.LogHeightAlgebraMap

/-!
# Negative-index Perrin numbers equal to plus or minus a negative-index Perrin square
-/

/-
# The roots of the Perrin cubic and the backward Perrin sequence
-/

namespace MetaMathlibExt.PerrinNegSq

open Complex

section

private theorem exists_root : ∃ a : ℝ, 13247 / 10000 < a ∧ a < 13248 / 10000 ∧ a ^ 3 = a + 1 := by
  have hf : Continuous (fun x : ℝ => x ^ 3 - x - 1) := by fun_prop
  obtain ⟨a, ha, hz⟩ := intermediate_value_Icc (a := (13247 / 10000 : ℝ)) (b := 13248 / 10000)
    (by norm_num) hf.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  simp only at hz
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, by linarith⟩ <;>
    rintro rfl <;> norm_num at hz

/-- The positive real root of $X^3-X-1$. -/
public noncomputable def ra : ℝ := Classical.choose exists_root

/-- The real Perrin root exceeds $13247/10000$. -/
public theorem ra_gt : 13247 / 10000 < ra := (Classical.choose_spec exists_root).1

/-- The real Perrin root satisfies $x^3=x+1$. -/
public theorem ra_cube : ra ^ 3 = ra + 1 := (Classical.choose_spec exists_root).2.2

/-- The real Perrin root exceeds one. -/
public theorem one_lt_ra : 1 < ra := by linarith [ra_gt]

/-- The real Perrin root is positive. -/
public theorem ra_pos : 0 < ra := by linarith [ra_gt]

-- Rational brackets for the real root are certified by the sign of the cubic.
private theorem ra_bracket {lo hi : ℝ} (hlo1 : 1 ≤ lo) (hlo : lo ^ 3 - lo - 1 < 0) (hhi1 : 1 ≤ hi)
    (hhi : 0 < hi ^ 3 - hi - 1) : lo < ra ∧ ra < hi := by
  have h1 := one_lt_ra
  have hc := ra_cube
  constructor
  · by_contra! h
    have hp : 0 ≤ lo ^ 2 + lo * ra + ra ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h) hp]
  · by_contra! h
    have hp : 0 ≤ ra ^ 2 + ra * hi + hi ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h) hp]

private theorem ra_sq_sub_one : ra ^ 2 - 1 = ra⁻¹ := by
  have := ra_pos
  field_simp
  nlinarith [ra_cube]

-- The imaginary part of the complex roots.
private noncomputable def ry : ℝ := Real.sqrt (3 * ra ^ 2 - 4) / 2

private theorem three_ra_sq_sub_four_pos : 0 < 3 * ra ^ 2 - 4 := by nlinarith [ra_gt]

private theorem ry_sq : ry ^ 2 = (3 * ra ^ 2 - 4) / 4 := by
  have h := Real.sq_sqrt three_ra_sq_sub_four_pos.le
  unfold ry
  rw [div_pow, h]
  norm_num

private theorem ry_pos : 0 < ry := by
  unfold ry
  have := Real.sqrt_pos.2 three_ra_sq_sub_four_pos
  positivity

/-- The root of $X^3-X-1$ with positive imaginary part. -/
public noncomputable def rb : ℂ := ⟨-ra / 2, ry⟩

/-- The root of $X^3-X-1$ with negative imaginary part. -/
public noncomputable def rc : ℂ := ⟨-ra / 2, -ry⟩

private theorem rb_def : rb = ⟨-ra / 2, ry⟩ := rfl

private theorem rc_def : rc = ⟨-ra / 2, -ry⟩ := rfl

private theorem ry_def : ry = Real.sqrt (3 * ra ^ 2 - 4) / 2 := rfl

private theorem rc_eq_conj : rc = (starRingEnd ℂ) rb := by
  apply Complex.ext <;> simp [rb, rc]

/-- The three Perrin roots sum to zero. -/
public theorem sum_roots : (ra : ℂ) + rb + rc = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, rb, rc]
    ring
  · simp [rb, rc]

private theorem rb_mul_rc : rb * rc = ((ra ^ 2 - 1 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, rb, rc]
    nlinarith [ry_sq]
  · simp only [Complex.mul_im, Complex.ofReal_im, rb, rc]
    ring

/-- The sum of the three pairwise products of the Perrin roots is $-1$. -/
public theorem pair_roots : (ra : ℂ) * rb + rb * rc + rc * ra = -1 := by
  have h : (ra : ℂ) * rb + rb * rc + rc * ra = ra * (rb + rc) + rb * rc := by ring
  rw [h, rb_mul_rc, show rb + rc = -(ra : ℂ) by linear_combination sum_roots]
  push_cast
  ring

/-- The three Perrin roots have product one. -/
public theorem prod_roots : (ra : ℂ) * rb * rc = 1 := by
  rw [mul_assoc, rb_mul_rc, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  nlinarith [ra_cube]

private theorem ra_ne_zero' : (ra : ℂ) ≠ 0 := by exact_mod_cast ra_pos.ne'

/-- The Perrin root with positive imaginary part is nonzero. -/
public theorem rb_ne_zero : rb ≠ 0 := fun h => ry_pos.ne' (congrArg Complex.im h)

/-- The Perrin root with negative imaginary part is nonzero. -/
public theorem rc_ne_zero : rc ≠ 0 :=
  rc_eq_conj.trans_ne ((map_ne_zero (starRingEnd ℂ)).mpr rb_ne_zero)

private theorem root_cube_of_vieta {x y z : ℂ} (s : x + y + z = 0) (t : x * y + y * z + z * x = -1)
    (p : x * y * z = 1) : x ^ 3 = x + 1 := by
  linear_combination x ^ 2 * s - x * t + p

private theorem rb_cube : rb ^ 3 = rb + 1 :=
  root_cube_of_vieta (x := rb) (y := rc) (z := ra) (by linear_combination sum_roots)
    (by linear_combination pair_roots) (by linear_combination prod_roots)

private theorem rc_cube : rc ^ 3 = rc + 1 :=
  root_cube_of_vieta (x := rc) (y := ra) (z := rb) (by linear_combination sum_roots)
    (by linear_combination pair_roots) (by linear_combination prod_roots)

private theorem normSq_rb : Complex.normSq rb = ra ^ 2 - 1 := by
  simp [Complex.normSq_apply, rb]
  nlinarith [ry_sq]

/-- The positive square root of the real Perrin root. -/
public noncomputable def sa : ℝ := Real.sqrt ra

/-- The square root of the real Perrin root is positive. -/
public theorem sa_pos : 0 < sa := Real.sqrt_pos.2 ra_pos

private theorem sa_sq : sa ^ 2 = ra := Real.sq_sqrt ra_pos.le

/-- The square root of the real Perrin root exceeds one. -/
public theorem one_lt_sa : 1 < sa := by
  exact lt_of_not_ge fun h => one_lt_ra.not_ge (sa_sq ▸ pow_le_one₀ sa_pos.le h : ra ≤ 1)

/-- The Perrin root with positive imaginary part has modulus $1/\sqrt{\mathrm{ra}}$. -/
public theorem norm_rb : ‖rb‖ = sa⁻¹ := by
  have h : ‖rb‖ ^ 2 = (sa⁻¹) ^ 2 := by
    rw [Complex.sq_norm, normSq_rb, ra_sq_sub_one, inv_pow, sa_sq]
  have := sa_pos
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_pos.2 sa_pos).le).1 h

/-- The Perrin root with negative imaginary part has modulus $1/\sqrt{\mathrm{ra}}$. -/
public theorem norm_rc : ‖rc‖ = sa⁻¹ := by
  rw [rc_eq_conj, Complex.norm_conj, norm_rb]

/-- The reciprocal of the Perrin root with positive imaginary part. -/
@[expose] public noncomputable def dl : ℂ := rb⁻¹

/-- The quotient `rc / rb` of the two nonreal Perrin roots. -/
@[expose] public noncomputable def xi : ℂ := rc / rb

/-- The number `dl` equals the reciprocal of `rb`. -/
public theorem dl_def : dl = rb⁻¹ := rfl

/-- The number `xi` equals `rc / rb`. -/
public theorem xi_def : xi = rc / rb := rfl

private theorem dl_ne_zero : dl ≠ 0 := inv_ne_zero rb_ne_zero

/-- The complex conjugate of `dl` equals the reciprocal of `rc`. -/
public theorem conj_dl : (starRingEnd ℂ) dl = rc⁻¹ := by
  rw [dl, map_inv₀, ← rc_eq_conj]

private theorem norm_dl : ‖dl‖ = sa := by
  rw [dl, norm_inv, norm_rb, inv_inv]

/-- The complex conjugate of `dl` has modulus `sa`. -/
public theorem norm_conj_dl : ‖(starRingEnd ℂ) dl‖ = sa := by
  rw [Complex.norm_conj, norm_dl]

/-- The quotient `xi` of the nonreal Perrin roots has modulus one. -/
public theorem norm_xi : ‖xi‖ = 1 := by
  rw [xi, norm_div, norm_rb, norm_rc, div_self (inv_ne_zero sa_pos.ne')]

private theorem xi_ne_zero : xi ≠ 0 := div_ne_zero rc_ne_zero rb_ne_zero

private theorem dl_eq_xi_mul : dl = xi * (starRingEnd ℂ) dl := by
  rw [conj_dl, dl, xi]
  field_simp [rb_ne_zero, rc_ne_zero]

-- Newton's identity for the power sums of three numbers.
private theorem power_sum_step (x y z : ℂ) (k : ℕ) :
    x ^ (k + 3) + y ^ (k + 3) + z ^ (k + 3) =
      (x + y + z) * (x ^ (k + 2) + y ^ (k + 2) + z ^ (k + 2)) -
        (x * y + y * z + z * x) * (x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1)) +
          x * y * z * (x ^ k + y ^ k + z ^ k) := by
  ring

private theorem perrinSequence_eq (k : ℕ) :
    (perrinSequence k : ℂ) = (ra : ℂ) ^ k + rb ^ k + rc ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num [perrinSequence]
    | 1 => simpa [perrinSequence] using sum_roots.symm
    | 2 =>
      have h : (ra : ℂ) ^ 2 + rb ^ 2 + rc ^ 2 =
          (ra + rb + rc) ^ 2 - 2 * (ra * rb + rb * rc + rc * ra) := by ring
      rw [h, sum_roots, pair_roots]
      norm_num [perrinSequence]
    | j + 3 =>
      rw [perrinSequence.eq_4, power_sum_step, sum_roots, pair_roots, prod_roots,
        ← ih (j + 1) (by omega), ← ih j (by omega)]
      push_cast
      ring

/-- For natural $k$, the Perrin term at index $-k$ is the sum of the $k$th powers of the three
reciprocal roots. -/
public theorem perrinNeg_eq (k : ℕ) :
    (perrinNeg k : ℂ) = ((ra : ℂ)⁻¹) ^ k + dl ^ k + ((starRingEnd ℂ) dl) ^ k := by
  rw [conj_dl, dl]
  have h0 := ra_ne_zero'
  have h1 := rb_ne_zero
  have h2 := rc_ne_zero
  have hs : (ra : ℂ)⁻¹ + rb⁻¹ + rc⁻¹ = -1 := by
    have e : (ra : ℂ)⁻¹ + rb⁻¹ + rc⁻¹ =
        ((ra : ℂ) * rb + rb * rc + rc * ra) / ((ra : ℂ) * rb * rc) := by
      field_simp
      ring
    rw [e, pair_roots, prod_roots]
    norm_num
  have ht : (ra : ℂ)⁻¹ * rb⁻¹ + rb⁻¹ * rc⁻¹ + rc⁻¹ * (ra : ℂ)⁻¹ = 0 := by
    have e : (ra : ℂ)⁻¹ * rb⁻¹ + rb⁻¹ * rc⁻¹ + rc⁻¹ * (ra : ℂ)⁻¹ =
        ((ra : ℂ) + rb + rc) / ((ra : ℂ) * rb * rc) := by
      field_simp
      ring
    rw [e, sum_roots, zero_div]
  have hp : (ra : ℂ)⁻¹ * rb⁻¹ * rc⁻¹ = 1 := by
    rw [← mul_inv, ← mul_inv, prod_roots, inv_one]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num [perrinNeg]
    | 1 => simpa [perrinNeg] using hs.symm
    | 2 =>
      have h : ((ra : ℂ)⁻¹) ^ 2 + rb⁻¹ ^ 2 + rc⁻¹ ^ 2 =
          ((ra : ℂ)⁻¹ + rb⁻¹ + rc⁻¹) ^ 2 -
            2 * ((ra : ℂ)⁻¹ * rb⁻¹ + rb⁻¹ * rc⁻¹ + rc⁻¹ * (ra : ℂ)⁻¹) := by ring
      rw [h, hs, ht]
      norm_num [perrinNeg]
    | j + 3 =>
      rw [perrinNeg.eq_4, power_sum_step, hs, ht, hp, ← ih j (by omega),
        ← ih (j + 2) (by omega)]
      push_cast
      ring

/-- For natural $k$, subtracting the $k$th power of the reciprocal real root from the Perrin term
at index $-k$ gives $\overline{\mathrm{dl}}^k(\mathrm{xi}^k+1)$. -/
public theorem perrinNeg_sub (k : ℕ) :
    (perrinNeg k : ℂ) - ((ra : ℂ)⁻¹) ^ k = ((starRingEnd ℂ) dl) ^ k * (xi ^ k + 1) := by
  rw [perrinNeg_eq]
  have h : dl ^ k = xi ^ k * ((starRingEnd ℂ) dl) ^ k := by
    rw [← mul_pow, ← dl_eq_xi_mul]
  rw [h]
  ring

private theorem abs_perrinNeg_le (k : ℕ) : |(perrinNeg k : ℝ)| ≤ 2 * sa ^ k + ra⁻¹ ^ k := by
  have h := perrinNeg_eq k
  have hn : ‖(perrinNeg k : ℂ)‖ ≤ ‖((ra : ℂ)⁻¹) ^ k‖ + ‖dl ^ k‖ + ‖((starRingEnd ℂ) dl) ^ k‖ := by
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_pow, norm_pow, norm_pow, norm_dl, norm_conj_dl, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ra_pos] at hn
  have he : ‖(perrinNeg k : ℂ)‖ = |(perrinNeg k : ℝ)| := by
    rw [show ((perrinNeg k : ℤ) : ℂ) = (((perrinNeg k : ℤ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [he, inv_pow] at hn
  rw [inv_pow]
  linarith

private theorem abs_perrinNeg_ge (k : ℕ) :
    sa ^ k * ‖xi ^ k + 1‖ - ra⁻¹ ^ k ≤ |(perrinNeg k : ℝ)| := by
  have h := perrinNeg_sub k
  have hn : ‖((starRingEnd ℂ) dl) ^ k * (xi ^ k + 1)‖ ≤
      ‖(perrinNeg k : ℂ)‖ + ‖((ra : ℂ)⁻¹) ^ k‖ := by
    rw [← h]
    exact norm_sub_le _ _
  rw [norm_mul, norm_pow, norm_conj_dl, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ra_pos] at hn
  have he : ‖(perrinNeg k : ℂ)‖ = |(perrinNeg k : ℝ)| := by
    rw [show ((perrinNeg k : ℤ) : ℂ) = (((perrinNeg k : ℤ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [he] at hn
  rw [inv_pow]
  rw [inv_pow] at hn
  linarith

end

end MetaMathlibExt.PerrinNegSq

/-
# Absolute logarithmic heights inside a number field
-/

namespace MetaMathlibExt.PerrinNegSq

open NumberField IntermediateField

section

variable {K : Type*} [Field K] [NumberField K]

private theorem finrank_pos_real : (0 : ℝ) < Module.finrank ℚ K := by
  exact_mod_cast Module.finrank_pos

-- The absolute height of an element of a number field, through the height in that field.
private theorem absLogHeight₁_eq (x : K) :
    absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  unfold absLogHeight₁ absMulHeight₁
  rw [dite_eq_left hx]
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : NumberField ℚ⟮x⟯ := {}
  have hg : algebraMap ℚ⟮x⟯ K (IntermediateField.AdjoinSimple.gen ℚ x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ x
  have hpos : 0 < Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) :=
    Height.mulHeight₁_pos _
  rw [Real.log_rpow hpos]
  have h1 : Height.logHeight₁ x = (Module.finrank ℚ⟮x⟯ K : ℝ) *
      Height.logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) := by
    conv_lhs => rw [← hg]
    rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight]
    have := Height.logHeight_algebraMap (K := ℚ⟮x⟯) (L := K)
      ![IntermediateField.AdjoinSimple.gen ℚ x, 1]
    convert this using 2
    ext i
    fin_cases i <;> simp
  have h2 : (Module.finrank ℚ K : ℝ) = Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ⟮x⟯ K := by
    rw [← Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K]
    push_cast
    ring
  have hE : (0 : ℝ) < Module.finrank ℚ ℚ⟮x⟯ := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < Module.finrank ℚ⟮x⟯ K := by exact_mod_cast Module.finrank_pos
  rw [h1, h2, Height.logHeight₁_eq_log_mulHeight₁]
  field_simp

/-- In a number field the absolute logarithmic height of a product is at most the sum of the two
heights. -/
public theorem absLogHeight₁_mul_le (x y : K) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, absLogHeight₁_eq, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_pos_real.le

/-- In a number field the absolute logarithmic height of a sum is at most the sum of the two
heights plus $\log 2$. -/
public theorem absLogHeight₁_add_le (x y : K) :
    absLogHeight₁ (x + y) ≤ absLogHeight₁ x + absLogHeight₁ y + Real.log 2 := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, absLogHeight₁_eq]
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have hd := finrank_pos_real (K := K)
  have h' := div_le_div_of_nonneg_right h hd.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hd.ne'] at h'
  linarith

private theorem absLogHeight₁_neg (x : K) : absLogHeight₁ (-x) = absLogHeight₁ x := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, Height.logHeight₁_neg]

/-- In a number field the absolute logarithmic height of a difference is at most the sum of the
two heights plus $\log 2$. -/
public theorem absLogHeight₁_sub_le (x y : K) :
    absLogHeight₁ (x - y) ≤ absLogHeight₁ x + absLogHeight₁ y + Real.log 2 := by
  rw [sub_eq_add_neg, ← absLogHeight₁_neg y]
  exact absLogHeight₁_add_le x (-y)

private theorem absLogHeight₁_inv (x : K) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, Height.logHeight₁_inv]

private theorem absLogHeight₁_div_le (x y : K) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  rw [div_eq_mul_inv, ← absLogHeight₁_inv y]
  exact absLogHeight₁_mul_le x y⁻¹

/-- In a number field the absolute logarithmic height of a natural power is the exponent times the
height of its base. -/
public theorem absLogHeight₁_pow (x : K) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, Height.logHeight₁_pow, mul_div_assoc]

/-- In a number field the absolute logarithmic height of an integer power is the absolute value of
the exponent times the height of its base. -/
public theorem absLogHeight₁_zpow (x : K) (n : ℤ) :
    absLogHeight₁ (x ^ n) = n.natAbs * absLogHeight₁ x := by
  rw [absLogHeight₁_eq, absLogHeight₁_eq, Height.logHeight₁_zpow, mul_div_assoc]

/-- In a number field the absolute logarithmic height of one is zero. -/
public theorem absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  rw [absLogHeight₁_eq, Height.logHeight₁_one, zero_div]

private theorem absLogHeight₁_neg_one : absLogHeight₁ (-1 : K) = 0 := by
  rw [absLogHeight₁_neg, absLogHeight₁_one]

-- A complex root of `X ^ 3 - X - 1` has modulus below `1.3248`.
private theorem norm_le_of_cube {z : ℂ} (hz : z ^ 3 = z + 1) : ‖z‖ ≤ 13248 / 10000 := by
  by_contra! h
  have h1 : ‖z‖ ^ 3 = ‖z + 1‖ := by rw [← norm_pow, hz]
  have h2 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
  have hp : 0 < ‖z‖ ^ 2 + 13248 / 10000 * ‖z‖ + (13248 / 10000) ^ 2 - 1 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 h) hp]

/-- In any number field a root of $X^3-X-1$ has absolute logarithmic height at most
$\log(13248/10000)$. -/
public theorem absLogHeight₁_le_of_cube {x : K} (hx : x ^ 3 = x + 1) :
    absLogHeight₁ x ≤ Real.log (13248 / 10000) := by
  have hint : IsIntegral ℤ x := by
    refine ⟨Polynomial.X ^ 3 - Polynomial.X - 1, ?_, ?_⟩
    · have : (Polynomial.X ^ 3 - Polynomial.X - 1 : Polynomial ℤ) =
          Polynomial.X ^ 3 - (Polynomial.X + Polynomial.C 1) := by
        simp [sub_sub]
      rw [this]
      exact Polynomial.monic_X_pow_sub (by
        rw [Polynomial.degree_add_C (by simp)]
        simp)
    · simp [hx]
  have hlog : 0 ≤ Real.log (13248 / 10000 : ℝ) := Real.log_nonneg (by norm_num)
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)]
    have h := FinitePlace.norm_le_one (K := K) (R := 𝓞 K) (v := FinitePlace.maximalIdeal v)
      ⟨x, hint⟩
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ v : InfinitePlace K, Real.posLog (v x) ≤ Real.log (13248 / 10000) := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq v x]
    have hz : (v.embedding x) ^ 3 = v.embedding x + 1 := by
      rw [← map_pow, hx, map_add, map_one]
    have hb := norm_le_of_cube hz
    unfold Real.posLog
    apply max_le hlog
    rcases (norm_nonneg (v.embedding x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]
      exact hlog
    · exact Real.log_le_log h0 hb
  have hsum : Height.logHeight₁ x ≤ Module.finrank ℚ K * Real.log (13248 / 10000) := by
    rw [NumberField.logHeight₁_eq, hfin, add_zero, ← InfinitePlace.sum_mult_eq]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (by positivity)
  rw [absLogHeight₁_eq, div_le_iff₀ finrank_pos_real]
  linarith

end

end MetaMathlibExt.PerrinNegSq

/-
# Finite towers of subfields of `ℂ`
-/

namespace MetaMathlibExt.PerrinNegSq

open IntermediateField Polynomial

section

/-- The field obtained by adjoining a complex number to an intermediate field of
$\mathbb C/\mathbb Q$, viewed over $\mathbb Q$. -/
public noncomputable def adjoinTop (K : IntermediateField ℚ ℂ) (z : ℂ) : IntermediateField ℚ ℂ :=
  (IntermediateField.adjoin K {z}).restrictScalars ℚ

/-- Adjoining any complex number gives a field containing the original intermediate field of
$\mathbb C/\mathbb Q$. -/
public theorem le_adjoinTop (K : IntermediateField ℚ ℂ) (z : ℂ) : K ≤ adjoinTop K z := by
  intro x hx
  change x ∈ IntermediateField.adjoin K {z}
  exact (IntermediateField.adjoin K {z}).algebraMap_mem ⟨x, hx⟩

/-- A complex number belongs to the field obtained by adjoining it to an intermediate field of
$\mathbb C/\mathbb Q$. -/
public theorem mem_adjoinTop (K : IntermediateField ℚ ℂ) (z : ℂ) : z ∈ adjoinTop K z := by
  change z ∈ IntermediateField.adjoin K {z}
  exact IntermediateField.subset_adjoin K {z} rfl

/-- For an intermediate field $K$ of $\mathbb C/\mathbb Q$ finite over $\mathbb Q$, adjoining a
root of a monic polynomial over $K$ multiplies the degree over $\mathbb Q$ by at most the degree
of the polynomial. -/
public theorem finrank_adjoinTop_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (z : ℂ)
    (p : K[X]) (hp : p.Monic) (hz : aeval z p = 0) :
    Module.finrank ℚ (adjoinTop K z) ≤ Module.finrank ℚ K * p.natDegree := by
  have hint : IsIntegral K z := ⟨p, hp, hz⟩
  have h1 : Module.finrank K (IntermediateField.adjoin K {z}) ≤ p.natDegree := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_dvd (minpoly.dvd K z hz) hp.ne_zero
  have h2 := Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {z})
  have h3 : Module.finrank ℚ (adjoinTop K z) =
      Module.finrank ℚ (IntermediateField.adjoin K {z}) := rfl
  rw [h3, ← h2]
  exact Nat.mul_le_mul_left _ h1

/-- Adjoining a complex root of a monic polynomial over an intermediate field of
$\mathbb C/\mathbb Q$ finite over $\mathbb Q$ gives a finite extension of $\mathbb Q$. -/
public theorem finiteDimensional_adjoinTop
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (z : ℂ)
    (p : K[X]) (hp : p.Monic) (hz : aeval z p = 0) : FiniteDimensional ℚ (adjoinTop K z) := by
  have hint : IsIntegral K z := ⟨p, hp, hz⟩
  have : FiniteDimensional K (IntermediateField.adjoin K {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ (IntermediateField.adjoin K {z}) :=
    Module.Finite.trans K (IntermediateField.adjoin K {z})
  exact this

end

end MetaMathlibExt.PerrinNegSq

/-
# The Perrin splitting field and a separation condition for powers of `ξ`
-/

namespace MetaMathlibExt.PerrinNegSq

open IntermediateField Polynomial NumberField

section

/- ### The fields `ℚ(rb)` and `ℚ(rb, rc)` -/

-- `ℚ(rb)`.
private noncomputable def K0 : IntermediateField ℚ ℂ := adjoinTop ⊥ rb

/-- The subfield of $\mathbb C$ generated over $\mathbb Q$ by the two nonreal Perrin roots. -/
public noncomputable def K1 : IntermediateField ℚ ℂ := adjoinTop K0 rc

-- `X ^ 3 - X - 1` over `ℚ`.
private noncomputable def pCube : (⊥ : IntermediateField ℚ ℂ)[X] := X ^ 3 - (X + 1)

private theorem pCube_monic : pCube.Monic := by
  apply monic_X_pow_sub
  rw [show (X + 1 : (⊥ : IntermediateField ℚ ℂ)[X]) = X + C 1 by rw [C_1], degree_X_add_C]
  norm_num

private theorem pCube_natDegree : pCube.natDegree = 3 := by
  unfold pCube
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp

private theorem aeval_rb_pCube : aeval rb pCube = 0 := by
  simp [pCube, rb_cube]

private instance instFiniteDimensionalK0 : FiniteDimensional ℚ K0 :=
  finiteDimensional_adjoinTop ⊥ rb pCube pCube_monic aeval_rb_pCube

private theorem finrank_K0 : Module.finrank ℚ K0 ≤ 3 := by
  have h := finrank_adjoinTop_le ⊥ rb pCube pCube_monic aeval_rb_pCube
  rwa [IntermediateField.finrank_bot, pCube_natDegree, one_mul] at h

private theorem rb_mem_K0 : rb ∈ K0 := mem_adjoinTop _ _

-- The quadratic factor of the cubic over `ℚ(rb)`, with root `rc`.
private noncomputable def pQuad : K0[X] :=
  X ^ 2 + (C (⟨rb, rb_mem_K0⟩ : K0) * X + C ((⟨rb, rb_mem_K0⟩ : K0) ^ 2 - 1))

private theorem pQuad_monic : pQuad.Monic := by
  unfold pQuad
  apply monic_X_pow_add
  compute_degree!

private theorem pQuad_natDegree : pQuad.natDegree = 2 := by
  unfold pQuad
  compute_degree!

private theorem rc_quad : rc ^ 2 + rb * rc + (rb ^ 2 - 1) = 0 := by
  have h1 := sum_roots
  have h2 := rb_mul_rc
  push_cast at h2
  linear_combination (rb + rc - ra) * h1 - h2

private theorem aeval_rc_pQuad : aeval rc pQuad = 0 := by
  simp only [pQuad, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one,
    IntermediateField.algebraMap_apply]
  linear_combination rc_quad

/-- The field generated by the nonreal Perrin roots is finite dimensional over $\mathbb Q$. -/
public instance instFiniteDimensionalK1 : FiniteDimensional ℚ K1 :=
  finiteDimensional_adjoinTop K0 rc pQuad pQuad_monic aeval_rc_pQuad

/-- The field generated by the nonreal Perrin roots has degree at most six over $\mathbb Q$. -/
public theorem finrank_K1 : Module.finrank ℚ K1 ≤ 6 := by
  have h := finrank_adjoinTop_le K0 rc pQuad pQuad_monic aeval_rc_pQuad
  rw [pQuad_natDegree] at h
  have := finrank_K0
  change Module.finrank ℚ (adjoinTop K0 rc) ≤ 6
  omega

/-- The Perrin root with positive imaginary part belongs to `K1`. -/
public theorem rb_mem_K1 : rb ∈ K1 := le_adjoinTop K0 rc rb_mem_K0

/-- The Perrin root with negative imaginary part belongs to `K1`. -/
public theorem rc_mem_K1 : rc ∈ K1 := mem_adjoinTop _ _

private theorem xi_mem_K1 : xi ∈ K1 := by
  rw [xi_def]
  exact div_mem rc_mem_K1 rb_mem_K1

private theorem dl_mem_K1 : dl ∈ K1 := by
  rw [dl_def]
  exact inv_mem rb_mem_K1

private theorem conj_dl_mem_K1 : (starRingEnd ℂ) dl ∈ K1 := by
  rw [conj_dl]
  exact inv_mem rc_mem_K1

/-- The logarithm of $13248/10000$ is at most $3248/10000$. -/
public theorem log_root_bound_le : Real.log (13248 / 10000) ≤ 3248 / 10000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact le_trans (by norm_num) (Real.add_one_le_exp _)

-- Heights of the roots inside any subfield of `ℂ` containing them.
private theorem height_rb_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (h : rb ∈ L) :
    absLogHeight₁ (⟨rb, h⟩ : L) ≤ 3248 / 10000 := by
  have : NumberField L := {}
  refine (absLogHeight₁_le_of_cube ?_).trans log_root_bound_le
  apply Subtype.ext
  simp [rb_cube]

private theorem height_rc_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (h : rc ∈ L) :
    absLogHeight₁ (⟨rc, h⟩ : L) ≤ 3248 / 10000 := by
  have : NumberField L := {}
  refine (absLogHeight₁_le_of_cube ?_).trans log_root_bound_le
  apply Subtype.ext
  simp [rc_cube]

-- `ξ ^ k ≠ -1`: otherwise `R_{-k}` would lie strictly between `0` and `1`.
private theorem xi_pow_ne_neg_one {k : ℕ} (hk : 1 ≤ k) : xi ^ k ≠ -1 := by
  intro h
  have e := perrinNeg_sub k
  rw [h, neg_add_cancel, mul_zero, sub_eq_zero] at e
  have e' : (perrinNeg k : ℝ) = ra⁻¹ ^ k := by
    have : ((perrinNeg k : ℝ) : ℂ) = ((ra⁻¹ ^ k : ℝ) : ℂ) := by
      push_cast
      exact e
    exact_mod_cast this
  have h0 : 0 < ra⁻¹ ^ k := by have := ra_pos; positivity
  have h1 : ra⁻¹ ^ k < 1 :=
    pow_lt_one₀ (by have := ra_pos; positivity) (inv_lt_one_of_one_lt₀ one_lt_ra) (by omega)
  have a1 : (0 : ℝ) < perrinNeg k := e' ▸ h0
  have a2 : (perrinNeg k : ℝ) < 1 := e' ▸ h1
  have b1 : 0 < perrinNeg k := by exact_mod_cast a1
  have b2 : perrinNeg k < 1 := by exact_mod_cast a2
  omega

private theorem log_six_le : Real.log 6 ≤ 189 / 100 := by
  have h2 := Real.log_two_lt_d9
  have h15 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have e : Real.log 6 = 2 * Real.log 2 + Real.log (3 / 2) := by
    rw [show (6 : ℝ) = 2 * 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [e]
  norm_num at h2 h15 ⊢
  linarith

/-- For any intermediate field of $\mathbb C/\mathbb Q$ finite of degree at most 12 containing
`K1`, any natural $k\ge 10^{95}$ and any element $z$ of absolute logarithmic height at most $H$, a
nonzero $\mathrm{xi}^k z-1$ has modulus greater than $\exp(-\sqrt{k}(H+1)/1000)$. -/
@[expose] public def XiSeparation : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L], K1 ≤ L →
    Module.finrank ℚ L ≤ 12 → ∀ (k : ℕ), 10 ^ 95 ≤ k → ∀ (z : ℂ) (hz : z ∈ L) (H : ℝ),
    absLogHeight₁ (⟨z, hz⟩ : L) ≤ H → xi ^ k * z - 1 ≠ 0 →
    Real.exp (-(Real.sqrt k * (H + 1) / 1000)) < ‖xi ^ k * z - 1‖

/-- Under `XiSeparation`, for natural $k\ge 10^{95}$ the modulus of $\mathrm{xi}^k+1$ exceeds
$\exp(-\sqrt{k}/1000)$. -/
public theorem I1 (hM : XiSeparation) {k : ℕ} (hk : 10 ^ 95 ≤ k) :
    Real.exp (-(Real.sqrt k / 1000)) < ‖xi ^ k + 1‖ := by
  have hm1 : (-1 : ℂ) ∈ K1 := neg_mem (one_mem K1)
  have hH : absLogHeight₁ (⟨-1, hm1⟩ : K1) ≤ 0 := by
    have : NumberField K1 := {}
    exact (absLogHeight₁_neg_one (K := K1)).le
  have hne := xi_pow_ne_neg_one (k := k) (by omega)
  have e : xi ^ k * (-1) - 1 = -(xi ^ k + 1) := by ring
  have hΛ : xi ^ k * (-1) - 1 ≠ 0 := by
    rw [e, neg_ne_zero]
    exact fun h => hne (eq_neg_of_add_eq_zero_left h)
  have key := hM K1 le_rfl (finrank_K1.trans (by decide)) k hk _ hm1 0 hH hΛ
  simpa only [e, norm_neg, zero_add, mul_one] using key

end

end MetaMathlibExt.PerrinNegSq

/-
# The quadratic relation for `ξ ^ m`

From `R_{-n} = ε R_{-m}^2`, the point `u = ξ ^ m` of the unit circle is nearly a root of
`w u ^ 2 - 2 ε u + conj w`, with `w = δ ^ (n - 2m) - ε`.
-/

namespace MetaMathlibExt.PerrinNegSq

open Complex Polynomial

section

/- ### The conjugates of the real root -/

private theorem int_cube_ne (z : ℤ) : z ^ 3 - z - 1 ≠ 0 := by
  intro h
  have h1 : z * (z ^ 2 - 1) = 1 := by linear_combination h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl <;> norm_num at h

private theorem cubicZ_monic : (X ^ 3 - X - 1 : ℤ[X]).Monic := by
  have e : (X ^ 3 - X - 1 : ℤ[X]) = X ^ 3 - (X + C 1) := by simp [sub_sub]
  rw [e]
  exact monic_X_pow_sub (by rw [degree_X_add_C]; norm_num)

private theorem rat_cube_ne (q : ℚ) : q ^ 3 - q - 1 ≠ 0 := by
  intro h
  have hroot : aeval q (X ^ 3 - X - 1 : ℤ[X]) = 0 := by simp [h]
  obtain ⟨z, hz⟩ := isInteger_of_is_root_of_monic cubicZ_monic hroot
  apply int_cube_ne z
  have : ((z ^ 3 - z - 1 : ℤ) : ℚ) = 0 := by
    rw [← hz] at h
    push_cast
    simpa using h
  exact_mod_cast this

private theorem cubicQ_monic : (X ^ 3 - X - 1 : ℚ[X]).Monic := by
  have e : (X ^ 3 - X - 1 : ℚ[X]) = X ^ 3 - (X + C 1) := by simp [sub_sub]
  rw [e]
  exact monic_X_pow_sub (by rw [degree_X_add_C]; norm_num)

private theorem cubicQ_natDegree : (X ^ 3 - X - 1 : ℚ[X]).natDegree = 3 := by
  compute_degree!

private theorem cubic_irreducible : Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubicQ_natDegree]
    decide
  · intro x hx
    apply rat_cube_ne x
    simpa using hx

private theorem minpoly_ra : minpoly ℚ (ra : ℂ) = X ^ 3 - X - 1 := by
  refine (minpoly.eq_of_irreducible_of_monic cubic_irreducible ?_ cubicQ_monic).symm
  have h : ((ra ^ 3 - ra - 1 : ℝ) : ℂ) = 0 := by rw [ra_cube]; simp
  push_cast at h
  simpa using h

/-- A rational polynomial vanishing at the real Perrin root also vanishes at both nonreal Perrin
roots. -/
public theorem aeval_conj_eq_zero {P : ℚ[X]} (h : aeval (ra : ℂ) P = 0) :
    aeval rb P = 0 ∧ aeval rc P = 0 := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ (ra : ℂ) h
  rw [minpoly_ra] at hQ
  rw [hQ]
  constructor
  · simp [rb_cube]
  · simp [rc_cube]

/- ### The error term never vanishes -/

private theorem ra_mul_rb : (ra : ℂ) * rb = rc⁻¹ :=
  eq_inv_of_mul_eq_one_left prod_roots

private theorem rb_mul_rc' : rb * rc = (ra : ℂ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  linear_combination prod_roots

private theorem rc_mul_ra : rc * (ra : ℂ) = rb⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  linear_combination prod_roots

-- The error term `ε x^m (2 R_{-m} - x^m) - x^n`, with `x = ra⁻¹`, is never zero.
private theorem err_ne_zero {n m : ℕ} (hm : 1 ≤ m) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (ε : ℝ) * ra⁻¹ ^ m * (2 * perrinNeg m - ra⁻¹ ^ m) - ra⁻¹ ^ n ≠ 0 := by
  intro hE
  have hR0 : perrinNeg m ≠ 0 := perrin_zero_unique.2 m
  have hra := ra_pos
  have hpm : ra ^ m * ra⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hra.ne', one_pow]
  have key : (ε : ℝ) * (2 * perrinNeg m * ra ^ m - 1) = ra ^ (2 * m) * ra⁻¹ ^ n := by
    rw [pow_mul']
    linear_combination (ra ^ m) ^ 2 * hE +
      (ε : ℝ) * (ra ^ m * ra⁻¹ ^ m + 1 - 2 * perrinNeg m * ra ^ m) * hpm
  rcases le_or_gt (2 * m) n with hle | hlt
  · -- the right side lies in `(0, 1]`
    have e : ra ^ (2 * m) * ra⁻¹ ^ n = ra⁻¹ ^ (n - 2 * m) := by
      rw [show n = 2 * m + (n - 2 * m) by omega, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hra.ne', one_pow, one_mul, Nat.add_sub_cancel_left]
    rw [e] at key
    have h1 : ra⁻¹ ^ (n - 2 * m) ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 hra.le) (inv_le_one_of_one_le₀ one_lt_ra.le)
    have h2 : 1 ≤ |(perrinNeg m : ℝ)| := by
      have : (1 : ℤ) ≤ |perrinNeg m| := Int.one_le_abs hR0
      exact_mod_cast this
    have h3 : ra ≤ ra ^ m := le_self_pow₀ one_lt_ra.le (by omega)
    have h4 : 2 * ra - 1 ≤ |2 * (perrinNeg m : ℝ) * ra ^ m - 1| := by
      have := abs_sub_abs_le_abs_sub (2 * (perrinNeg m : ℝ) * ra ^ m) 1
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hra m)] at this
      norm_num at this
      nlinarith [ra_gt]
    have h5 : |(ε : ℝ) * (2 * perrinNeg m * ra ^ m - 1)| =
        |2 * (perrinNeg m : ℝ) * ra ^ m - 1| := by
      rcases hε with rfl | rfl
      · simp
      · rw [show ((-1 : ℤ) : ℝ) * (2 * perrinNeg m * ra ^ m - 1) =
          -(2 * perrinNeg m * ra ^ m - 1) by push_cast; ring, abs_neg]
    rw [key, abs_of_pos (pow_pos (inv_pos.2 hra) _)] at h5
    nlinarith [ra_gt]
  · -- Galois conjugation and the norm
    set j := 2 * m - n with hj
    have e : ra ^ (2 * m) * ra⁻¹ ^ n = ra ^ j := by
      rw [show 2 * m = j + n by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hra.ne',
        one_pow, mul_one]
    rw [e] at key
    set R : ℤ := perrinNeg m with hRdef
    set P : ℚ[X] := C (ε : ℚ) * (C (2 * R : ℚ) * X ^ m - 1) - X ^ j with hP
    have hPa : aeval (ra : ℂ) P = 0 := by
      have : (((ε : ℝ) * (2 * R * ra ^ m - 1) - ra ^ j : ℝ) : ℂ) = 0 := by
        rw [key, sub_self]
        simp
      push_cast at this
      simpa [hP] using this
    obtain ⟨hPb, hPc⟩ := aeval_conj_eq_zero hPa
    simp only [hP, map_sub, map_mul, aeval_C, map_pow, aeval_X, map_one,
      eq_ratCast, Rat.cast_ofNat, Rat.cast_intCast] at hPa hPb hPc
    have hprod : ((ε : ℂ) * (2 * R * (ra : ℂ) ^ m - 1)) * ((ε : ℂ) * (2 * R * rb ^ m - 1)) *
        ((ε : ℂ) * (2 * R * rc ^ m - 1)) = 1 := by
      have h1 : (ε : ℂ) * (2 * R * (ra : ℂ) ^ m - 1) = (ra : ℂ) ^ j := by linear_combination hPa
      have h2 : (ε : ℂ) * (2 * R * rb ^ m - 1) = rb ^ j := by linear_combination hPb
      have h3 : (ε : ℂ) * (2 * R * rc ^ m - 1) = rc ^ j := by linear_combination hPc
      rw [h1, h2, h3, ← mul_pow, ← mul_pow, prod_roots, one_pow]
    have hsumR : (rc⁻¹) ^ m + (ra : ℂ)⁻¹ ^ m + rb⁻¹ ^ m = R := by
      rw [hRdef, perrinNeg_eq, conj_dl, dl_def]
      ring
    have hsumS : (ra : ℂ) ^ m + rb ^ m + rc ^ m = (perrinSequence m : ℂ) :=
      (perrinSequence_eq m).symm
    have hexp : ((ε : ℂ) * (2 * R * (ra : ℂ) ^ m - 1)) * ((ε : ℂ) * (2 * R * rb ^ m - 1)) *
        ((ε : ℂ) * (2 * R * rc ^ m - 1)) =
        (ε : ℂ) ^ 3 * (8 * R ^ 3 * ((ra : ℂ) * rb * rc) ^ m -
          4 * R ^ 2 * (((ra : ℂ) * rb) ^ m + (rb * rc) ^ m + (rc * (ra : ℂ)) ^ m) +
          2 * R * ((ra : ℂ) ^ m + rb ^ m + rc ^ m) - 1) := by
      simp only [mul_pow]
      ring
    rw [hexp, prod_roots, one_pow, ra_mul_rb, rb_mul_rc', rc_mul_ra, hsumS] at hprod
    rw [show (rc⁻¹) ^ m + (ra : ℂ)⁻¹ ^ m + rb⁻¹ ^ m = R from hsumR] at hprod
    have hint : (ε ^ 3 * (8 * R ^ 3 * 1 - 4 * R ^ 2 * R + 2 * R * (perrinSequence m : ℤ) - 1) : ℤ)
        = 1 := by
      have : ((ε ^ 3 * (8 * R ^ 3 * 1 - 4 * R ^ 2 * R + 2 * R * (perrinSequence m : ℤ) - 1) : ℤ)
          : ℂ) = 1 := by
        push_cast
        linear_combination hprod
      exact_mod_cast this
    have hS : (0 : ℤ) ≤ perrinSequence m := Int.natCast_nonneg _
    rcases lt_or_gt_of_ne hR0 with hneg | hpos
    · have h1 : R ≤ -1 := by omega
      have h3 : R ^ 3 ≤ -1 := by nlinarith
      have h4 : R * (perrinSequence m : ℤ) ≤ 0 := by nlinarith
      rcases hε with rfl | rfl <;> norm_num at hint <;> nlinarith
    · have h1 : 1 ≤ R := by omega
      have h3 : 1 ≤ R ^ 3 := by nlinarith
      have h4 : 0 ≤ R * (perrinSequence m : ℤ) := by nlinarith
      rcases hε with rfl | rfl <;> norm_num at hint <;> nlinarith

/- ### The quadratic -/

private theorem ra_inv_pow_le_one' (k : ℕ) : ra⁻¹ ^ k ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 ra_pos.le) (inv_le_one_of_one_le₀ one_lt_ra.le)

private theorem ra_inv_pow_pos' (k : ℕ) : 0 < ra⁻¹ ^ k := pow_pos (inv_pos.2 ra_pos) k

-- The quadratic attached to the index gap `d` and the sign `ε`.
private noncomputable def quadF (d : ℤ) (ε u : ℂ) : ℂ :=
  (dl ^ d - ε) * u ^ 2 - 2 * ε * u + ((starRingEnd ℂ) dl ^ d - ε)

private theorem quad_identity {n m : ℕ} {d : ℤ} (hd : (n : ℤ) = 2 * m + d) (ε : ℂ) :
    ((starRingEnd ℂ) dl) ^ (2 * m) * quadF d ε (xi ^ m) =
      ((perrinNeg n : ℂ) - ε * (perrinNeg m : ℂ) ^ 2) -
        (((ra : ℂ)⁻¹) ^ n + ε * ((ra : ℂ)⁻¹) ^ (2 * m) -
          2 * ε * ((ra : ℂ)⁻¹) ^ m * perrinNeg m) := by
  unfold quadF
  set D' := (starRingEnd ℂ) dl with hD'
  have hD'0 : D' ≠ 0 := by
    rw [hD']
    exact (_root_.map_ne_zero _).2 dl_ne_zero
  have e3 : dl ^ n = dl ^ (2 * m) * dl ^ d := by
    rw [← zpow_natCast dl n, ← zpow_natCast dl (2 * m), ← zpow_add₀ dl_ne_zero]
    congr 1
  have e4 : D' ^ n = D' ^ (2 * m) * D' ^ d := by
    rw [← zpow_natCast D' n, ← zpow_natCast D' (2 * m), ← zpow_add₀ hD'0]
    congr 1
  have hx : dl = xi * D' := dl_eq_xi_mul
  have e1 : (xi ^ m) ^ 2 * D' ^ (2 * m) = dl ^ (2 * m) := by
    rw [hx, mul_pow, ← pow_mul, mul_comm m 2]
  have e2 : xi ^ m * D' ^ (2 * m) = dl ^ m * D' ^ m := by
    rw [hx, mul_pow, two_mul, pow_add]
    ring
  rw [perrinNeg_eq n, perrinNeg_eq m]
  linear_combination (dl ^ d - ε) * e1 - 2 * ε * e2 - e3 - e4

private theorem norm_ra_inv_pow (k : ℕ) : ‖((ra : ℂ)⁻¹) ^ k‖ = ra⁻¹ ^ k := by
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ra_pos]

/-- For natural $k$, the product of the $k$th powers of $1/\mathrm{ra}$ and $\mathrm{sa}$ is at
most one. -/
public theorem ra_inv_mul_sa_le (k : ℕ) : ra⁻¹ ^ k * sa ^ k ≤ 1 := by
  rw [← mul_pow]
  apply pow_le_one₀ (by have := sa_pos; have := ra_pos; positivity)
  rw [← sa_sq, inv_mul_le_iff₀ (by have := sa_pos; positivity)]
  nlinarith [one_lt_sa]

-- From `R_{-n} = ε R_{-m}^2`, `ξ ^ m` nearly solves the quadratic.
private theorem quad_bound {n m : ℕ} {d : ℤ} (hd : (n : ℤ) = 2 * m + d) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : perrinNeg n = ε * perrinNeg m ^ 2) :
    ‖quadF d ε (xi ^ m)‖ ≤ 8 * ra⁻¹ ^ m := by
  have hid := quad_identity hd (ε : ℂ)
  have hh : (perrinNeg n : ℂ) - (ε : ℂ) * (perrinNeg m : ℂ) ^ 2 = 0 := by
    rw [h]
    push_cast
    ring
  rw [hh, zero_sub] at hid
  have hn := congrArg norm hid
  rw [norm_mul, norm_pow, norm_conj_dl, norm_neg] at hn
  have hε1 : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hR : ‖(perrinNeg m : ℂ)‖ ≤ 2 * sa ^ m + ra⁻¹ ^ m := by
    have := abs_perrinNeg_le m
    rw [show ((perrinNeg m : ℤ) : ℂ) = (((perrinNeg m : ℤ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact this
  have hE : ‖((ra : ℂ)⁻¹) ^ n + (ε : ℂ) * ((ra : ℂ)⁻¹) ^ (2 * m) -
      2 * (ε : ℂ) * ((ra : ℂ)⁻¹) ^ m * perrinNeg m‖ ≤ 8 := by
    calc _ ≤ ‖((ra : ℂ)⁻¹) ^ n‖ + ‖(ε : ℂ) * ((ra : ℂ)⁻¹) ^ (2 * m)‖ +
          ‖2 * (ε : ℂ) * ((ra : ℂ)⁻¹) ^ m * perrinNeg m‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ra⁻¹ ^ n + ra⁻¹ ^ (2 * m) + 2 * ra⁻¹ ^ m * ‖(perrinNeg m : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, hε1, norm_ra_inv_pow, norm_ra_inv_pow,
            norm_ra_inv_pow]
          simp
      _ ≤ 1 + 1 + 2 * ra⁻¹ ^ m * (2 * sa ^ m + ra⁻¹ ^ m) := by
          have h1 := ra_inv_pow_le_one' n
          have h2 := ra_inv_pow_le_one' (2 * m)
          have h3 : 0 ≤ ra⁻¹ ^ m := (ra_inv_pow_pos' m).le
          gcongr
      _ ≤ 8 := by
          have h1 := ra_inv_mul_sa_le m
          have h2 := ra_inv_pow_le_one' m
          have h3 : 0 ≤ ra⁻¹ ^ m := (ra_inv_pow_pos' m).le
          nlinarith
  have hsa : 0 < sa ^ (2 * m) := pow_pos sa_pos _
  have hsr : sa ^ (2 * m) = ra ^ m := by rw [pow_mul, sa_sq]
  rw [hsr] at hn hsa
  have : ‖quadF d (ε : ℂ) (xi ^ m)‖ = ‖((ra : ℂ)⁻¹) ^ n + (ε : ℂ) * ((ra : ℂ)⁻¹) ^ (2 * m) -
      2 * (ε : ℂ) * ((ra : ℂ)⁻¹) ^ m * perrinNeg m‖ / ra ^ m := by
    rw [← hn]
    field_simp
  have h8 : 8 * ra⁻¹ ^ m * ra ^ m = 8 := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ra_pos.ne', one_pow, mul_one]
  rw [this, div_le_iff₀ hsa, h8]
  exact hE

/- ### Near-roots on the unit circle -/

private theorem re_dev_le {w u : ℂ} {ε : ℝ} (hu : ‖u‖ = 1) {η : ℝ}
    (hQ : ‖w * u ^ 2 - 2 * (ε : ℂ) * u + (starRingEnd ℂ) w‖ ≤ η) :
    |(w * u).re - ε| ≤ η / 2 := by
  have huu : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have e : w * u ^ 2 - 2 * (ε : ℂ) * u + (starRingEnd ℂ) w =
      u * (((2 * (w * u).re - 2 * ε : ℝ) : ℂ)) := by
    have hre : (((w * u).re : ℝ) : ℂ) = (w * u + (starRingEnd ℂ) (w * u)) / 2 :=
      Complex.re_eq_add_conj (w * u)
    push_cast
    rw [hre, map_mul]
    linear_combination -(starRingEnd ℂ) w * huu
  rw [e, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs] at hQ
  rw [show 2 * (w * u).re - 2 * ε = 2 * ((w * u).re - ε) by ring, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)] at hQ
  linarith

private theorem sqrt_quarter_bound {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    η / 2 ≤ Real.sqrt η / 4 := by
  have hs := Real.sq_sqrt hη.le
  have hs0 := Real.sqrt_nonneg η
  have hs2 : Real.sqrt η ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hη4
  nlinarith

-- Near-roots of `w u ^ 2 - 2 ε u + conj w` on the unit circle.
private theorem root_approx {w u : ℂ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : ‖u‖ = 1) {η : ℝ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hQ : ‖w * u ^ 2 - 2 * (ε : ℂ) * u + (starRingEnd ℂ) w‖ ≤ η) :
    (1 + η ≤ ‖w‖ ^ 2 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ‖w * u - ((ε : ℂ) + σ * (Complex.I * Real.sqrt (‖w‖ ^ 2 - 1)))‖ ≤ 2 * Real.sqrt η) ∧
    (‖w‖ ^ 2 < 1 + η → ‖w * u - ε‖ ≤ 2 * Real.sqrt η ∧ 3 / 4 ≤ ‖w‖ ^ 2) := by
  have hθ := re_dev_le hu hQ
  set z := w * u with hz
  have hzn : ‖z‖ = ‖w‖ := by rw [hz, norm_mul, hu, mul_one]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : z.im ^ 2 = ‖w‖ ^ 2 - z.re ^ 2 := by
    rw [← hzn, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hq := sqrt_quarter_bound hη hη4
  have hs0 := Real.sqrt_nonneg η
  have hsη := Real.sq_sqrt hη.le
  set θ := z.re - ε with hθdef
  have hθ2 : θ ^ 2 ≤ η / 2 * (η / 2) := by
    rw [← sq_abs θ]
    nlinarith [abs_nonneg θ]
  constructor
  · intro h1
    set s := Real.sqrt (‖w‖ ^ 2 - 1) with hs
    have hs2 : s ^ 2 = ‖w‖ ^ 2 - 1 := Real.sq_sqrt (by linarith)
    have hsge : Real.sqrt η ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hspos : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.2 hη) hsge
    have himsq : z.im ^ 2 = s ^ 2 - 2 * ε * θ - θ ^ 2 := by
      rw [hsq, hs2, show z.re = ε + θ by rw [hθdef]; ring]
      nlinarith [hε2]
    refine ⟨if 0 ≤ z.im then 1 else -1, by split_ifs <;> simp, ?_⟩
    have hbound : |z.im - (if 0 ≤ z.im then 1 else -1) * s| ≤ (η + η ^ 2 / 4) / s := by
      have habs : |z.im - (if 0 ≤ z.im then 1 else -1) * s| = abs (|z.im| - s) := by
        split_ifs with hc
        · rw [abs_of_nonneg hc, one_mul]
        · push Not at hc
          rw [abs_of_neg hc, neg_one_mul, sub_neg_eq_add,
            show -z.im - s = -(z.im + s) by ring, abs_neg]
      rw [habs, le_div_iff₀ hspos]
      have hprod : abs (|z.im| - s) * (|z.im| + s) = |2 * ε * θ + θ ^ 2| := by
        rw [← abs_of_nonneg (show 0 ≤ |z.im| + s by positivity), ← abs_mul,
          show (|z.im| - s) * (|z.im| + s) = |z.im| ^ 2 - s ^ 2 by ring, sq_abs, himsq,
          show s ^ 2 - 2 * ε * θ - θ ^ 2 - s ^ 2 = -(2 * ε * θ + θ ^ 2) by ring, abs_neg]
      have h2 : |2 * ε * θ + θ ^ 2| ≤ η + η ^ 2 / 4 := by
        have hεθ : |2 * ε * θ| = 2 * |θ| := by
          rw [abs_mul, abs_mul]
          rcases hε with rfl | rfl <;> norm_num
        calc |2 * ε * θ + θ ^ 2| ≤ |2 * ε * θ| + |θ ^ 2| := abs_add_le _ _
          _ ≤ η + η ^ 2 / 4 := by
            rw [hεθ, abs_of_nonneg (sq_nonneg θ)]
            nlinarith
      have h3 : abs (|z.im| - s) * s ≤ abs (|z.im| - s) * (|z.im| + s) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg z.im]) (abs_nonneg _)
      linarith
    have hnorm : ‖z - ((ε : ℂ) + (((if 0 ≤ z.im then 1 else -1 : ℝ)) : ℂ) * (Complex.I * s))‖ ≤
        |θ| + |z.im - (if 0 ≤ z.im then 1 else -1) * s| := by
      have := Complex.norm_le_abs_re_add_abs_im
        (z - ((ε : ℂ) + (((if 0 ≤ z.im then 1 else -1 : ℝ)) : ℂ) * (Complex.I * s)))
      split_ifs at this ⊢ <;> simpa [hθdef] using this
    have hdiv : (η + η ^ 2 / 4) / s ≤ (η + η ^ 2 / 4) / Real.sqrt η :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hη) hsge
    have hfin : (η + η ^ 2 / 4) / Real.sqrt η ≤ 5 / 4 * Real.sqrt η := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hη)]
      nlinarith
    calc _ ≤ |θ| + |z.im - (if 0 ≤ z.im then 1 else -1) * s| := hnorm
      _ ≤ Real.sqrt η / 4 + 5 / 4 * Real.sqrt η := by linarith
      _ ≤ 2 * Real.sqrt η := by linarith
  · intro h2
    have himsq : z.im ^ 2 ≤ 2 * η := by
      rw [hsq, show z.re = ε + θ by rw [hθdef]; ring]
      have hεθ : -(2 * ε * θ) ≤ η := by
        have : |2 * ε * θ| ≤ η := by
          rw [abs_mul, abs_mul]
          rcases hε with rfl | rfl <;> norm_num <;> linarith
        linarith [neg_abs_le (2 * ε * θ)]
      nlinarith [hε2, sq_nonneg θ]
    have himabs : |z.im| ≤ Real.sqrt 2 * Real.sqrt η := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt himsq
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    refine ⟨?_, ?_⟩
    · have := Complex.norm_le_abs_re_add_abs_im (z - ε)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at this
      calc ‖z - ε‖ ≤ |z.re - ε| + |z.im| := this
        _ ≤ Real.sqrt η / 4 + 3 / 2 * Real.sqrt η := by
          have := mul_le_mul_of_nonneg_right hsqrt2 hs0
          linarith
        _ ≤ 2 * Real.sqrt η := by linarith
    · have hre : (1 - η / 2) ^ 2 ≤ z.re ^ 2 := by
        have h1 : 1 - η / 2 ≤ |z.re| := by
          have : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
          have := abs_sub_abs_le_abs_sub ε z.re
          rw [abs_sub_comm] at hθ
          linarith
        rw [← sq_abs z.re]
        exact pow_le_pow_left₀ (by linarith) h1 2
      have : z.re ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg z.im]
      nlinarith

end

end MetaMathlibExt.PerrinNegSq

/-
# The gap between `n` and `2m` for `R_{-n} = ±R_{-m}^2`
-/

namespace MetaMathlibExt.PerrinNegSq

open Complex

section

/-- Every natural power of the square root of the real Perrin root is at least one. -/
public theorem one_le_sa_pow (k : ℕ) : 1 ≤ sa ^ k := one_le_pow₀ one_lt_sa.le

/-- Every natural power of the reciprocal real Perrin root is at most one. -/
public theorem ra_inv_pow_le_one (k : ℕ) : ra⁻¹ ^ k ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 ra_pos.le) (inv_le_one_of_one_le₀ one_lt_ra.le)

private theorem ra_inv_pow_pos (k : ℕ) : 0 < ra⁻¹ ^ k := pow_pos (inv_pos.2 ra_pos) k

/-- For natural $k$, the absolute value of the Perrin term at index $-k$ is at most
$2\,\mathrm{sa}^k+1$. -/
public theorem abs_perrinNeg_le' (k : ℕ) : |(perrinNeg k : ℝ)| ≤ 2 * sa ^ k + 1 :=
  (abs_perrinNeg_le k).trans (by linarith [ra_inv_pow_le_one k])

/-- For natural $k$, the absolute value of the Perrin term at index $-k$ is at least
$\mathrm{sa}^k |\mathrm{xi}^k+1|-1$. -/
public theorem abs_perrinNeg_ge' (k : ℕ) : sa ^ k * ‖xi ^ k + 1‖ - 1 ≤ |(perrinNeg k : ℝ)| :=
  le_trans (by linarith [ra_inv_pow_le_one k]) (abs_perrinNeg_ge k)

private theorem abs_eq_sq_of_sol {n m : ℕ}
    (h : perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2)) :
    |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2 := by
  rcases h with h | h
  · rw [h]
    push_cast
    exact abs_of_nonneg (sq_nonneg _)
  · rw [h]
    push_cast
    rw [abs_neg]
    exact abs_of_nonneg (sq_nonneg _)

-- If `n > 2m`, the first linear form at `n` is small.
private theorem gap_pos {C : ℝ}
    {n m : ℕ} (hI : Real.exp (-C) < ‖xi ^ n + 1‖)
    (habs : |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2) :
    ((n : ℝ) - 2 * m) * Real.log sa < Real.log 10 + C := by
  have hge := abs_perrinNeg_ge' n
  have hle := abs_perrinNeg_le' m
  have hsm := one_le_sa_pow m
  have hsq : (perrinNeg m : ℝ) ^ 2 ≤ 9 * sa ^ (2 * m) := by
    rw [pow_mul', ← sq_abs]
    nlinarith [abs_nonneg (perrinNeg m : ℝ)]
  have hspos : 0 < sa ^ n := pow_pos sa_pos n
  have h1 : sa ^ n * ‖xi ^ n + 1‖ ≤ 10 * sa ^ (2 * m) := by
    have := one_le_sa_pow (2 * m)
    linarith
  have h2 : ‖xi ^ n + 1‖ ≤ 10 * sa ^ (2 * m) / sa ^ n := by
    rw [le_div_iff₀ hspos]
    linarith
  have h3 := hI.trans_le h2
  have hsa := sa_pos
  have hpos : 0 < 10 * sa ^ (2 * m) / sa ^ n := by positivity
  have h4 := Real.log_lt_log (Real.exp_pos _) h3
  rw [Real.log_exp, Real.log_div (by positivity) hspos.ne', Real.log_mul (by norm_num)
    (pow_pos sa_pos _).ne', Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  nlinarith

-- If `n < 2m`, the first linear form at `m` is small.
private theorem gap_neg {C : ℝ}
    {n m : ℕ} (hI : Real.exp (-C) < ‖xi ^ m + 1‖)
    (habs : |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2) :
    (2 * (m : ℝ) - n) * Real.log sa < Real.log 12 + 2 * C := by
  have hge := abs_perrinNeg_ge' m
  have hle := abs_perrinNeg_le' n
  have hsn := one_le_sa_pow n
  have hR : (perrinNeg m : ℝ) ^ 2 ≤ 3 * sa ^ n := by linarith
  have hsa := sa_pos
  set X := sa ^ m * ‖xi ^ m + 1‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have hXsq : X ^ 2 ≤ 12 * sa ^ n := by
    by_cases h2 : 2 ≤ X
    · have h3 : X / 2 ≤ |(perrinNeg m : ℝ)| := by linarith
      have h4 : (X / 2) ^ 2 ≤ (perrinNeg m : ℝ) ^ 2 := by
        rw [← sq_abs (perrinNeg m : ℝ)]
        exact pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    · push Not at h2
      nlinarith
  have hspos : 0 < sa ^ (2 * m) := pow_pos sa_pos _
  have hnorm : ‖xi ^ m + 1‖ ^ 2 ≤ 12 * sa ^ n / sa ^ (2 * m) := by
    rw [le_div_iff₀ hspos, pow_mul', ← mul_pow]
    rw [hX] at hXsq
    nlinarith [hXsq]
  have hI2 : Real.exp (-(2 * C)) < ‖xi ^ m + 1‖ ^ 2 := by
    have h := hI
    have : Real.exp (-(2 * C)) =
        Real.exp (-(C)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [this]
    exact pow_lt_pow_left₀ h (Real.exp_pos _).le two_ne_zero
  have h3 := hI2.trans_le hnorm
  have h4 := Real.log_lt_log (Real.exp_pos _) h3
  rw [Real.log_exp, Real.log_div (by positivity) hspos.ne', Real.log_mul (by norm_num)
    (pow_pos sa_pos _).ne', Real.log_pow, Real.log_pow] at h4
  push_cast at h4
  nlinarith

end

end MetaMathlibExt.PerrinNegSq

/-
# Separation at a root of the Perrin quadratic
-/

namespace MetaMathlibExt.PerrinNegSq

open IntermediateField Polynomial NumberField Complex

section

-- `w = δ ^ d - ε`.
private noncomputable def wd (d : ℤ) (ε : ℤ) : ℂ := dl ^ d - ε

private theorem conj_wd (d ε : ℤ) : (starRingEnd ℂ) (wd d ε) = (starRingEnd ℂ) dl ^ d - ε := by
  simp [wd, map_zpow₀]

private theorem int_mem (L : IntermediateField ℚ ℂ) (ε : ℤ) : (ε : ℂ) ∈ L := _root_.intCast_mem L ε

private theorem wd_mem_K1 (d ε : ℤ) : wd d ε ∈ K1 :=
  sub_mem (zpow_mem dl_mem_K1 d) (int_mem K1 ε)

private theorem conj_wd_mem_K1 (d ε : ℤ) : (starRingEnd ℂ) (wd d ε) ∈ K1 := by
  rw [conj_wd]
  exact sub_mem (zpow_mem conj_dl_mem_K1 d) (int_mem K1 ε)

/- ### Heights -/

private theorem height_sign (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : (ε : ℂ) ∈ L) : absLogHeight₁ (⟨(ε : ℂ), h⟩ : L) = 0 := by
  have : NumberField L := {}
  rcases hε with rfl | rfl
  · have e : (⟨((1 : ℤ) : ℂ), h⟩ : L) = 1 := by apply Subtype.ext; simp
    rw [e, absLogHeight₁_one]
  · have e : (⟨((-1 : ℤ) : ℂ), h⟩ : L) = -1 := by apply Subtype.ext; simp
    rw [e, absLogHeight₁_neg_one]

private theorem height_zpow_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {x : ℂ} (hx : x ∈ L)
    {H : ℝ} (hH : absLogHeight₁ (⟨x, hx⟩ : L) ≤ H) (d : ℤ) :
    absLogHeight₁ (⟨x ^ d, zpow_mem hx d⟩ : L) ≤ |(d : ℝ)| * H := by
  have : NumberField L := {}
  have e : (⟨x ^ d, zpow_mem hx d⟩ : L) = (⟨x, hx⟩ : L) ^ d := by
    apply Subtype.ext
    exact (map_zpow₀ L.val (⟨x, hx⟩ : L) d).symm
  rw [e, absLogHeight₁_zpow]
  have : (d.natAbs : ℝ) = |(d : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)

private theorem height_dl_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hb : rb ∈ L)
    (hdl : dl ∈ L) : absLogHeight₁ (⟨dl, hdl⟩ : L) ≤ 3248 / 10000 := by
  have : NumberField L := {}
  have e : (⟨dl, hdl⟩ : L) = (⟨rb, hb⟩ : L)⁻¹ := by
    apply Subtype.ext
    simp [dl_def]
  rw [e, absLogHeight₁_inv]
  exact height_rb_le L hb

private theorem height_cdl_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hc : rc ∈ L)
    (hdl : (starRingEnd ℂ) dl ∈ L) :
    absLogHeight₁ (⟨(starRingEnd ℂ) dl, hdl⟩ : L) ≤ 3248 / 10000 := by
  have : NumberField L := {}
  have e : (⟨(starRingEnd ℂ) dl, hdl⟩ : L) = (⟨rc, hc⟩ : L)⁻¹ := by
    apply Subtype.ext
    simp [conj_dl]
  rw [e, absLogHeight₁_inv]
  exact height_rc_le L hc

private theorem height_sub_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {x y : ℂ} (hx : x ∈ L)
    (hy : y ∈ L) : absLogHeight₁ (⟨x - y, sub_mem hx hy⟩ : L) ≤
      absLogHeight₁ (⟨x, hx⟩ : L) + absLogHeight₁ (⟨y, hy⟩ : L) + Real.log 2 := by
  have : NumberField L := {}
  have e : (⟨x - y, sub_mem hx hy⟩ : L) = (⟨x, hx⟩ : L) - ⟨y, hy⟩ := rfl
  rw [e]
  exact absLogHeight₁_sub_le _ _

private theorem height_add_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {x y : ℂ} (hx : x ∈ L)
    (hy : y ∈ L) : absLogHeight₁ (⟨x + y, add_mem hx hy⟩ : L) ≤
      absLogHeight₁ (⟨x, hx⟩ : L) + absLogHeight₁ (⟨y, hy⟩ : L) + Real.log 2 := by
  have : NumberField L := {}
  have e : (⟨x + y, add_mem hx hy⟩ : L) = (⟨x, hx⟩ : L) + ⟨y, hy⟩ := rfl
  rw [e]
  exact absLogHeight₁_add_le _ _

private theorem height_mul_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {x y : ℂ} (hx : x ∈ L)
    (hy : y ∈ L) : absLogHeight₁ (⟨x * y, mul_mem hx hy⟩ : L) ≤
      absLogHeight₁ (⟨x, hx⟩ : L) + absLogHeight₁ (⟨y, hy⟩ : L) := by
  have : NumberField L := {}
  have e : (⟨x * y, mul_mem hx hy⟩ : L) = (⟨x, hx⟩ : L) * ⟨y, hy⟩ := rfl
  rw [e]
  exact absLogHeight₁_mul_le _ _

private theorem height_div_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {x y : ℂ} (hx : x ∈ L)
    (hy : y ∈ L) : absLogHeight₁ (⟨x / y, div_mem hx hy⟩ : L) ≤
      absLogHeight₁ (⟨x, hx⟩ : L) + absLogHeight₁ (⟨y, hy⟩ : L) := by
  have : NumberField L := {}
  have e : (⟨x / y, div_mem hx hy⟩ : L) = (⟨x, hx⟩ : L) / ⟨y, hy⟩ := rfl
  rw [e]
  exact absLogHeight₁_div_le _ _

private theorem height_sq (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] {x : ℂ} (hx : x ∈ L) :
    absLogHeight₁ (⟨x ^ 2, pow_mem hx 2⟩ : L) = 2 * absLogHeight₁ (⟨x, hx⟩ : L) := by
  have : NumberField L := {}
  have e : (⟨x ^ 2, pow_mem hx 2⟩ : L) = (⟨x, hx⟩ : L) ^ 2 := rfl
  rw [e, absLogHeight₁_pow]
  norm_num

private theorem height_congr (L : IntermediateField ℚ ℂ) {x y : ℂ} (hx : x ∈ L) (hxy : x = y) :
    absLogHeight₁ (⟨x, hx⟩ : L) = absLogHeight₁ (⟨y, hxy ▸ hx⟩ : L) :=
  congrArg absLogHeight₁ (Subtype.ext hxy)

private theorem height_wd_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hb : rb ∈ L)
    (hdl : dl ∈ L) (d : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hw : wd d ε ∈ L) :
    absLogHeight₁ (⟨wd d ε, hw⟩ : L) ≤ 3248 / 10000 * |(d : ℝ)| + Real.log 2 := by
  have h1 := height_zpow_le L hdl (height_dl_le L hb hdl) d
  have h2 := height_sign L hε (int_mem L ε)
  have h3 := height_sub_le L (zpow_mem hdl d) (int_mem L ε)
  have e : absLogHeight₁ (⟨wd d ε, hw⟩ : L) =
      absLogHeight₁ (⟨dl ^ d - ε, sub_mem (zpow_mem hdl d) (int_mem L ε)⟩ : L) := rfl
  rw [e]
  linarith

private theorem height_cwd_le (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hc : rc ∈ L)
    (hdl : (starRingEnd ℂ) dl ∈ L) (d : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hw : (starRingEnd ℂ) (wd d ε) ∈ L) :
    absLogHeight₁ (⟨(starRingEnd ℂ) (wd d ε), hw⟩ : L) ≤ 3248 / 10000 * |(d : ℝ)| + Real.log 2 := by
  have h1 := height_zpow_le L hdl (height_cdl_le L hc hdl) d
  have h2 := height_sign L hε (int_mem L ε)
  have h3 := height_sub_le L (zpow_mem hdl d) (int_mem L ε)
  rw [height_congr L hw (conj_wd d ε)]
  linarith

/- ### The field `ℚ(rb, rc, r)` -/

-- `r = i √(‖w‖² - 1)`.
private noncomputable def rr (d ε : ℤ) : ℂ := Complex.I * Real.sqrt (‖wd d ε‖ ^ 2 - 1)

private theorem rr_sq_eq {d ε : ℤ} (h : 1 ≤ ‖wd d ε‖ ^ 2) :
    rr d ε ^ 2 = 1 - wd d ε * (starRingEnd ℂ) (wd d ε) := by
  have hs : (Real.sqrt (‖wd d ε‖ ^ 2 - 1) : ℂ) ^ 2 = wd d ε * (starRingEnd ℂ) (wd d ε) - 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_one]
  rw [rr, mul_pow, hs, Complex.I_sq, neg_one_mul, neg_sub]

private theorem rr_sq_mem (d ε : ℤ) : rr d ε ^ 2 ∈ K1 := by
  by_cases h : 1 ≤ ‖wd d ε‖ ^ 2
  · rw [rr_sq_eq h]
    exact sub_mem (one_mem _) (mul_mem (wd_mem_K1 d ε) (conj_wd_mem_K1 d ε))
  · have : Real.sqrt (‖wd d ε‖ ^ 2 - 1) = 0 := Real.sqrt_eq_zero'.2 (by linarith)
    rw [rr, this]
    simp

-- `X ^ 2 - r ^ 2` over `ℚ(rb, rc)`.
private noncomputable def pR (d ε : ℤ) : K1[X] := X ^ 2 - C ⟨rr d ε ^ 2, rr_sq_mem d ε⟩

private theorem pR_monic (d ε : ℤ) : (pR d ε).Monic := monic_X_pow_sub_C _ two_ne_zero

private theorem pR_natDegree (d ε : ℤ) : (pR d ε).natDegree = 2 := natDegree_X_pow_sub_C _

private theorem aeval_rr (d ε : ℤ) : aeval (rr d ε) (pR d ε) = 0 := by
  rw [pR, map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self (rr d ε ^ 2)

-- `ℚ(rb, rc, r)`.
private noncomputable def Kd (d ε : ℤ) : IntermediateField ℚ ℂ := adjoinTop K1 (rr d ε)

private instance instFiniteDimensionalKd (d ε : ℤ) : FiniteDimensional ℚ (Kd d ε) :=
  finiteDimensional_adjoinTop K1 _ (pR d ε) (pR_monic d ε) (aeval_rr d ε)

private theorem finrank_Kd (d ε : ℤ) : Module.finrank ℚ (Kd d ε) ≤ 12 := by
  have h := finrank_adjoinTop_le K1 (rr d ε) (pR d ε) (pR_monic d ε) (aeval_rr d ε)
  rw [pR_natDegree] at h
  have := finrank_K1
  change Module.finrank ℚ (adjoinTop K1 (rr d ε)) ≤ 12
  omega

private theorem K1_le_Kd (d ε : ℤ) : K1 ≤ Kd d ε := le_adjoinTop K1 _

private theorem rr_mem_Kd (d ε : ℤ) : rr d ε ∈ Kd d ε := mem_adjoinTop K1 _

/- ### The identity behind the quadratic -/

private theorem quad_eq_mul_re {w u : ℂ} {ε : ℝ} (hu : ‖u‖ = 1) :
    w * u ^ 2 - 2 * (ε : ℂ) * u + (starRingEnd ℂ) w =
      u * (((2 * (w * u).re - 2 * ε : ℝ) : ℂ)) := by
  have huu : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have hre : (((w * u).re : ℝ) : ℂ) = (w * u + (starRingEnd ℂ) (w * u)) / 2 :=
    Complex.re_eq_add_conj (w * u)
  push_cast
  rw [hre, map_mul]
  linear_combination -(starRingEnd ℂ) w * huu

private theorem log_twelve_le : Real.log 12 ≤ 2584 / 1000 := by
  have h2 := Real.log_two_lt_d9
  have h6 := log_six_le
  rw [show (12 : ℝ) = 2 * 6 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num at h2 h6 ⊢
  linarith

private noncomputable def errScale (d : ℤ) (m : ℕ) : ℝ := Real.sqrt m * (|(d : ℝ)| + 4) / 1000

-- The far branch: `u = ξ^m` is close to a simple root `(ε + σ r) / w`.
private theorem I2_far (hM : XiSeparation) {m : ℕ} (hm : 10 ^ 95 ≤ m) (d ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    {η : ℝ} (hw1 : 1 ≤ ‖wd d ε‖ ^ 2) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hre : (wd d ε * xi ^ m).re ≠ ε)
    (hclose : ‖wd d ε * xi ^ m - ((ε : ℂ) + σ * rr d ε)‖ ≤ η) :
    Real.exp (-(errScale d m)) < η := by
  set w := wd d ε with hw
  set r := rr d ε with hr
  set t : ℂ := (ε : ℂ) + σ * r with ht
  set L := Kd d ε with hL
  have hs2 : Real.sqrt (‖w‖ ^ 2 - 1) ^ 2 = ‖w‖ ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε2 : (ε : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have htn : ‖t‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [ht, hr, rr, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hs2, hσ2, hε2]
  have hwn1 : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have htn' : ‖t‖ = ‖w‖ := by
    have := (sq_eq_sq₀ (norm_nonneg t) (norm_nonneg w)).1 htn
    exact this
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at htn'
    linarith
  have hK1L : K1 ≤ L := K1_le_Kd d ε
  have hbL : rb ∈ L := hK1L rb_mem_K1
  have hcL : rc ∈ L := hK1L rc_mem_K1
  have hdlL : dl ∈ L := hK1L dl_mem_K1
  have hcdlL : (starRingEnd ℂ) dl ∈ L := hK1L conj_dl_mem_K1
  have hwL : w ∈ L := hK1L (wd_mem_K1 d ε)
  have hcwL : (starRingEnd ℂ) w ∈ L := hK1L (conj_wd_mem_K1 d ε)
  have hrL : r ∈ L := rr_mem_Kd d ε
  have hεL : (ε : ℂ) ∈ L := int_mem L ε
  have hσL : (σ : ℂ) ∈ L := int_mem L σ
  have hσrL : (σ : ℂ) * r ∈ L := mul_mem hσL hrL
  have htL : t ∈ L := add_mem hεL hσrL
  have hxL : w / t ∈ L := div_mem hwL htL
  -- heights
  have hHw := height_wd_le L hbL hdlL d hε hwL
  have hHcw := height_cwd_le L hcL hcdlL d hε hcwL
  have hl2 : Real.log 2 < 6931471808 / 10000000000 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hHr : absLogHeight₁ (⟨r, hrL⟩ : L) ≤ 3248 / 10000 * |(d : ℝ)| + 3 / 2 * Real.log 2 := by
    have h1 := height_sq L hrL
    have hr2 : r ^ 2 = 1 - w * (starRingEnd ℂ) w := rr_sq_eq hw1
    have hmem : 1 - w * (starRingEnd ℂ) w ∈ L := sub_mem (one_mem L) (mul_mem hwL hcwL)
    rw [height_congr L (pow_mem hrL 2) hr2] at h1
    have h2 := height_sub_le L (one_mem L) (mul_mem hwL hcwL)
    have h3 := height_mul_le L hwL hcwL
    have h4 : absLogHeight₁ (⟨1, one_mem L⟩ : L) = 0 := by
      have : NumberField L := {}
      exact absLogHeight₁_one
    linarith
  have hHt : absLogHeight₁ (⟨t, htL⟩ : L) ≤ 3248 / 10000 * |(d : ℝ)| + 5 / 2 * Real.log 2 := by
    have h1 := height_add_le L hεL hσrL
    have h2 := height_mul_le L hσL hrL
    have h3 := height_sign L hε hεL
    have h4 := height_sign L hσ hσL
    linarith
  have hHx : absLogHeight₁ (⟨w / t, hxL⟩ : L) ≤ 6496 / 10000 * |(d : ℝ)| + 24262 / 10000 := by
    have h1 := height_div_le L hwL htL
    linarith
  have hBound : absLogHeight₁ (⟨w / t, hxL⟩ : L) ≤ |(d : ℝ)| + 3 := by
    linarith [abs_nonneg (d : ℝ)]
  have hΛe : xi ^ m * (w / t) - 1 = (w * xi ^ m - t) / t := by field_simp
  have hΛ : xi ^ m * (w / t) - 1 ≠ 0 := by
    rw [hΛe]
    refine div_ne_zero ?_ ht0
    intro h0
    apply hre
    have : w * xi ^ m = t := by linear_combination h0
    rw [this, ht, hr, rr]
    simp
  have key := hM L hK1L (finrank_Kd d ε) m hm _ hxL _ hBound hΛ
  rw [hΛe, norm_div, htn'] at key
  have hΛle : ‖w * xi ^ m - t‖ / ‖w‖ ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ ‖w * xi ^ m - t‖ := norm_nonneg _
    nlinarith
  rw [add_assoc, show (3 : ℝ) + 1 = 4 by norm_num] at key
  exact key.trans_le hΛle

-- The near branch: `u = ξ^m` is close to `ε / w`.
private theorem I2_near (hM : XiSeparation) {m : ℕ} (hm : 10 ^ 95 ≤ m) (d ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    {η : ℝ} (hre : (wd d ε * xi ^ m).re ≠ ε) (hclose : ‖wd d ε * xi ^ m - ε‖ ≤ η) :
    Real.exp (-(errScale d m)) < η := by
  set w := wd d ε with hw
  have hwK : w ∈ K1 := wd_mem_K1 d ε
  have hεK : (ε : ℂ) ∈ K1 := int_mem K1 ε
  have hxK : w * ε ∈ K1 := mul_mem hwK hεK
  have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεn : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  -- heights
  have hHw := height_wd_le K1 rb_mem_K1 dl_mem_K1 d hε hwK
  have hHε := height_sign K1 hε hεK
  have hHx : absLogHeight₁ (⟨w * ε, hxK⟩ : K1) ≤ 3248 / 10000 * |(d : ℝ)| + Real.log 2 := by
    have := height_mul_le K1 hwK hεK
    linarith
  have hBound : absLogHeight₁ (⟨w * ε, hxK⟩ : K1) ≤ |(d : ℝ)| + 3 := by
    linarith [abs_nonneg (d : ℝ), Real.log_two_lt_d9]
  have hΛe : xi ^ m * (w * ε) - 1 = ε * (w * xi ^ m - ε) := by linear_combination hε2
  have hΛ : xi ^ m * (w * ε) - 1 ≠ 0 := by
    rw [hΛe]
    refine mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) ?_
    intro h0
    apply hre
    have : w * xi ^ m = ε := by linear_combination h0
    rw [this]
    simp
  have key := hM K1 le_rfl (finrank_K1.trans (by decide)) m hm _ hxK _ hBound hΛ
  rw [add_assoc, show (3 : ℝ) + 1 = 4 by norm_num, hΛe, norm_mul, hεn, one_mul] at key
  exact key.trans_le hclose

private theorem I2 (hM : XiSeparation) {n m : ℕ} {d : ℤ} (hd : (n : ℤ) = 2 * m + d)
    (hmBig : 10 ^ 95 ≤ m)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : perrinNeg n = ε * perrinNeg m ^ 2) :
    (m : ℝ) * Real.log sa < Real.log 6 + errScale d m := by
  have hm : 13 ≤ m := by omega
  have hra := ra_pos
  have hm1 : 1 ≤ m := by omega
  set η : ℝ := 8 * ra⁻¹ ^ m with hηdef
  have hη0 : 0 < η := by
    have := ra_inv_pow_pos m
    positivity
  have hram : 32 ≤ ra ^ m := by
    have h13 : (13247 / 10000 : ℝ) ^ 13 ≤ ra ^ 13 := pow_le_pow_left₀ (by norm_num) ra_gt.le 13
    have hm13 : ra ^ 13 ≤ ra ^ m := pow_le_pow_right₀ one_lt_ra.le hm
    norm_num at h13
    linarith
  have hη4 : η ≤ 1 / 4 := by
    rw [hηdef, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hra m)]
    linarith
  set w := wd d ε with hw
  set u := xi ^ m with hu
  have hun : ‖u‖ = 1 := by rw [hu, norm_pow, norm_xi, one_pow]
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> norm_num
  have hQeq : w * u ^ 2 - 2 * ((ε : ℝ) : ℂ) * u + (starRingEnd ℂ) w = quadF d ε u := by
    rw [hw, conj_wd, quadF, wd]
    push_cast
    ring
  have hQ : ‖w * u ^ 2 - 2 * ((ε : ℝ) : ℂ) * u + (starRingEnd ℂ) w‖ ≤ η := by
    rw [hQeq]
    exact quad_bound hd hε h
  have hQne : quadF d ε u ≠ 0 := by
    intro h0
    have hid := quad_identity hd (ε : ℂ)
    rw [← hu, h0, mul_zero] at hid
    have hh : (perrinNeg n : ℂ) - (ε : ℂ) * (perrinNeg m : ℂ) ^ 2 = 0 := by
      rw [h]
      push_cast
      ring
    rw [hh, zero_sub] at hid
    apply err_ne_zero (n := n) hm1 hε
    have h1 : ((ra⁻¹ ^ n + ε * ra⁻¹ ^ (2 * m) - 2 * ε * ra⁻¹ ^ m * perrinNeg m : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination hid
    have h2 : ra⁻¹ ^ n + ε * ra⁻¹ ^ (2 * m) - 2 * ε * ra⁻¹ ^ m * perrinNeg m = 0 := by
      exact_mod_cast h1
    rw [show 2 * m = m + m by ring, pow_add] at h2
    linear_combination -h2
  have hre : (w * u).re ≠ ε := by
    intro h0
    apply hQne
    rw [← hQeq, quad_eq_mul_re hun, h0]
    simp
  have hmain : Real.exp (-(errScale d m)) < 2 * Real.sqrt η := by
    by_cases hbr : 1 + η ≤ ‖w‖ ^ 2
    · obtain ⟨σ, hσ, hclose⟩ := (root_approx hεr hun hη0 hη4 hQ).1 hbr
      obtain ⟨σ', hσ', hσσ⟩ : ∃ σ' : ℤ, (σ' = 1 ∨ σ' = -1) ∧ (σ' : ℝ) = σ := by
        rcases hσ with rfl | rfl
        · exact ⟨1, Or.inl rfl, by norm_num⟩
        · exact ⟨-1, Or.inr rfl, by norm_num⟩
      refine I2_far hM hmBig d ε hε (by linarith) σ' hσ' hre ?_
      rw [← hσσ] at hclose
      convert hclose using 3
      push_cast
      rfl
    · push Not at hbr
      obtain ⟨hclose, _⟩ := (root_approx hεr hun hη0 hη4 hQ).2 hbr
      refine I2_near hM hmBig d ε hε hre ?_
      convert hclose using 2
  -- conclude
  have hX := Real.exp_pos (-(errScale d m))
  have hsq : Real.exp (-(errScale d m)) ^ 2 < 4 * η := by
    have h1 := pow_lt_pow_left₀ hmain hX.le two_ne_zero
    rw [mul_pow, Real.sq_sqrt hη0.le] at h1
    linarith
  have hlog := Real.log_lt_log (by positivity) hsq
  rw [← Real.exp_nat_mul, Real.log_exp, hηdef,
    show (4 : ℝ) * (8 * ra⁻¹ ^ m) = 32 * ra⁻¹ ^ m by ring,
    Real.log_mul (by norm_num) (ra_inv_pow_pos m).ne', Real.log_pow, Real.log_inv] at hlog
  have hra2 : Real.log ra = 2 * Real.log sa := by
    rw [← sa_sq, Real.log_pow]
    push_cast
    ring
  have h32 : Real.log 32 ≤ 2 * Real.log 6 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [hra2] at hlog
  push_cast at hlog
  nlinarith

end

end MetaMathlibExt.PerrinNegSq

/-
# Points of the unit circle as `exp (2 π i x)`, and Jordan's inequality
-/

namespace MetaMathlibExt.PerrinNegSq

open Complex

section

-- `exp (2 π i x)`.
private noncomputable def ex (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

private theorem ex_sub_round (x : ℝ) : ex x = ex (x - round x) := by
  unfold ex
  have h := Complex.exp_int_mul_two_pi_mul_I (round x)
  rw [show (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.pi * (x - round x) : ℝ) : ℂ) +
        (round x : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast
    ring, Complex.exp_add, h, mul_one]

private theorem norm_ex_sub_one_ge (x : ℝ) : 4 * distToNearestInt x ≤ ‖ex x - 1‖ := by
  rw [ex_sub_round]
  unfold ex distToNearestInt
  set y := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have e : 2 * Real.pi * y / 2 = Real.pi * y := by ring
  rw [e]
  have hpi := Real.pi_pos
  have hj : 2 / Real.pi * (Real.pi * |y|) ≤ Real.sin (Real.pi * |y|) :=
    Real.mul_le_sin (by positivity) (by nlinarith)
  have hyl : y ≤ 1 / 2 := le_trans (le_abs_self y) hy2
  have hyg : -(1 / 2) ≤ y := by have := neg_abs_le y; linarith
  have hs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith))]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))]
  rw [hs]
  have : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
  linarith

private theorem norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ 2 * Real.pi * distToNearestInt x := by
  rw [ex_sub_round]
  unfold ex distToNearestInt
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - round x))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  exact h

private theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  simp only [ex, mul_add, Complex.ofReal_add, Complex.exp_add]

private theorem ex_nat_mul (k : ℕ) (x : ℝ) : ex (k * x) = ex x ^ k := by
  let χ : ℝ →+ Additive ℂ :=
    { toFun := fun t => Additive.ofMul (ex t)
      map_zero' := congrArg Additive.ofMul (show ex 0 = 1 by simp [ex])
      map_add' := fun a b => congrArg Additive.ofMul (ex_add a b) }
  rw [← nsmul_eq_mul]
  exact congrArg Additive.toMul (map_nsmul χ k x)

private theorem ex_int (n : ℤ) : ex n = 1 := by
  unfold ex
  rw [show (Complex.I * ((2 * Real.pi * n : ℝ) : ℂ)) = (n : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast
    ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

-- A point of the unit circle is `ex` of its argument over `2π`.
private theorem ex_arg {v : ℂ} (hv : ‖v‖ = 1) : ex (Complex.arg v / (2 * Real.pi)) = v := by
  unfold ex
  have h := Complex.norm_mul_exp_arg_mul_I v
  rw [hv, Complex.ofReal_one, one_mul] at h
  have hpi := Real.pi_pos
  have e : Complex.I * ((2 * Real.pi * (Complex.arg v / (2 * Real.pi)) : ℝ) : ℂ) =
      (Complex.arg v : ℂ) * Complex.I := by
    rw [show 2 * Real.pi * (Complex.arg v / (2 * Real.pi)) = Complex.arg v by field_simp]
    ring
  rw [e, h]

end

end MetaMathlibExt.PerrinNegSq

/-
# Baker–Davenport reduction in multiplicative form
-/

namespace MetaMathlibExt.PerrinNegSq

open Complex

section

-- `κ` with `ξ = exp (2 π i κ)`.
private noncomputable def kappa : ℝ := Complex.arg xi / (2 * Real.pi)

private theorem ex_kappa : ex kappa = xi := ex_arg norm_xi

private theorem xi_im_pos : 0 < xi.im := by
  rw [xi_def, Complex.div_im]
  have hn : 0 < Complex.normSq rb := Complex.normSq_pos.2 rb_ne_zero
  have hra := ra_pos
  have hry := ry_pos
  have e : rc.im * rb.re / Complex.normSq rb - rc.re * rb.im / Complex.normSq rb =
      ra * ry / Complex.normSq rb := by
    rw [← sub_div]
    congr 1
    simp only [rb_def, rc_def]
    ring
  rw [e]
  positivity

private theorem kappa_nonneg : 0 ≤ kappa := by
  unfold kappa
  have := Complex.arg_nonneg_iff.2 xi_im_pos.le
  have hpi := Real.pi_pos
  positivity

private theorem distToNearestInt_le_of_norm (x : ℝ) : distToNearestInt x ≤ ‖ex x - 1‖ / 4 := by
  have := norm_ex_sub_one_ge x
  linarith

-- The reduction: from a small `‖ξ^r v - 1‖` with `r ≤ M`, a bound on the exponent `w`.
private theorem bd_reduce {M q : ℕ} (hq : 0 < q) {v : ℂ} (hv : ‖v‖ = 1) {A B : ℝ} (hA : 0 < A)
    (hB : 1 < B) {X V : ℝ} (hX : ‖xi ^ q - 1‖ ≤ X) (hV : V ≤ ‖v ^ q - 1‖)
    (hε : 0 < V / (2 * Real.pi) - M * X / 4)
    {r w : ℕ} (hr : r ≤ M) (hsmall : ‖xi ^ r * v - 1‖ < 4 * (A * B⁻¹ ^ w)) :
    (w : ℝ) < Real.log (A * q / (V / (2 * Real.pi) - M * X / 4)) / Real.log B := by
  have hpi := Real.pi_pos
  set ν := Complex.arg v / (2 * Real.pi) with hν
  set μ := Int.fract ν with hμ
  have hexν : ex ν = v := ex_arg hv
  have hexμ : ex μ = v := by
    rw [hμ, Int.fract, show ν - (⌊ν⌋ : ℝ) = ν + ((-⌊ν⌋ : ℤ) : ℝ) by push_cast; ring, ex_add,
      ex_int, mul_one, hexν]
  have hμ0 : 0 ≤ μ := Int.fract_nonneg ν
  have hk0 := kappa_nonneg
  -- the small linear form
  have hlin : distToNearestInt (r * kappa + μ) < A * B⁻¹ ^ w := by
    have e : ex (r * kappa + μ) = xi ^ r * v := by
      rw [ex_add, ex_nat_mul, ex_kappa, hexμ]
    have := distToNearestInt_le_of_norm (r * kappa + μ)
    rw [e] at this
    linarith
  have hs0 : 0 ≤ round ((r : ℝ) * kappa + μ) := by
    rw [round_eq]
    apply Int.floor_nonneg.2
    have : 0 ≤ (r : ℝ) * kappa := by positivity
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = round ((r : ℝ) * kappa + μ) := ⟨_, Int.toNat_of_nonneg hs0⟩
  have hlin' : |(r : ℝ) * kappa - s + μ| < A * B⁻¹ ^ w := by
    have : ((s : ℕ) : ℝ) = ((round ((r : ℝ) * kappa + μ) : ℤ) : ℝ) := by exact_mod_cast hs
    unfold distToNearestInt at hlin
    rw [this]
    calc |(r : ℝ) * kappa - (round ((r : ℝ) * kappa + μ) : ℝ) + μ|
        = |(r : ℝ) * kappa + μ - round ((r : ℝ) * kappa + μ)| := by ring_nf
      _ < _ := hlin
  -- the Baker–Davenport constant
  set eps := |μ * (q : ℝ) - (round (μ * (q : ℝ)) : ℝ)| -
    (M : ℝ) * |kappa * (q : ℝ) - (round (kappa * (q : ℝ)) : ℝ)| with heps
  have hkq : |kappa * (q : ℝ) - (round (kappa * (q : ℝ)) : ℝ)| ≤ X / 4 := by
    have h := distToNearestInt_le_of_norm (kappa * q)
    unfold distToNearestInt at h
    have e : ex (kappa * q) = xi ^ q := by rw [mul_comm, ex_nat_mul, ex_kappa]
    rw [e] at h
    linarith
  have hμq : V / (2 * Real.pi) ≤ |μ * (q : ℝ) - (round (μ * (q : ℝ)) : ℝ)| := by
    have h := norm_ex_sub_one_le (μ * q)
    unfold distToNearestInt at h
    have e : ex (μ * q) = v ^ q := by rw [mul_comm, ex_nat_mul, hexμ]
    rw [e] at h
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hepsge : V / (2 * Real.pi) - M * X / 4 ≤ eps := by
    rw [heps]
    have : (M : ℝ) * |kappa * (q : ℝ) - (round (kappa * (q : ℝ)) : ℝ)| ≤ M * (X / 4) :=
      mul_le_mul_of_nonneg_left hkq (Nat.cast_nonneg M)
    linarith
  have hepspos : 0 < eps := lt_of_lt_of_le hε hepsge
  have hbd := bakerDavenport_reduction_absolute_general M q hq kappa A μ B eps hA hB heps hepspos
  by_contra hw
  push Not at hw
  apply hbd
  refine ⟨r, s, w, hr, ?_, hlin'⟩
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_trans ?_ hw
  apply div_le_div_of_nonneg_right _ hlogB.le
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hε hepsge

end

end MetaMathlibExt.PerrinNegSq

/-
# Fixed-point ball arithmetic in `ℂ`

A ball has an integer center `(re + im i) / 2^1024` and an `ℓ¹` radius `rad / 2^1024`. Every
operation is sound: the result contains the exact result whenever the inputs contain the exact
inputs. All operations are integer computations, so the kernel can evaluate them.
-/

namespace MetaMathlibExt.PerrinNegSq

section

/-- The denominator $2^{1024}$ used to enclose complex numbers by rational balls. -/
@[irreducible, expose] public def scale : ℕ := 2 ^ 1024

private theorem scale_pos_nat : 0 < scale := by
  unfold scale
  positivity

/-- The denominator of the complex balls is positive as a real number. -/
public theorem scale_pos : (0 : ℝ) < scale := by exact_mod_cast scale_pos_nat

private theorem scale_pos' : (0 : ℤ) < scale := by exact_mod_cast scale_pos_nat

-- The `ℓ¹` norm of a complex number.
private noncomputable def n1 (z : ℂ) : ℝ := |z.re| + |z.im|

private theorem n1_nonneg (z : ℂ) : 0 ≤ n1 z := by
  unfold n1
  positivity

private theorem n1_add_le (z w : ℂ) : n1 (z + w) ≤ n1 z + n1 w := by
  unfold n1
  simp only [Complex.add_re, Complex.add_im]
  linarith [abs_add_le z.re w.re, abs_add_le z.im w.im]

private theorem n1_mul_le (z w : ℂ) : n1 (z * w) ≤ n1 z * n1 w := by
  unfold n1
  simp only [Complex.mul_re, Complex.mul_im]
  have h1 := abs_sub (z.re * w.re) (z.im * w.im)
  have h2 := abs_add_le (z.re * w.im) (z.im * w.re)
  rw [abs_mul, abs_mul] at h1 h2
  nlinarith [abs_nonneg z.re, abs_nonneg z.im, abs_nonneg w.re, abs_nonneg w.im]

private theorem norm_le_n1 (z : ℂ) : ‖z‖ ≤ n1 z := by
  unfold n1
  exact Complex.norm_le_abs_re_add_abs_im z

/-- A complex ball with center `(re + im * I) / scale` and radius `rad / scale`
for the sum of absolute real and imaginary parts. -/
public structure CBall where
  re : ℤ
  im : ℤ
  rad : ℕ

/-- The sum of the absolute values of two integer coordinates. -/
@[expose] public def l1 (a b : ℤ) : ℕ := a.natAbs + b.natAbs

private theorem l1_cast (a b : ℤ) : ((l1 a b : ℕ) : ℝ) = |(a : ℝ)| + |(b : ℝ)| := by
  unfold l1
  rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

/-- The complex center obtained by dividing both integer coordinates by `scale`. -/
@[expose] public noncomputable def CBall.center (B : CBall) : ℂ := ⟨B.re / scale, B.im / scale⟩

private theorem n1_center (B : CBall) : n1 B.center = (l1 B.re B.im : ℝ) / scale := by
  unfold n1 CBall.center
  simp only
  rw [l1_cast, abs_div, abs_div, abs_of_pos scale_pos]
  ring

-- Membership of a complex number in a ball.
private def CBall.Mem (B : CBall) (z : ℂ) : Prop := n1 (z - B.center) ≤ B.rad / scale

-- Rounding error of floor division by the scale.
private theorem ediv_scale_err (N : ℤ) :
    |(N : ℝ) / scale ^ 2 - ((N / (scale : ℤ) : ℤ) : ℝ) / scale| ≤ 1 / scale := by
  have hs := scale_pos
  have hs' := scale_pos'
  have h := Int.mul_ediv_add_emod N scale
  have h0 := Int.emod_nonneg N hs'.ne'
  have h1 := Int.emod_lt_of_pos N hs'
  set r := N % (scale : ℤ)
  set q := N / (scale : ℤ)
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have hr1 : (r : ℝ) < scale := by exact_mod_cast h1
  have hN : (N : ℝ) = r + scale * q := by
    have : (N : ℤ) = r + scale * q := by rw [← h]; ring
    exact_mod_cast this
  rw [hN]
  have e : ((r : ℝ) + scale * q) / scale ^ 2 - q / scale = r / scale ^ 2 := by
    field_simp
    ring
  rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hs]
  nlinarith

private theorem nat_div_scale_le (X : ℕ) :
    (X : ℝ) / scale ^ 2 ≤ ((X / scale : ℕ) + 1 : ℝ) / scale := by
  have hs := scale_pos
  have h := Nat.div_add_mod X scale
  have h1 := Nat.mod_lt X scale_pos_nat
  have hX : (X : ℝ) = scale * (X / scale : ℕ) + (X % scale : ℕ) := by exact_mod_cast h.symm
  have hr : ((X % scale : ℕ) : ℝ) < scale := by exact_mod_cast h1
  rw [hX, div_le_div_iff₀ (by positivity) hs]
  nlinarith

/-- Enclose the product by rounding both coordinates down and increasing the radius. -/
@[expose] public def CBall.mul (A B : CBall) : CBall where
  re := (A.re * B.re - A.im * B.im) / scale
  im := (A.re * B.im + A.im * B.re) / scale
  rad := (A.rad * (l1 B.re B.im + B.rad) + l1 A.re A.im * B.rad) / scale + 3

private theorem CBall.mul_mem {A B : CBall} {z w : ℂ} (hz : A.Mem z) (hw : B.Mem w) :
    (A.mul B).Mem (z * w) := by
  unfold CBall.Mem at *
  have hs := scale_pos
  set cA := A.center
  set cB := B.center
  have hcA := n1_center A
  have hcB := n1_center B
  -- the product error
  have e1 : z * w - cA * cB = (z - cA) * w + cA * (w - cB) := by ring
  have hw' : n1 w ≤ n1 cB + B.rad / scale := by
    have := n1_add_le (w - cB) cB
    rw [sub_add_cancel] at this
    linarith
  have h1 : n1 (z * w - cA * cB) ≤
      (A.rad * (l1 B.re B.im + B.rad) + l1 A.re A.im * B.rad : ℕ) / (scale : ℝ) ^ 2 := by
    rw [e1]
    calc n1 ((z - cA) * w + cA * (w - cB)) ≤ n1 ((z - cA) * w) + n1 (cA * (w - cB)) :=
          n1_add_le _ _
      _ ≤ n1 (z - cA) * n1 w + n1 cA * n1 (w - cB) :=
          add_le_add (n1_mul_le _ _) (n1_mul_le _ _)
      _ ≤ (A.rad / scale) * (n1 cB + B.rad / scale) + n1 cA * (B.rad / scale) := by
          gcongr
          · exact n1_nonneg _
          · exact n1_nonneg _
      _ = _ := by
          rw [hcA, hcB]
          push_cast
          field_simp
  -- the rounding of the center
  have h2 : n1 (cA * cB - (A.mul B).center) ≤ 2 / scale := by
    have hre := ediv_scale_err (A.re * B.re - A.im * B.im)
    have him := ediv_scale_err (A.re * B.im + A.im * B.re)
    unfold n1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, cA, cB,
      CBall.center, CBall.mul]
    push_cast at hre him
    have e2 : (A.re : ℝ) / scale * (B.re / scale) - A.im / scale * (B.im / scale) =
        ((A.re : ℝ) * B.re - A.im * B.im) / scale ^ 2 := by ring
    have e3 : (A.re : ℝ) / scale * (B.im / scale) + A.im / scale * (B.re / scale) =
        ((A.re : ℝ) * B.im + A.im * B.re) / scale ^ 2 := by ring
    rw [e2, e3]
    have := add_le_add hre him
    calc _ ≤ 1 / (scale : ℝ) + 1 / scale := this
      _ = 2 / scale := by ring
  have h3 := nat_div_scale_le (A.rad * (l1 B.re B.im + B.rad) + l1 A.re A.im * B.rad)
  have e4 : z * w - (A.mul B).center = (z * w - cA * cB) + (cA * cB - (A.mul B).center) := by
    ring
  rw [e4]
  calc n1 ((z * w - cA * cB) + (cA * cB - (A.mul B).center))
      ≤ n1 (z * w - cA * cB) + n1 (cA * cB - (A.mul B).center) := n1_add_le _ _
    _ ≤ (((A.rad * (l1 B.re B.im + B.rad) + l1 A.re A.im * B.rad) / scale : ℕ) + 1 : ℝ) /
          scale + 2 / scale := by linarith
    _ = ((A.mul B).rad : ℝ) / scale := by
          simp only [CBall.mul]
          push_cast
          ring

-- Conjugate of a ball.
private def CBall.conj (A : CBall) : CBall := ⟨A.re, -A.im, A.rad⟩

private theorem CBall.conj_mem {A : CBall} {z : ℂ} (hz : A.Mem z) :
    A.conj.Mem ((starRingEnd ℂ) z) := by
  unfold CBall.Mem at *
  have e : n1 ((starRingEnd ℂ) z - A.conj.center) = n1 (z - A.center) := by
    unfold n1 CBall.center CBall.conj
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    push_cast
    congr 1
    rw [← abs_neg]
    congr 1
    ring
  rw [e]
  exact hz

/-- The ball of radius zero centered at the given integer. -/
@[expose] public def CBall.ofInt (k : ℤ) : CBall := ⟨k * scale, 0, 0⟩

private theorem CBall.ofInt_mem (k : ℤ) : (CBall.ofInt k).Mem (k : ℂ) := by
  unfold CBall.Mem
  have hs := scale_pos
  have e : (k : ℂ) - (CBall.ofInt k).center = 0 := by
    apply Complex.ext <;> simp [CBall.center, CBall.ofInt, scale_pos.ne']
  rw [e]
  unfold n1
  simp [CBall.ofInt]

/-- Binary exponentiation with an accumulator. Each unit of fuel processes one
low bit of the exponent. When the fuel runs out, return the accumulator. -/
@[expose] public def CBall.powAux : ℕ → CBall → CBall → ℕ → CBall
  | 0, _, acc, _ => acc
  | f + 1, A, acc, n =>
    if n = 0 then acc else
      CBall.powAux f (A.mul A) (if n % 2 = 1 then acc.mul A else acc) (n / 2)

private theorem CBall.powAux_mem (f : ℕ) :
    ∀ (A acc : CBall) (n : ℕ) (x y : ℂ), A.Mem x → acc.Mem y →
    n < 2 ^ f → (CBall.powAux f A acc n).Mem (y * x ^ n) := by
  induction f with
  | zero =>
    intro A acc n x y _ hy hn
    have : n = 0 := by simpa using hn
    subst this
    simpa [CBall.powAux] using hy
  | succ f ih =>
    intro A acc n x y hx hy hn
    unfold CBall.powAux
    split_ifs with h0 h1
    · subst h0
      simpa using hy
    · have := ih (A.mul A) (acc.mul A) (n / 2) (x * x) (y * x) (CBall.mul_mem hx hx)
        (CBall.mul_mem hy hx) (by rw [pow_succ] at hn; omega)
      have e : y * x * (x * x) ^ (n / 2) = y * x ^ n := by
        rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
        congr 2
        omega
      rwa [e] at this
    · have := ih (A.mul A) acc (n / 2) (x * x) y (CBall.mul_mem hx hx) hy
        (by rw [pow_succ] at hn; omega)
      have e : y * (x * x) ^ (n / 2) = y * x ^ n := by
        rw [← sq, ← pow_mul]
        congr 2
        omega
      rwa [e] at this

/-- Enclose the power of a ball for exponents below `2 ^ 400` by binary exponentiation. -/
@[expose] public def CBall.pow (A : CBall) (n : ℕ) : CBall := CBall.powAux 400 A (CBall.ofInt 1) n

private theorem CBall.pow_mem {A : CBall} {x : ℂ} (hx : A.Mem x) (n : ℕ) (hn : n < 2 ^ 400) :
    (A.pow n).Mem (x ^ n) := by
  have := CBall.powAux_mem 400 A (CBall.ofInt 1) n x 1 hx (by simpa using CBall.ofInt_mem 1) hn
  rw [one_mul] at this
  exact this

/- ### Reading bounds off a ball -/

/-- An integer upper bound for `scale * ‖z - 1‖` for points `z` in the ball. -/
@[expose] public def CBall.distOneUpper (B : CBall) : ℕ := l1 (B.re - scale) B.im + B.rad

private theorem CBall.norm_sub_one_le {B : CBall} {z : ℂ} (hz : B.Mem z) :
    ‖z - 1‖ ≤ (B.distOneUpper : ℝ) / scale := by
  unfold CBall.Mem at hz
  have hs := scale_pos
  have e : z - 1 = (z - B.center) + (B.center - 1) := by ring
  have h1 : n1 (B.center - 1) = (l1 (B.re - scale) B.im : ℝ) / scale := by
    unfold n1 CBall.center
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [l1_cast, abs_div, abs_of_pos hs]
    push_cast
    rw [show (B.re : ℝ) / scale - 1 = (B.re - scale) / scale by field_simp, abs_div,
      abs_of_pos hs]
    ring
  calc ‖z - 1‖ ≤ n1 (z - 1) := norm_le_n1 _
    _ ≤ n1 (z - B.center) + n1 (B.center - 1) := by rw [e]; exact n1_add_le _ _
    _ ≤ _ := by
        rw [h1]
        unfold CBall.distOneUpper
        push_cast
        rw [add_div]
        linarith

/-- If twice the Euclidean distance from `z` to the center of `B` is at most its
radius, the computed ball for `t * z ^ n` bounds its distance to one. Here `t`
is an integer and the natural exponent `n` is less than `2 ^ 400`. -/
public theorem CBall.norm_mul_pow_sub_one_le {B : CBall} {z : ℂ}
    (h : 2 * ‖z - B.center‖ ≤ B.rad / (scale : ℝ)) (t : ℤ) (n : ℕ) (hn : n < 2 ^ 400) :
    ‖(t : ℂ) * z ^ n - 1‖ ≤ (((ofInt t).mul (B.pow n)).distOneUpper : ℝ) / scale := by
  have hz : B.Mem z := by
    rw [two_mul] at h
    exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans h
  exact norm_sub_one_le (mul_mem (ofInt_mem t) (pow_mem hz n hn))

end

end MetaMathlibExt.PerrinNegSq

/-
# Ball enclosures of the roots
-/

namespace MetaMathlibExt.PerrinNegSq

section

private theorem mem_real_iff {B : CBall} (him : B.im = 0) {x : ℝ} :
    B.Mem (x : ℂ) ↔ |x - B.re / scale| ≤ B.rad / scale := by
  unfold CBall.Mem n1 CBall.center
  simp [him]

/- ### The roots -/

-- `ra · 2^1024`, rounded.
private def raA : ℤ :=
  238143637736771085623052567300623401851466012532684716544964434424237056 * 10 ^ 237 +
    351352654625359501748728015618031817863307912145480604799050046391779693 * 10 ^ 165 +
    783360779869448476228143880572450568221228841830449511262808407687778859 * 10 ^ 93 +
    161946381816768943127147258720008543339337536201469060626806278380862641 * 10 ^ 21 +
    334507859991606911461

-- `ry · 2^1024`, rounded.
private def ryY : ℤ :=
  101080601870813169423881323458048081548789627399884524834327616927923687 * 10 ^ 237 +
    601613729460181960430524102438603869281752243941191979345795061342448703 * 10 ^ 165 +
    901016518391272131457375234698192719018806575884697290481231767017106167 * 10 ^ 93 +
    436880076815865317205960365306067782900268992667824389959991264975250965 * 10 ^ 21 +
    959274608726714323961

-- A ball around `ra`.
private def raBall : CBall := ⟨raA, 0, 1⟩

private theorem raA_lo : (raA - 1) ^ 3 - (raA - 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 < 0 := by
  decide +kernel

private theorem raA_hi : 0 < (raA + 1) ^ 3 - (raA + 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 := by
  decide +kernel

private theorem raA_ge : (scale : ℤ) ≤ raA - 1 := by decide +kernel

private theorem ra_near : |ra - raA / scale| ≤ 1 / scale := by
  have hs := scale_pos
  have hge : (scale : ℝ) ≤ raA - 1 := by exact_mod_cast raA_ge
  have hlo : ((raA : ℝ) - 1) / scale ≤ ra := by
    have h := ra_bracket (lo := ((raA : ℝ) - 1) / scale) (hi := ((raA : ℝ) + 1) / scale)
      (by rw [le_div_iff₀ hs]; linarith)
      (by
        have h0 : (((raA - 1) ^ 3 - (raA - 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 : ℤ) : ℝ) < 0 :=
          by
          exact_mod_cast raA_lo
        push_cast at h0
        have e : (((raA : ℝ) - 1) / scale) ^ 3 - ((raA : ℝ) - 1) / scale - 1 =
            (((raA : ℝ) - 1) ^ 3 - ((raA : ℝ) - 1) * scale ^ 2 - scale ^ 3) / scale ^ 3 := by
          field_simp
        rw [e]
        exact div_neg_of_neg_of_pos h0 (by positivity))
      (by rw [le_div_iff₀ hs]; linarith)
      (by
        have h0 : (0 : ℝ) <
            (((raA + 1) ^ 3 - (raA + 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 : ℤ)) := by
          exact_mod_cast raA_hi
        push_cast at h0
        have e : (((raA : ℝ) + 1) / scale) ^ 3 - ((raA : ℝ) + 1) / scale - 1 =
            (((raA : ℝ) + 1) ^ 3 - ((raA : ℝ) + 1) * scale ^ 2 - scale ^ 3) / scale ^ 3 := by
          field_simp
        rw [e]
        exact div_pos h0 (by positivity))
    exact h.1.le
  have hhi : ra ≤ ((raA : ℝ) + 1) / scale := by
    have h := ra_bracket (lo := ((raA : ℝ) - 1) / scale) (hi := ((raA : ℝ) + 1) / scale)
      (by rw [le_div_iff₀ hs]; linarith)
      (by
        have h0 : (((raA - 1) ^ 3 - (raA - 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 : ℤ) : ℝ) < 0 :=
          by
          exact_mod_cast raA_lo
        push_cast at h0
        have e : (((raA : ℝ) - 1) / scale) ^ 3 - ((raA : ℝ) - 1) / scale - 1 =
            (((raA : ℝ) - 1) ^ 3 - ((raA : ℝ) - 1) * scale ^ 2 - scale ^ 3) / scale ^ 3 := by
          field_simp
        rw [e]
        exact div_neg_of_neg_of_pos h0 (by positivity))
      (by rw [le_div_iff₀ hs]; linarith)
      (by
        have h0 : (0 : ℝ) <
            (((raA + 1) ^ 3 - (raA + 1) * (scale : ℤ) ^ 2 - (scale : ℤ) ^ 3 : ℤ)) := by
          exact_mod_cast raA_hi
        push_cast at h0
        have e : (((raA : ℝ) + 1) / scale) ^ 3 - ((raA : ℝ) + 1) / scale - 1 =
            (((raA : ℝ) + 1) ^ 3 - ((raA : ℝ) + 1) * scale ^ 2 - scale ^ 3) / scale ^ 3 := by
          field_simp
        rw [e]
        exact div_pos h0 (by positivity))
    exact h.2.le
  rw [abs_le]
  constructor
  · rw [sub_div] at hlo
    have : (1 : ℝ) / scale = 1 / scale := rfl
    linarith
  · rw [add_div] at hhi
    linarith

private theorem raBall_mem : raBall.Mem (ra : ℂ) := by
  rw [mem_real_iff rfl]
  simpa [raBall] using ra_near

private theorem ryY_lo : 4 * (ryY - 4) ^ 2 ≤ 3 * (raA - 1) ^ 2 - 4 * (scale : ℤ) ^ 2 := by
  decide +kernel

private theorem ryY_hi : 3 * (raA + 1) ^ 2 - 4 * (scale : ℤ) ^ 2 ≤ 4 * (ryY + 4) ^ 2 := by
  decide +kernel

private theorem ryY_ge : 4 ≤ ryY := by decide +kernel

private theorem ry_near : |ry - ryY / scale| ≤ 4 / scale := by
  have hs := scale_pos
  have hra := ra_near
  have hlo : ((raA : ℝ) - 1) / scale ≤ ra := by
    rw [sub_div]
    linarith [(abs_le.1 hra).1]
  have hhi : ra ≤ ((raA : ℝ) + 1) / scale := by
    rw [add_div]
    linarith [(abs_le.1 hra).2]
  have hge : (scale : ℝ) ≤ raA - 1 := by exact_mod_cast raA_ge
  have hlo0 : 0 ≤ ((raA : ℝ) - 1) / scale := div_nonneg (by linarith) hs.le
  have h1 : (4 : ℝ) * (ryY - 4) ^ 2 ≤ 3 * (raA - 1) ^ 2 - 4 * scale ^ 2 := by
    exact_mod_cast ryY_lo
  have h2 : (3 : ℝ) * (raA + 1) ^ 2 - 4 * scale ^ 2 ≤ 4 * (ryY + 4) ^ 2 := by
    exact_mod_cast ryY_hi
  have h3 : (4 : ℝ) ≤ ryY := by exact_mod_cast ryY_ge
  have hsq_lo : (((raA : ℝ) - 1) / scale) ^ 2 ≤ ra ^ 2 := pow_le_pow_left₀ hlo0 hlo 2
  have hsq_hi : ra ^ 2 ≤ (((raA : ℝ) + 1) / scale) ^ 2 :=
    pow_le_pow_left₀ (by linarith [ra_pos]) hhi 2
  rw [ry_def]
  have hlower : ((ryY : ℝ) - 4) / scale ≤ Real.sqrt (3 * ra ^ 2 - 4) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply Real.le_sqrt_of_sq_le
    have : (((ryY : ℝ) - 4) / scale * 2) ^ 2 = 4 * (ryY - 4) ^ 2 / scale ^ 2 := by
      field_simp
      ring
    rw [this, div_le_iff₀ (by positivity)]
    have e : (((raA : ℝ) - 1) / scale) ^ 2 * scale ^ 2 = ((raA : ℝ) - 1) ^ 2 := by
      field_simp
    nlinarith
  have hupper : Real.sqrt (3 * ra ^ 2 - 4) / 2 ≤ ((ryY : ℝ) + 4) / scale := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sqrt_le_left (by positivity)]
    have : (((ryY : ℝ) + 4) / scale * 2) ^ 2 = 4 * (ryY + 4) ^ 2 / scale ^ 2 := by
      field_simp
      ring
    rw [this, le_div_iff₀ (by positivity)]
    have e : (((raA : ℝ) + 1) / scale) ^ 2 * scale ^ 2 = ((raA : ℝ) + 1) ^ 2 := by
      field_simp
    nlinarith
  rw [abs_le]
  constructor
  · rw [sub_div] at hlower
    linarith
  · rw [add_div] at hupper
    linarith

-- A ball around `rb`.
private def rbBall : CBall := ⟨(-raA) / 2, ryY, 6⟩

private theorem raA_odd : (-raA) / 2 * 2 = -raA - 1 := by decide +kernel

private theorem rbBall_mem : rbBall.Mem rb := by
  unfold CBall.Mem n1
  have hs := scale_pos
  have hra := ra_near
  have hry := ry_near
  have hc : (((-raA) / 2 : ℤ) : ℝ) = (-raA - 1) / 2 := by
    have : ((((-raA) / 2 : ℤ) * 2 : ℤ) : ℝ) = ((-raA - 1 : ℤ) : ℝ) := by rw [raA_odd]
    push_cast at this
    linarith
  simp only [Complex.sub_re, Complex.sub_im, rb_def, CBall.center, rbBall]
  rw [hc]
  have h1 : |-ra / 2 - (-(raA : ℝ) - 1) / 2 / scale| ≤ 1 / scale := by
    have e : -ra / 2 - (-(raA : ℝ) - 1) / 2 / scale =
        -(ra - raA / scale) / 2 + 1 / (2 * scale) := by
      field_simp
      ring
    rw [e]
    have a1 : |-(ra - raA / scale) / 2| = |ra - raA / scale| / 2 := by
      rw [neg_div, abs_neg, abs_div, abs_two]
    have a2 : |1 / (2 * (scale : ℝ))| = 1 / (2 * scale) :=
      abs_of_pos (div_pos one_pos (mul_pos two_pos hs))
    calc _ ≤ |-(ra - (raA : ℝ) / scale) / 2| + |1 / (2 * (scale : ℝ))| := abs_add_le _ _
      _ = |ra - (raA : ℝ) / scale| / 2 + 1 / (2 * (scale : ℝ)) := by rw [a1, a2]
      _ ≤ (1 / (scale : ℝ)) / 2 + 1 / (2 * (scale : ℝ)) := by linarith
      _ = 1 / (scale : ℝ) := by field_simp; ring
  have hinv : 0 < 1 / (scale : ℝ) := one_div_pos.2 hs
  have : (6 : ℝ) / scale = 1 / scale + 4 / scale + 1 / scale := by ring
  push_cast
  linarith

-- A ball around `rc`.
private def rcBall : CBall := rbBall.conj

private theorem rcBall_mem : rcBall.Mem rc := by
  rw [rc_eq_conj]
  exact CBall.conj_mem rbBall_mem

private theorem dl_eq_mul : dl = (ra : ℂ) * rc := by
  rw [dl_def]
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination prod_roots

private theorem xi_eq_mul : xi = (ra : ℂ) * (rc * rc) := by
  rw [xi_def, div_eq_mul_inv, ← dl_def, dl_eq_mul]
  ring

-- A ball around `ξ`.
private def xiBall : CBall := raBall.mul (rcBall.mul rcBall)

private theorem xiBall_mem : xiBall.Mem xi := by
  rw [xi_eq_mul]
  exact CBall.mul_mem raBall_mem (CBall.mul_mem rcBall_mem rcBall_mem)

end

end MetaMathlibExt.PerrinNegSq

/-
# Reduction of the index gap
-/

namespace MetaMathlibExt.PerrinNegSq

section

private theorem log_ra_ge : (28 : ℝ) / 100 ≤ Real.log ra := by
  have h := Real.exp_bound' (x := 7 / 25) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.le_log_iff_exp_le ra_pos]
  have := ra_gt
  norm_num at this ⊢
  linarith

/-- The natural logarithm of the square root of the real Perrin root is at least $14/100$. -/
public theorem log_sa_ge' : (14 : ℝ) / 100 ≤ Real.log sa := by
  have e : Real.log sa = Real.log ra / 2 := by
    rw [← sa_sq, Real.log_pow]
    push_cast
    ring
  rw [e]
  have := log_ra_ge
  linarith

private theorem log_div_log_lt {Y B : ℝ} {W : ℕ} (hY : 0 < Y) (hB : 1 < B) (h : Y < B ^ W) :
    Real.log Y / Real.log B < W := by
  have hlogB := Real.log_pos hB
  rw [div_lt_iff₀ hlogB, ← Real.log_pow]
  exact Real.log_lt_log hY h

/-- For natural $k$, raising `sa` to $2k$ gives the $k$th power of the real Perrin root. -/
public theorem sa_pow_even (k : ℕ) : sa ^ (2 * k) = ra ^ k := by rw [pow_mul, sa_sq]

-- `√sa`, so that `sb ^ 4 = ra`.
private noncomputable def sb : ℝ := Real.sqrt sa

private theorem sb_sq : sb ^ 2 = sa := Real.sq_sqrt sa_pos.le

private theorem sb_pos : 0 < sb := Real.sqrt_pos.2 sa_pos

private theorem one_lt_sb : 1 < sb := by
  exact lt_of_not_ge fun h => one_lt_sa.not_ge (sb_sq ▸ pow_le_one₀ sb_pos.le h : sa ≤ 1)

private theorem sb_pow_four (k : ℕ) : sb ^ (4 * k) = ra ^ k := by
  rw [show 4 * k = 2 * (2 * k) by ring, pow_mul, sb_sq, sa_pow_even]

/- ### The first linear form, without the two-logarithm bound -/

private theorem form_pos {n m : ℕ} (hnm : 2 * m < n) (habs : |(perrinNeg n : ℝ)| =
    (perrinNeg m : ℝ) ^ 2) :
    ‖xi ^ n + 1‖ ≤ 10 * sa⁻¹ ^ (n - 2 * m) := by
  have hge := abs_perrinNeg_ge' n
  have hle := abs_perrinNeg_le' m
  have hsm := one_le_sa_pow m
  have hsq : (perrinNeg m : ℝ) ^ 2 ≤ 9 * sa ^ (2 * m) := by
    rw [pow_mul', ← sq_abs]
    nlinarith [abs_nonneg (perrinNeg m : ℝ)]
  have hspos : 0 < sa ^ n := pow_pos sa_pos n
  have h1 : sa ^ n * ‖xi ^ n + 1‖ ≤ 10 * sa ^ (2 * m) := by
    have := one_le_sa_pow (2 * m)
    linarith
  have e : sa ^ n = sa ^ (2 * m) * sa ^ (n - 2 * m) := by
    rw [← pow_add]
    congr 1
    omega
  have hs2 : 0 < sa ^ (2 * m) := pow_pos sa_pos _
  have hs3 : 0 < sa ^ (n - 2 * m) := pow_pos sa_pos _
  rw [e] at h1
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hs3]
  nlinarith

private theorem form_neg {n m : ℕ} (hnm : n < 2 * m)
    (habs : |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2) :
    ‖xi ^ m + 1‖ ^ 2 ≤ 12 * sa⁻¹ ^ (2 * m - n) := by
  have hge := abs_perrinNeg_ge' m
  have hle := abs_perrinNeg_le' n
  have hsn := one_le_sa_pow n
  have hR : (perrinNeg m : ℝ) ^ 2 ≤ 3 * sa ^ n := by linarith
  have hsa := sa_pos
  set X := sa ^ m * ‖xi ^ m + 1‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have hXsq : X ^ 2 ≤ 12 * sa ^ n := by
    by_cases h2 : 2 ≤ X
    · have h3 : X / 2 ≤ |(perrinNeg m : ℝ)| := by linarith
      have h4 : (X / 2) ^ 2 ≤ (perrinNeg m : ℝ) ^ 2 := by
        rw [← sq_abs (perrinNeg m : ℝ)]
        exact pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    · push Not at h2
      nlinarith
  have e : sa ^ (2 * m) = sa ^ n * sa ^ (2 * m - n) := by
    rw [← pow_add]
    congr 1
    omega
  have hs1 : 0 < sa ^ n := pow_pos sa_pos _
  have hs3 : 0 < sa ^ (2 * m - n) := pow_pos sa_pos _
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hs3]
  have : X ^ 2 = sa ^ (2 * m) * ‖xi ^ m + 1‖ ^ 2 := by
    rw [hX, mul_pow, ← pow_mul, mul_comm m 2]
  rw [this, e] at hXsq
  nlinarith

/- ### Round 1 -/

/-- An integer denominator used to approximate a power of `xi` by one. -/
@[expose] public def q1 : ℕ :=
  377270083710520189668730064118060775842292547148800003695358669763057491 * 10 ^ 26 +
    65461836791956979726682939

/-- The denominator `q1` is odd. -/
public theorem q1_odd : Odd q1 := by decide

set_option exponentiation.threshold 1000 in
private theorem q1_lt : q1 < 2 ^ 400 := by decide

private theorem xi_q1_check : (xiBall.pow q1).distOneUpper ≤ 4 * 10 ^ 210 := by decide +kernel

/-- The distance from `xi ^ q1` to one is at most $4\cdot 10^{210}/\mathrm{scale}$. -/
public theorem xi_q1 : ‖xi ^ q1 - 1‖ ≤ 4 * 10 ^ 210 / scale := by
  have h := CBall.norm_sub_one_le (CBall.pow_mem xiBall_mem q1 q1_lt)
  have h2 : ((xiBall.pow q1).distOneUpper : ℝ) ≤ 4 * 10 ^ 210 := by exact_mod_cast xi_q1_check
  exact h.trans (div_le_div_of_nonneg_right h2 scale_pos.le)

/-- For odd natural $q$, the distance between $(-1)^q$ and one in $\mathbb C$ is two. -/
public theorem norm_neg_one_pow_odd_sub_one {q : ℕ} (hq : Odd q) : ‖(-1 : ℂ) ^ q - 1‖ = 2 := by
  rw [hq.neg_one_pow]
  norm_num

set_option exponentiation.threshold 2000 in
-- The reduction constant of round 1 is at least `1 / 5`.
private theorem eps1_ge :
    (1 : ℝ) / 5 ≤ 2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4 := by
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have h1 : (10000 : ℝ) / 31416 ≤ 2 / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4 ≤ 112 / 1000 := by
    unfold scale
    push_cast
    norm_num
  linarith

set_option exponentiation.threshold 2000 in
private theorem round1_pos {n m : ℕ} (hnm : 2 * m < n)
    (habs : |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2) (hn : n ≤ 10 ^ 97) :
    n - 2 * m < 1640 := by
  have hε := eps1_ge
  have hsmall : ‖xi ^ n * (-1) - 1‖ < 4 * ((13 / 5 : ℝ) * sa⁻¹ ^ (n - 2 * m)) := by
    have h := form_pos hnm habs
    have hp : 0 < sa⁻¹ ^ (n - 2 * m) := pow_pos (inv_pos.2 sa_pos) _
    rw [show xi ^ n * (-1) - 1 = -(xi ^ n + 1) by ring, norm_neg]
    linarith
  have key := bd_reduce (M := 10 ^ 97) (q := q1) (by decide) (v := -1) (by simp)
    (A := 13 / 5) (B := sa) (by norm_num) one_lt_sa xi_q1
    (le_of_eq (norm_neg_one_pow_odd_sub_one q1_odd).symm) (by linarith) hn hsmall
  have hY : (13 / 5 : ℝ) * q1 /
      (2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4) < sa ^ 1640 := by
    rw [show (1640 : ℕ) = 2 * 820 by norm_num, sa_pow_even]
    have hra : (13247 / 10000 : ℝ) ^ 820 ≤ ra ^ 820 := pow_le_pow_left₀ (by norm_num) ra_gt.le _
    have hq : (13 / 5 : ℝ) * q1 /
        (2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4)
        ≤ (13 / 5 : ℝ) * q1 / (1 / 5) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hε
    have hnum : (13 / 5 : ℝ) * q1 / (1 / 5) < (13247 / 10000 : ℝ) ^ 820 := by
      unfold q1
      norm_num
    linarith
  have h2 := log_div_log_lt (by
    have : (0 : ℝ) < 2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4 := by
      linarith
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0 < q1 by decide))) this)
    one_lt_sa hY
  have h3 := key.trans h2
  exact_mod_cast h3

set_option exponentiation.threshold 2000 in
private theorem round1_neg {n m : ℕ} (hnm : n < 2 * m)
    (habs : |(perrinNeg n : ℝ)| = (perrinNeg m : ℝ) ^ 2) (hm : m ≤ 10 ^ 97) :
    2 * m - n < 3280 := by
  have hε := eps1_ge
  have hsmall : ‖xi ^ m * (-1) - 1‖ < 4 * ((9 / 10 : ℝ) * sb⁻¹ ^ (2 * m - n)) := by
    have h := form_neg hnm habs
    have hp : 0 < sb⁻¹ ^ (2 * m - n) := pow_pos (inv_pos.2 sb_pos) _
    have hsq : sa⁻¹ ^ (2 * m - n) = (sb⁻¹ ^ (2 * m - n)) ^ 2 := by
      rw [← sb_sq]
      ring
    rw [show xi ^ m * (-1) - 1 = -(xi ^ m + 1) by ring, norm_neg]
    rw [hsq] at h
    nlinarith [norm_nonneg (xi ^ m + 1)]
  have key := bd_reduce (M := 10 ^ 97) (q := q1) (by decide) (v := -1) (by simp)
    (A := 9 / 10) (B := sb) (by norm_num) one_lt_sb xi_q1
    (le_of_eq (norm_neg_one_pow_odd_sub_one q1_odd).symm) (by linarith) hm hsmall
  have hY : (9 / 10 : ℝ) * q1 /
      (2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4) < sb ^ 3280 := by
    rw [show (3280 : ℕ) = 4 * 820 by norm_num, sb_pow_four]
    have hra : (13247 / 10000 : ℝ) ^ 820 ≤ ra ^ 820 := pow_le_pow_left₀ (by norm_num) ra_gt.le _
    have hq : (9 / 10 : ℝ) * q1 /
        (2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4)
        ≤ (9 / 10 : ℝ) * q1 / (1 / 5) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hε
    have hnum : (9 / 10 : ℝ) * q1 / (1 / 5) < (13247 / 10000 : ℝ) ^ 820 := by
      unfold q1
      norm_num
    linarith
  have h2 := log_div_log_lt (by
    have : (0 : ℝ) < 2 / (2 * Real.pi) - ((10 ^ 97 : ℕ) : ℝ) * (4 * 10 ^ 210 / scale) / 4 := by
      linarith
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0 < q1 by decide))) this)
    one_lt_sb hY
  have h3 := key.trans h2
  exact_mod_cast h3

end

end MetaMathlibExt.PerrinNegSq

/-
# A sufficient separation estimate for large indices
-/

namespace MetaMathlibExt.PerrinNegSq

/-- For real $k\ge 10^{95}$ and $D\ge0$, if $D\log(\mathrm{sa})<\log 12+2\sqrt{k}/1000$, then
$10D\le\sqrt{k}$. -/
public theorem gap_arith {k D : ℝ} (hk : 10 ^ 95 ≤ k) (hD : 0 ≤ D)
    (h : D * Real.log sa < Real.log 12 + 2 * (Real.sqrt k / 1000)) : 10 * D ≤ Real.sqrt k := by
  have h1 : 1000 ≤ Real.sqrt k := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_left log_sa_ge' hD
  linarith [log_twelve_le]

private theorem big_gap_bound (hM : XiSeparation) {n m : ℕ}
    (h : perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2))
    (hbig : 10 ^ 97 < n ∨ 10 ^ 97 < m) :
    10 ^ 95 ≤ m ∧ |(n : ℝ) - 2 * m| ≤ Real.sqrt m := by
  have habs := abs_eq_sq_of_sol h
  rcases le_total (2 * m) n with hge | hle
  · have hn : 10 ^ 97 ≤ n := by omega
    have hn' : (10 : ℝ) ^ 97 ≤ n := by exact_mod_cast hn
    have hge' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hge
    have hgn := gap_pos (I1 hM (k := n) (by omega)) habs
    have hd : 10 * ((n : ℝ) - 2 * m) ≤ Real.sqrt n := by
      apply gap_arith (by linarith) (by linarith)
      linarith [Real.sqrt_nonneg (n : ℝ),
        Real.log_le_log (show (0 : ℝ) < 10 by norm_num) (show (10 : ℝ) ≤ 12 by norm_num)]
    have h4 : (n : ℝ) ≤ 4 * m := by
      have h1 : Real.sqrt n ≤ (n : ℝ) := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
      linarith
    have hm' : (10 : ℝ) ^ 95 ≤ m := by linarith
    have hs : Real.sqrt n ≤ 2 * Real.sqrt m := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hge')]
    exact ⟨by exact_mod_cast hm', by linarith⟩
  · have hm : 10 ^ 95 ≤ m := by omega
    have hm' : (10 : ℝ) ^ 95 ≤ m := by exact_mod_cast hm
    have hle' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hle
    have hd := gap_arith hm' (sub_nonneg.mpr hle') (gap_neg (I1 hM hm) habs)
    rw [abs_of_nonpos (sub_nonpos.mpr hle')]
    exact ⟨hm, by linarith⟩

private theorem coarse_bound (hM : XiSeparation) {n m : ℕ}
    (h : perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2)) :
    n ≤ 10 ^ 97 ∧ m ≤ 10 ^ 97 := by
  by_contra! hbig
  have hb : 10 ^ 97 < n ∨ 10 ^ 97 < m := by omega
  obtain ⟨hm, hd⟩ := big_gap_bound hM h hb
  obtain ⟨e, he, heq⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ perrinNeg n = e * perrinNeg m ^ 2 := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rwa [neg_one_mul]⟩
  have hi := I2 hM (d := (n : ℤ) - 2 * m) (by ring) hm he heq
  unfold errScale at hi
  push_cast at hi
  have hm' : (10 : ℝ) ^ 95 ≤ m := by exact_mod_cast hm
  have hx := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (m : ℝ))
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg m)] at hx
  have hy := mul_le_mul_of_nonneg_left log_sa_ge' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hz : Real.sqrt m ≤ (m : ℝ) := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  linarith [log_six_le]

end MetaMathlibExt.PerrinNegSq

/-
# Algebraic separation away from the unit circle
-/

namespace MetaMathlibExt.PerrinNegSq

open NumberField IntermediateField

private theorem log_norm_le_height {K : Type} [Field K] [NumberField K] (f : K →+* ℂ) (x : K) :
    Real.log ‖f x‖ ≤ Module.finrank ℚ K * absLogHeight₁ x := by
  let w := InfinitePlace.mk f
  rw [absLogHeight₁_eq, mul_div_cancel₀ _ (finrank_pos_real (K := K)).ne',
    NumberField.logHeight₁_eq]
  change Real.log (w x) ≤ _
  calc
    _ ≤ Real.posLog (w x) := le_max_right _ _
    _ ≤ (w.mult : ℝ) * Real.posLog (w x) :=
      le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v x) :=
      Finset.single_le_sum (f := fun v : InfinitePlace K => v.mult * Real.posLog (v x))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg (fun _ => Real.posLog_nonneg))

private theorem separation_by_height (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {D H : ℝ} (hd : (Module.finrank ℚ L : ℝ) ≤ D) {x : ℂ} (hx : x ∈ L) (hx0 : x ≠ 0)
    (hh : absLogHeight₁ (⟨x, hx⟩ : L) ≤ H) : Real.exp (-(D * H)) ≤ ‖x‖ := by
  have : NumberField L := {}
  let a : L := ⟨x, hx⟩
  have h := log_norm_le_height L.val.toRingHom a⁻¹
  rw [map_inv₀, norm_inv, Real.log_inv, absLogHeight₁_inv] at h
  have h' := mul_le_mul hd hh (absLogHeight₁_nonneg a) ((finrank_pos_real (K := L)).le.trans hd)
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hx0)]
  change -Real.log ‖x‖ ≤ _ at h
  linarith

private theorem height_map {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    (f : K →ₐ[ℚ] F) (x : K) : absLogHeight₁ (f x) = absLogHeight₁ x := by
  let := f.toAlgebra
  change absLogHeight₁ (algebraMap K F x) = _
  have h : Height.logHeight₁ (algebraMap K F x) =
      Module.finrank K F * Height.logHeight₁ x := by
    rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight,
      ← Height.logHeight_algebraMap]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [absLogHeight₁_eq, absLogHeight₁_eq, h, ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  have hp : (0 : ℝ) < Module.finrank K F := by exact_mod_cast Module.finrank_pos
  field_simp

private theorem off_circle (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hd : Module.finrank ℚ L ≤ 12) {z : ℂ} (hz : z ∈ L) {H : ℝ}
    (hh : absLogHeight₁ (⟨z, hz⟩ : L) ≤ H) (hn : ‖z‖ ≠ 1) :
    Real.exp (-(144 * (2 * H + 1))) ≤ |‖z‖ ^ 2 - 1| := by
  let c := Complex.conjAe.toAlgHom.restrictScalars ℚ
  let B := L.map c
  let M := L ⊔ B
  let e : L ≃ₐ[ℚ] B := L.equivMap c
  let : FiniteDimensional ℚ B := e.toLinearEquiv.finiteDimensional
  have : NumberField L := {}
  have : NumberField M := {}
  let f := inclusion (show L ≤ M from le_sup_left)
  let g := (inclusion (show B ≤ M from le_sup_right)).comp e.toAlgHom
  let x : L := ⟨z, hz⟩
  have hD : (Module.finrank ℚ M : ℝ) ≤ 144 := by
    have hi := finrank_sup_le L B
    rw [← e.toLinearEquiv.finrank_eq] at hi
    exact_mod_cast hi.trans (Nat.mul_le_mul hd hd)
  let y : M := f x * g x - 1
  have hy : (y : ℂ) = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by
    change z * (starRingEnd ℂ) z - 1 = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hy0 : (y : ℂ) ≠ 0 := by
    rw [hy, Complex.ofReal_ne_zero]
    apply sub_ne_zero.mpr
    intro h
    exact hn ((sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using h))
  have hH : absLogHeight₁ y ≤ 2 * H + 1 := by
    have h₁ := absLogHeight₁_sub_le (f x * g x) 1
    have h₂ := absLogHeight₁_mul_le (f x) (g x)
    rw [height_map, height_map] at h₂
    rw [absLogHeight₁_one] at h₁
    change absLogHeight₁ x ≤ H at hh
    unfold y
    linarith [Real.log_two_lt_d9]
  have hs := separation_by_height M hD y.property hy0 hH
  rw [hy, Complex.norm_real, Real.norm_eq_abs] at hs
  exact hs

private theorem large_height (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hK : K1 ≤ L) (hd : Module.finrank ℚ L ≤ 12) {k : ℕ} (hk : 10 ^ 95 ≤ k)
    {z : ℂ} (hz : z ∈ L) {H : ℝ} (hh : absLogHeight₁ (⟨z, hz⟩ : L) ≤ H)
    (hbig : 10000 * Real.sqrt k ≤ H) (hne : xi ^ k * z - 1 ≠ 0) :
    Real.exp (-(Real.sqrt k * (H + 1) / 1000)) < ‖xi ^ k * z - 1‖ := by
  have : NumberField L := {}
  have hx : xi ∈ L := hK xi_mem_K1
  have hξ : absLogHeight₁ (⟨xi, hx⟩ : L) ≤ 2 / 3 := by
    have e : (⟨xi, hx⟩ : L) = (⟨rc, hK rc_mem_K1⟩ : L) / ⟨rb, hK rb_mem_K1⟩ := by
      apply Subtype.ext
      simp [xi_def]
    rw [e]
    have h1 := height_rb_le L (hK rb_mem_K1)
    have h2 := height_rc_le L (hK rc_mem_K1)
    have h := absLogHeight₁_div_le (⟨rc, hK rc_mem_K1⟩ : L) ⟨rb, hK rb_mem_K1⟩
    linarith
  let x := (⟨xi, hx⟩ : L)
  let a := (⟨z, hz⟩ : L)
  let y := x ^ k * a - 1
  have hy : (y : ℂ) = xi ^ k * z - 1 := by simp [y, x, a]
  have hyH : absLogHeight₁ y ≤ k * (2 / 3 : ℝ) + H + 1 := by
    have h₁ := absLogHeight₁_sub_le (x ^ k * a) 1
    have h₂ := absLogHeight₁_mul_le (x ^ k) a
    rw [absLogHeight₁_one] at h₁
    rw [absLogHeight₁_pow] at h₂
    change absLogHeight₁ a ≤ H at hh
    change absLogHeight₁ x ≤ 2 / 3 at hξ
    unfold y
    linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg k)]
  rw [← hy] at hne ⊢
  have hsep := separation_by_height L (D := 12) (by exact_mod_cast hd) y.property hne hyH
  refine lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) hsep
  have hk' : (10 : ℝ) ^ 95 ≤ k := by exact_mod_cast hk
  have hs : 100000 ≤ Real.sqrt k := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hbig (Real.sqrt_nonneg (k : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ H by linarith)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private def UnitSeparation : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L], K1 ≤ L →
    Module.finrank ℚ L ≤ 12 → ∀ (k : ℕ), 10 ^ 95 ≤ k → ∀ (z : ℂ) (hz : z ∈ L),
    ‖z‖ = 1 → ∀ H : ℝ, absLogHeight₁ (⟨z, hz⟩ : L) ≤ H → H < 10000 * Real.sqrt k →
    xi ^ k * z - 1 ≠ 0 → Real.exp (-(Real.sqrt k * (H + 1) / 1000)) < ‖xi ^ k * z - 1‖

private theorem xiSeparation_of_unit (hu : UnitSeparation) : XiSeparation := by
  intro L _ hK hd k hk z hz H hh hne
  rcases le_or_gt (10000 * Real.sqrt k) H with hbig | hsmall
  · exact large_height L hK hd hk hz hh hbig hne
  by_cases hn : ‖z‖ = 1
  · exact hu L hK hd k hk z hz hn H hh hsmall hne
  have h₀ := (absLogHeight₁_nonneg _).trans hh
  have hk' : (10 : ℝ) ^ 95 ≤ k := by exact_mod_cast hk
  have hs : 10 ^ 6 ≤ Real.sqrt k := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hdiff := abs_norm_sub_norm_le (xi ^ k * z) 1
  rw [norm_mul, norm_pow, norm_xi, one_pow, one_mul, norm_one] at hdiff
  have hsep := off_circle L hd hz hh hn
  have hlt : Real.exp (-(Real.sqrt k * (H + 1) / 1000)) * 4 <
      Real.exp (-(144 * (2 * H + 1))) := by
    rw [show (4 : ℝ) = Real.exp (2 * Real.log 2) by
      rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num, ← Real.exp_add, Real.exp_lt_exp]
    nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_right hs h₀]
  by_cases hlarge : 2 ≤ ‖z‖
  · have hlt1 := Real.exp_lt_one_iff.mpr (show -(Real.sqrt k * (H + 1) / 1000) < 0 by
      have hp : 0 < Real.sqrt k := by linarith
      have hp' : 0 < H + 1 := by linarith
      exact neg_neg_of_pos (by positivity))
    exact lt_of_lt_of_le hlt1 (le_trans (by linarith [le_abs_self (‖z‖ - 1)]) hdiff)
  rw [show ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) by ring, abs_mul,
    abs_of_pos (show 0 < ‖z‖ + 1 by positivity)] at hsep
  have hm := mul_le_mul_of_nonneg_left (show ‖z‖ + 1 ≤ 4 by linarith) (abs_nonneg (‖z‖ - 1))
  linarith

end MetaMathlibExt.PerrinNegSq

/-
# Determinant estimates for low-rank approximations
-/

namespace MetaMathlibExt.PerrinNegSq

open Matrix Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_norm_rows (A : Matrix ι ι ℂ) (b : ι → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ∏ i, b i := by
  rw [det_apply']
  refine (norm_sum_le_of_le _ (n := fun _ => ∏ i, b i) ?_).trans (by simp [Fintype.card_perm])
  intro σ _
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, hsign, one_mul, norm_prod, ← Equiv.prod_comp σ b]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb _ i)

private theorem det_norm_exp (A : Matrix ι ι ℂ) {a X : ℝ} (hN : (Fintype.card ι : ℝ) ≤ Real.exp X)
    (h : ∀ i j, ‖A i j‖ ≤ Real.exp a) :
    ‖A.det‖ ≤ Real.exp (Fintype.card ι * (X + a)) := by
  have hfac : ((Fintype.card ι).factorial : ℝ) ≤ Real.exp X ^ Fintype.card ι := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _)
    exact_mod_cast Nat.factorial_le_pow _
  have he := det_norm_rows A (fun _ => Real.exp a) h
  rw [prod_const, card_univ] at he
  rw [Real.exp_nat_mul, Real.exp_add, mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right hfac (by positivity))

private def mix (A B : Matrix ι ι ℂ) (s : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of (s.piecewise A.row B.row)

private theorem rank_mix (A B : Matrix ι ι ℂ) {s : Finset ι} (h : (mix A B s).det ≠ 0) :
    s.card ≤ A.rank := by
  have hi : LinearIndependent ℂ (mix A B s).row := Matrix.linearIndependent_row_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have he : (A.submatrix (Subtype.val : s → ι) id).row =
      (mix A B s).row ∘ (Subtype.val : s → ι) := by
    funext i j
    change A i.val j = s.piecewise A.row B.row i.val j
    rw [piecewise_eq_of_mem _ _ _ i.property]
    rfl
  have hli := hi.comp (Subtype.val : s → ι) Subtype.val_injective
  rw [← he] at hli
  have := (A.rank_submatrix_le (Subtype.val : s → ι) id)
  rwa [hli.rank_matrix, Fintype.card_coe] at this

private theorem det_mix_norm (A B : Matrix ι ι ℂ) (s : Finset ι) {X : ℝ} (hX : 1 ≤ X)
    (hN : (Fintype.card ι : ℝ) ≤ Real.exp X) (hr : 2 * A.rank ≤ Fintype.card ι)
    (ha : ∀ i j, ‖A i j‖ ≤ Real.exp (10 * X))
    (hb : ∀ i j, ‖B i j‖ ≤ Real.exp (-1000 * X)) :
    ‖(mix A B s).det‖ ≤ Real.exp (Fintype.card ι * (-494 * X)) := by
  by_cases h : (mix A B s).det = 0
  · rw [h, norm_zero]; positivity
  have hsize : 2 * s.card ≤ Fintype.card ι := by have := rank_mix A B h; omega
  let b := fun i => if i ∈ s then Real.exp (10 * X) else Real.exp (-1000 * X)
  have hrows (i j) : ‖mix A B s i j‖ ≤ b i := by
    change ‖s.piecewise A.row B.row i j‖ ≤ _
    by_cases hi : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hi, show b i = _ from ite_eq_left hi]
      exact ha i j
    · rw [piecewise_eq_of_notMem _ _ _ hi, show b i = _ from ite_eq_right hi]
      exact hb i j
  have hfac : ((Fintype.card ι).factorial : ℝ) ≤ Real.exp (Fintype.card ι * X) := by
    rw [Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _)
    exact_mod_cast Nat.factorial_le_pow _
  refine (det_norm_rows _ b hrows).trans ?_
  have hprod : (∏ i, b i) = Real.exp (s.card * (10 * X)) * Real.exp (sᶜ.card * (-1000 * X)) := by
    rw [Real.exp_nat_mul, Real.exp_nat_mul]
    unfold b
    rw [Finset.prod_ite, show univ.filter (fun i => i ∈ s) = s by ext; simp,
      show univ.filter (fun i => i ∉ s) = sᶜ by ext; simp, prod_const, prod_const]
  rw [hprod]
  refine (mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤
    Real.exp (s.card * (10 * X)) * Real.exp (sᶜ.card * (-1000 * X)))).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, card_compl,
    Nat.cast_sub (card_le_univ _)]
  have hsz : 2 * (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast hsize
  linarith [mul_le_mul_of_nonneg_right hsz (by linarith : 0 ≤ X)]

private theorem det_approximation (M A : Matrix ι ι ℂ) {X : ℝ} (hX : 1 ≤ X)
    (hN : (Fintype.card ι : ℝ) ≤ Real.exp X) (hr : 2 * A.rank ≤ Fintype.card ι)
    (hm : ∀ i j, ‖M i j‖ ≤ Real.exp (8 * X))
    (hd : ∀ i j, ‖M i j - A i j‖ ≤ Real.exp (-1000 * X)) :
    ‖M.det‖ ≤ Real.exp (Fintype.card ι * (-493 * X)) := by
  let B := M - A
  have hA (i j) : ‖A i j‖ ≤ Real.exp (10 * X) := by
    have h1 := norm_sub_le (M i j) (M i j - A i j)
    rw [sub_sub_cancel] at h1
    have h2 := Real.exp_le_exp.mpr (show -1000 * X ≤ 8 * X by linarith)
    have h3 : 2 ≤ Real.exp (2 * X) := (Real.log_le_iff_le_exp (by norm_num)).mp
      (by linarith [Real.log_two_lt_d9])
    rw [show 10 * X = 2 * X + 8 * X by ring, Real.exp_add]
    linarith [hm i j, hd i j, mul_le_mul_of_nonneg_right h3 (Real.exp_pos (8 * X)).le]
  have he : M.det = ∑ s, (mix A B s).det := by
    have hAB : M = A + B := by unfold B; abel
    conv_lhs => rw [hAB]
    exact detRowAlternating.toMultilinearMap.map_add_univ A.row B.row
  rw [he]
  refine (norm_sum_le_of_le _ (fun s _ => det_mix_norm A B s hX hN hr hA hd)).trans ?_
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : 2 ≤ Real.exp X := (Real.log_le_iff_le_exp (by norm_num)).mp
    (by linarith [Real.log_two_lt_d9])
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 (Fintype.card ι))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

end

end MetaMathlibExt.PerrinNegSq

/-
# Sizes of the auxiliary grid and the interpolation determinant
-/

namespace MetaMathlibExt.PerrinNegSq

section

private structure Sizes (n : ℕ) (H : ℝ) where
  L : ℕ
  R : ℕ
  S : ℕ
  m : ℕ
  large : 10 ^ 95 ≤ n
  nonneg : 0 ≤ H
  lower : 100 ≤ L
  log_le : 10000 * Real.log n ≤ L
  stride : L ≤ R
  width : S ≤ R
  height : S * H ≤ R
  differences : 8 * (R * R * S) ≤ m ^ 2
  size : (m + 1) * (L * (2 * (10000 * R))) < R * R * S
  buckets : S * L ^ 2 ≤ m
  line : L * (10000 * R) ≤ m
  maxDeg : 10000 * R * L ≤ n
  accuracy : 10000 * (R : ℝ) * L ≤ Real.sqrt n * (H + 1) / 1000

private theorem power_log_estimate {x : ℝ} (hx : 10 ^ 95 ≤ x) :
    10 ^ 22 * (10000 * (Real.log x + 1)) ^ 4 ≤ Real.sqrt x := by
  have hx1 : 1 ≤ x / 10 ^ 95 := by linarith
  let u := (x / 10 ^ 95) ^ (((8 : ℕ) : ℝ)⁻¹)
  have hu : 1 ≤ u := Real.one_le_rpow hx1 (by positivity)
  have hu8 : u ^ 8 = x / 10 ^ 95 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have h10 : Real.log 10 ≤ 233 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log x + 1 ≤ 230 * u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    have h1 := congrArg Real.log hu8
    rw [Real.log_pow, Real.log_div (by linarith) (by norm_num), Real.log_pow] at h1
    push_cast at h1
    linarith
  have h0 := Real.log_nonneg (show 1 ≤ x by linarith)
  calc
    _ ≤ 10 ^ 22 * (10000 * (230 * u)) ^ 4 := by gcongr
    _ ≤ Real.sqrt x := by
      apply (Real.le_sqrt (by positivity) (by linarith)).mpr
      linarith only [hu8, hx]

private theorem sizes_exist {n : ℕ} {H : ℝ} (hn : 10 ^ 95 ≤ n) (hH : 0 ≤ H)
    (hH' : H < 10000 * Real.sqrt n) : Nonempty (Sizes n H) := by
  let L := 10000 * ⌈Real.log n⌉₊
  let U := 10 ^ 6 * L
  let S := U ^ 2
  let B := ⌈H + 1⌉₊
  let R := S * L * B
  let m := 4 * R * U
  have hn' : (10 : ℝ) ^ 95 ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hl : 10000 * Real.log n ≤ L := by
    dsimp [L]
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hl0 : 100 ≤ L := by
    have : (100 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hl1 : 0 < L := by omega
  have hu : 0 < U := by unfold U; positivity
  have hs : 0 < S := by unfold S; positivity
  have hb : 0 < B := Nat.ceil_pos.mpr (by positivity)
  have hr : 0 < R := by unfold R; positivity
  have hB : (B : ℝ) ≤ 2 * (H + 1) := by
    have : (B : ℝ) < H + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsl : S * L ≤ R := Nat.le_mul_of_pos_right _ hb
  have hsr : S ≤ R := (Nat.le_mul_of_pos_right _ hl1).trans hsl
  have hlr : L ≤ R := (Nat.le_mul_of_pos_left _ hs).trans hsl
  have h4 : 10 ^ 22 * (L : ℝ) ^ 4 ≤ Real.sqrt n := by
    refine le_trans ?_ (power_log_estimate hn')
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.log n by linarith)
    dsimp [L]
    push_cast
    gcongr
  have hbig : 10000 * (R : ℝ) * L ≤ Real.sqrt n * (H + 1) / 500000 := by
    have h := mul_le_mul h4 hB (by positivity) (by positivity)
    rw [show (R : ℝ) = 10 ^ 12 * (L : ℝ) ^ 3 * B by
      unfold R S U
      push_cast
      ring]
    linarith
  have hmax : (10000 : ℝ) * R * L ≤ n := by
    have h1 := mul_le_mul_of_nonneg_left hH'.le (Real.sqrt_nonneg (n : ℝ))
    have h2 : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨⟨L, R, S, m, hn, hH, hl0, hl, hlr, hsr, ?_, ?_, ?_, ?_, ?_, by exact_mod_cast hmax, ?_⟩⟩
  · have hsb : S * B ≤ R := by
      unfold R
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hl1)
    have : (S : ℝ) * B ≤ R := by exact_mod_cast hsb
    exact (mul_le_mul_of_nonneg_left (show H ≤ (B : ℝ) by
      have : H + 1 ≤ (B : ℝ) := Nat.le_ceil _
      linarith) (by positivity : (0 : ℝ) ≤ S)).trans this
  · unfold m S
    nlinarith [show 0 ≤ R ^ 2 * U ^ 2 from Nat.zero_le _]
  · have hm : m + 1 ≤ 5 * R * U := by
      unfold m
      nlinarith [Nat.mul_pos hr hu]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) ?_
    unfold S U
    nlinarith [show 0 < R ^ 2 * L ^ 2 by positivity]
  · have h := Nat.mul_le_mul_right L hsl
    unfold m U
    nlinarith
  · unfold m U
    nlinarith
  · linarith [show 0 ≤ Real.sqrt n * (H + 1) by positivity]

end

end MetaMathlibExt.PerrinNegSq

/-
# Common zeros of two plane polynomials of the same degree
-/

namespace MetaMathlibExt.PerrinNegSq

open MvPolynomial Module Finset

noncomputable section

local notation "V" => Fin 2 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "E" => restrictTotalDegree (Fin 2) ℂ

private theorem dim_two (n : ℕ) : 2 * finrank ℂ (E n) = (n + 1) * (n + 2) := by
  let s : Set (Fin 2 →₀ ℕ) := {a | (a.sum fun _ e => e) ≤ n}
  have hs (a : Fin 2 →₀ ℕ) : a ∈ s ↔ a 0 + a 1 ≤ n := by
    simp [s, Finsupp.sum_fintype, Fin.sum_univ_two]
  let f : s → Σ i : Fin (n + 1), Fin (i.val + 1) := fun a =>
    ⟨⟨a.val 0 + a.val 1, Nat.lt_succ_of_le ((hs _).mp a.property)⟩,
      ⟨a.val 0, by simp⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h1 := congrArg (fun t => t.1.val) h
      have h0 := congrArg (fun t => t.2.val) h
      dsimp [f] at h0 h1
      apply Subtype.ext
      ext i
      fin_cases i
      · exact h0
      · exact Nat.add_left_cancel (h0 ▸ h1)
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      change j < i + 1 at hj
      let a : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![j, i - j]
      have h0 : a 0 = j := by simp [a]
      have h1 : a 1 = i - j := by simp [a]
      have ha : a ∈ s := (hs _).mpr (by omega)
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Sigma.ext (Fin.ext (by change a 0 + a 1 = i; omega))
      exact (Fin.heq_ext_iff (by change a 0 + a 1 + 1 = i + 1; omega)).mpr h0
  change 2 * finrank ℂ (restrictSupport ℂ s) = _
  rw [finrank_eq_nat_card_basis (basisRestrictSupport ℂ s), Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), mul_add, mul_comm 2 (∑ i ∈ range _, i),
    sum_range_id_mul_two]
  simp only [Nat.add_sub_cancel]
  ring

private def evaluation (s : Finset (V)) (n : ℕ) : E n →ₗ[ℂ] (s → ℂ) :=
  LinearMap.pi fun a => (aeval a.val).toLinearMap.comp (E n).subtype

private theorem interpolation (s : Finset (V)) (n : ℕ) (hn : s.card ≤ n) :
    Function.Surjective (evaluation s n) := by
  classical
  have hsingle (x : s) : ∃ P : E n, ∀ y : s, evaluation s n P y = if y = x then 1 else 0 := by
    have hex (y : s) : ∃ i : Fin 2, y ≠ x → y.val i ≠ x.val i := by
      by_cases hy : y = x
      · exact ⟨0, by simp [hy]⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show y.val ≠ x.val from fun h => hy (Subtype.ext h))
      exact ⟨i, fun _ => hi⟩
    choose i hi using hex
    let q (y : s) : A := C (x.val (i y) - y.val (i y))⁻¹ * (X (i y) - C (y.val (i y)))
    have hdeg (t : Finset s) : (∏ y ∈ t, q y).totalDegree ≤ t.card := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [prod_insert ha, card_insert_of_notMem ha, add_comm]
        apply (totalDegree_mul _ _).trans
        refine Nat.add_le_add ?_ ih
        unfold q
        apply (totalDegree_mul _ _).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub _ _).trans (by simp)
    let t := (univ : Finset s).erase x
    have ht : t.card ≤ n := (card_le_univ _).trans (by simpa using hn)
    refine ⟨⟨∏ y ∈ t, q y, (mem_restrictTotalDegree _ _ _).mpr ((hdeg t).trans ht)⟩, ?_⟩
    intro y
    change aeval y.val (∏ b ∈ t, q b) = _
    rw [map_prod]
    split_ifs with h
    · subst y
      apply prod_eq_one
      intro b hb
      have hne := (hi b (mem_erase.mp hb).1).symm
      simp [q, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    · exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) (by simp [q])
  choose P hP using hsingle
  intro v
  refine ⟨∑ x, v x • P x, ?_⟩
  ext y
  simp [map_sum, Finset.sum_apply, hP]

private def times {n m : ℕ} (p : A) (h : p.totalDegree + n ≤ m) : E n →ₗ[ℂ] E m :=
  (LinearMap.mulLeft ℂ p).restrict fun _ hx => (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_mul _ _).trans ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp hx)
      p.totalDegree).trans h))

private theorem plane_intersection (p q : A) (hp : Prime p) (hq : ¬p ∣ q)
    (hd : q.totalDegree ≤ p.totalDegree) (s : Finset (V))
    (hv : ∀ x ∈ s, eval x p = 0 ∧ eval x q = 0) : s.card ≤ p.totalDegree ^ 2 := by
  let d := p.totalDegree
  let n := s.card
  let F : (E (d+n) × E (d+n)) →ₗ[ℂ] E (d+(d+n)) :=
    (times p le_rfl).coprod (times q (Nat.add_le_add_right hd _))
  let G : E n →ₗ[ℂ] (E (d+n) × E (d+n)) :=
    (-(times q (Nat.add_le_add_right hd _))).prod (times p le_rfl)
  let J := evaluation s (d+(d+n))
  have hFG : LinearMap.ker F ≤ LinearMap.range G := by
    rintro ⟨x, y⟩ h
    have hh : p * x.val + q * y.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h)
    have hy : p ∣ q * y.val := by
      rw [eq_neg_of_add_eq_zero_right hh]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨z, hz⟩ := (hp.dvd_or_dvd hy).resolve_left hq
    have hz' : z ∈ E n := by
      rw [mem_restrictTotalDegree]
      by_cases h0 : z = 0
      · simp [h0]
      have hd' := (mem_restrictTotalDegree _ _ _).mp y.property
      rw [hz, totalDegree_mul_of_isDomain hp.ne_zero h0] at hd'
      exact Nat.le_of_add_le_add_left hd'
    refine ⟨⟨z, hz'⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
    change -(q * z) = x.val
    apply mul_left_cancel₀ hp.ne_zero
    rw [hz] at hh
    linear_combination -hh
  have hFJ : LinearMap.range F ≤ LinearMap.ker J := by
    rintro _ ⟨⟨x, y⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext a
    change aeval a.val (p * x.val + q * y.val) = 0
    obtain ⟨h1, h2⟩ := hv a.val a.property
    rw [aeval_eq_eval, map_add, map_mul, map_mul, h1, h2]
    ring
  have hJ : LinearMap.range J = ⊤ :=
    LinearMap.range_eq_top.mpr (interpolation s _ (by dsimp [n]; omega))
  have a := F.finrank_range_add_finrank_ker
  have b := J.finrank_range_add_finrank_ker
  rw [finrank_prod] at a
  rw [hJ, finrank_top, finrank_pi, Fintype.card_coe] at b
  have u := (Submodule.finrank_mono hFG).trans (LinearMap.finrank_range_le G)
  have v := Submodule.finrank_mono hFJ
  change s.card ≤ d ^ 2
  nlinarith only [a, b, u, v, dim_two n, dim_two (d+n), dim_two (d+(d+n))]

end

end MetaMathlibExt.PerrinNegSq

/-
# Shift determinants of exponential polynomials
-/

namespace MetaMathlibExt.PerrinNegSq

open Polynomial Matrix Finset

noncomputable section

variable {l : ℕ}

private def shifts (p : Fin l → ℂ[X]) (a : Fin l → ℂ) : Matrix (Fin l) (Fin l) ℂ[X] :=
  Matrix.of fun i j => C (a j ^ i.val) * taylor (i.val : ℂ) (p j)

private theorem shifts_coeff (p : Fin l → ℂ[X]) (a : Fin l → ℂ)
    (hp : ∀ j, p j ≠ 0) :
    (shifts p a).det.coeff (∑ j, (p j).natDegree) =
      (∏ j, (p j).leadingCoeff) * (vandermonde a).det := by
  rw [det_apply', finsetSum_coeff, ← det_transpose (vandermonde a), det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [shifts, of_apply, transpose_apply, vandermonde_apply]
  let q (j : Fin l) := taylor ((σ j).val : ℂ) (p j)
  have hn (j : Fin l) : q j ≠ 0 := by
    intro h
    have hh := congrArg leadingCoeff h
    simp [q, hp j] at hh
  have hd : (∏ j, q j).natDegree = ∑ j, (p j).natDegree := by
    rw [natDegree_prod _ _ (fun j _ => hn j)]
    simp [q]
  have hv : (∏ j, q j).coeff (∑ j, (p j).natDegree) = ∏ j, (p j).leadingCoeff := by
    rw [← hd, coeff_natDegree, leadingCoeff_prod]
    simp [q]
  rw [prod_mul_distrib, ← map_prod, ← map_intCast (Polynomial.C : ℂ →+* ℂ[X]),
    ← mul_assoc, ← map_mul, coeff_C_mul]
  change _ * (∏ j, q j).coeff _ = _
  rw [hv]
  ring

private theorem shifts_ne_zero (p : Fin l → ℂ[X]) (a : Fin l → ℂ)
    (hp : ∀ j, p j ≠ 0) (ha : Function.Injective a) : (shifts p a).det ≠ 0 := by
  have h := shifts_coeff p a hp
  intro h0
  rw [h0, coeff_zero] at h
  exact (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => leadingCoeff_ne_zero.mpr (hp j))
    (det_vandermonde_ne_zero_iff.mpr ha)) h.symm

private theorem shifts_degree (p : Fin l → ℂ[X]) (a : Fin l → ℂ) {k : ℕ}
    (hp : ∀ j, (p j).natDegree ≤ k) : (shifts p a).det.natDegree ≤ l * k := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [← map_intCast (Polynomial.C : ℂ →+* ℂ[X])]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin l, k := by
      refine sum_le_sum fun j _ => ?_
      rw [shifts, of_apply]
      exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_taylor]; exact hp j)
    _ = _ := by simp

end

end MetaMathlibExt.PerrinNegSq

/-
# Plane curves on sets with few differences
-/

namespace MetaMathlibExt.PerrinNegSq

open MvPolynomial Finset

noncomputable section

local notation "V" => Fin 2 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

private def shift (v : V) : A →ₐ[ℂ] A := aeval fun i => X i + C (v i)

private theorem shift_apply (v x : V) (p : A) : eval x (shift v p) = eval (x + v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X _ i h => rw [map_mul, map_mul, h, map_mul]; simp [shift]

private theorem shift_degree (v : V) (p : A) : (shift v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  rw [shift, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add ?_ ?_) h)
  all_goals
    apply (totalDegree_pow _ _).trans
    apply mul_le_of_le_one_right (Nat.zero_le _)
    exact (totalDegree_add _ _).trans (by simp)

private def sectionPoly (x v : V) : A →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)

private theorem section_eval (x v : V) (p : A) (t : ℂ) :
    (sectionPoly x v p).eval t = eval (x + t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sectionPoly, Polynomial.algebraMap_eq]
  | add _ _ ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add]
  | mul_X _ i h =>
    rw [map_mul, Polynomial.eval_mul, h, map_mul]
    simp [sectionPoly, -Polynomial.X_mul_C]

private theorem section_degree (x v : V) (p : A) :
    (sectionPoly x v p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  rw [sectionPoly, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  refine Polynomial.natDegree_mul_le.trans (le_trans (Nat.add_le_add ?_ ?_) h)
  all_goals
    apply Polynomial.natDegree_pow_le.trans
    apply mul_le_of_le_one_right (Nat.zero_le _)
    apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))

private theorem invariant_line (p : A) (x v : V) (h : p ∣ shift v p) (hx : eval x p = 0)
    (t : ℂ) : eval (x + t • v) p = 0 := by
  have hnat (m : ℕ) : eval (x + (m : ℂ) • v) p = 0 := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      obtain ⟨q, hq⟩ := h
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, ← shift_apply, hq, map_mul, ih,
        zero_mul]
  have heq : sectionPoly x v p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨m, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, section_eval]
    exact hnat m
  rw [← section_eval, heq, Polynomial.eval_zero]

private theorem transversal (v : V) (hv : v ≠ 0) :
    ∃ w : V, ∀ y : V, ∃ t b : ℂ, y = t • w + b • v := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i <;> assumption
    refine ⟨![1, 0], fun y => ⟨y 0, y 1 / v 1, ?_⟩⟩
    ext i
    fin_cases i <;> simp [h, h1]
  · refine ⟨![0, 1], fun y => ⟨y 1 - y 0 / v 0 * v 1, y 0 / v 0, ?_⟩⟩
    ext i
    fin_cases i <;> simp [h]

private def Thin (s : Finset (V)) (m : ℕ) : Prop :=
  ∀ (x v : V), v ≠ 0 → ∀ t ⊆ s, (∀ y ∈ t, ∃ b : ℂ, y = x + b • v) → t.card ≤ m

private theorem invariant_count {s t : Finset (V)} {m : ℕ} (hthin : Thin s m) (ht : t ⊆ s)
    {p : A} (hp : p ≠ 0) (hzero : ∀ y ∈ t, eval y p = 0) {v : V} (hv : v ≠ 0)
    (hd : p ∣ shift v p) : t.card ≤ m * p.totalDegree := by
  classical
  obtain ⟨w, hw⟩ := transversal v hv
  obtain ⟨x, hx⟩ : ∃ x, eval x p ≠ 0 := by
    by_contra! hn
    exact hp (MvPolynomial.funext fun x => by rw [hn, map_zero])
  have hne : sectionPoly x w p ≠ 0 := by
    intro h
    apply hx
    simpa [h] using (section_eval x w p 0).symm
  choose a b hab using fun y => hw (y - x)
  have hrep (y : V) : y = (x + a y • w) + b y • v := by rw [add_assoc, ← hab]; abel
  have hmap : ∀ y ∈ t, a y ∈ (sectionPoly x w p).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, section_eval]
    have hh := invariant_line p y v hd (hzero y hy) (-b y)
    rw [show y + -b y • v = x + a y • w by
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]; exact hrep y] at hh
    exact hh
  refine (card_le_mul_card_image_of_maps_to hmap m ?_).trans
    (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (section_degree _ _ _))))
  intro z _
  refine hthin (x + z • w) v hv _ ((filter_subset _ _).trans ht) ?_
  intro y hy
  exact ⟨b y, by rw [← (mem_filter.mp hy).2]; exact hrep y⟩

private theorem prime_count {s t D : Finset (V)} {m : ℕ} (hthin : Thin s m) (ht : t ⊆ s)
    (hdiff : ∀ a ∈ s, ∀ b ∈ s, b - a ∈ D) (hcard : D.card ≤ m ^ 2)
    {p : A} (hp : Prime p) (hzero : ∀ y ∈ t, eval y p = 0) :
    t.card ≤ (m + 1) * p.totalDegree := by
  classical
  by_cases h : ∃ v : V, v ≠ 0 ∧ p ∣ shift v p
  · obtain ⟨v, hv, hd⟩ := h
    exact (invariant_count hthin ht hp.ne_zero hzero hv hd).trans
      (Nat.mul_le_mul_right _ (by omega))
  push Not at h
  let f : (V) × (V) → (V) := fun e => e.2 - e.1
  have hmap : ∀ a ∈ t.offDiag, f a ∈ D := by
    rintro ⟨a, b⟩ hab
    have hh := mem_offDiag.mp hab
    exact hdiff a (ht hh.1) b (ht hh.2.1)
  have hf (v : V) (_ : v ∈ D) : (t.offDiag.filter fun a => f a = v).card ≤ p.totalDegree ^ 2 := by
    let u := t.offDiag.filter fun a => f a = v
    by_cases hv : v = 0
    · have hu : u = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, hfv⟩ := mem_filter.mp hab
        exact (mem_offDiag.mp ha).2.2 (sub_eq_zero.mp (hfv.trans hv)).symm
      change u.card ≤ _
      simp [hu]
    have hinj : Set.InjOn Prod.fst (u : Set ((V) × (V))) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      change a = c at heq
      subst c
      have h1 : b - a = v := (mem_filter.mp hab).2
      have h2 : d - a = v := (mem_filter.mp hcd).2
      exact Prod.ext rfl (sub_left_inj.mp (h1.trans h2.symm))
    rw [← card_image_of_injOn hinj]
    apply plane_intersection p (shift v p) hp (h v hv) (shift_degree v p)
    intro a ha
    obtain ⟨⟨b, c⟩, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨hbc, hfv⟩ := mem_filter.mp hu
    obtain ⟨hb, hc, _⟩ := mem_offDiag.mp hbc
    refine ⟨hzero b hb, ?_⟩
    change c - b = v at hfv
    rw [shift_apply, ← hfv, add_sub_cancel]
    exact hzero c hc
  have hh := card_le_mul_card_image_of_maps_to hmap _ hf
  have hsq := hh.trans (Nat.mul_le_mul_left _ hcard)
  rw [offDiag_card, ← mul_pow, ← Nat.mul_sub_one] at hsq
  by_contra! hgt
  have hpos : 0 < p.totalDegree := by
    by_contra! h0
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by omega)
    have hz := hzero x hx
    rw [he, eval_C] at hz
    exact hp.ne_zero (by rw [he, hz, map_zero])
  have hlt : p.totalDegree * m < t.card - 1 := by
    rw [add_mul, one_mul, mul_comm m] at hgt
    omega
  have hlt' := Nat.mul_self_lt_mul_self hlt
  rw [sq] at hsq
  exact (not_lt.mpr (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le t.card 1)) hsq)) hlt'

private theorem grid_count {s D : Finset (V)} {m : ℕ} (hthin : Thin s m)
    (hdiff : ∀ a ∈ s, ∀ b ∈ s, b - a ∈ D) (hcard : D.card ≤ m ^ 2)
    (p : A) (hp : p ≠ 0) (hzero : ∀ y ∈ s, eval y p = 0) :
    s.card ≤ (m + 1) * p.totalDegree := by
  classical
  suffices h : ∀ t ⊆ s, (∀ y ∈ t, eval y p = 0) → t.card ≤ (m + 1) * p.totalDegree from
    h s (Subset.refl _) hzero
  clear hzero
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p hu =>
    intro t _ ht
    have h : t = ∅ := eq_empty_of_forall_notMem fun y hy => (hu.map (eval y)).ne_zero (ht y hy)
    simp [h]
  | h₃ a p ha hp' ih =>
    intro t ht hzero
    have h1 := prime_count hthin ((filter_subset (fun x => eval x p = 0) t).trans ht) hdiff hcard
      hp' (fun _ hy => (mem_filter.mp hy).2)
    have h2 := ih ha _ ((filter_subset (fun x => ¬ eval x p = 0) t).trans ht) (by
      intro y hy
      obtain ⟨hyt, hne⟩ := mem_filter.mp hy
      have h := hzero y hyt
      rw [map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hne)
    rw [totalDegree_mul_of_isDomain hp'.ne_zero ha, mul_add,
      ← card_filter_add_card_filter_not (s := t) (fun y => eval y p = 0)]
    exact Nat.add_le_add h1 h2

private def gridMat {l : ℕ} (p : Fin l → A) (a : Fin l → ℂ) (v : V) :
    Matrix (Fin l) (Fin l) A :=
  Matrix.of fun i j => C (a j ^ i.val) * shift ((i.val : ℂ) • v) (p j)

private theorem gridMat_ne {l : ℕ} (p : Fin l → A) (a : Fin l → ℂ) (v : V)
    (hp : ∀ j, p j ≠ 0) (ha : Function.Injective a) : (gridMat p a v).det ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, eval x (∏ j, p j) ≠ 0 := by
    by_contra! hex
    exact (prod_ne_zero_iff.mpr (fun j _ => hp j))
      (MvPolynomial.funext fun x => by rw [hex, map_zero])
  rw [map_prod, prod_ne_zero_iff] at hx
  let q := fun j => sectionPoly x v (p j)
  have hq (j) : q j ≠ 0 := by
    intro h0
    apply hx j (mem_univ _)
    have := section_eval x v (p j) 0
    unfold q at h0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact this.symm
  have he : (sectionPoly x v).toRingHom.mapMatrix (gridMat p a v) = shifts q a := by
    ext i j : 1
    change sectionPoly x v (C (a j ^ i.val) * shift ((i.val : ℂ) • v) (p j)) =
      Polynomial.C (a j ^ i.val) * Polynomial.taylor (i.val : ℂ) (q j)
    apply Polynomial.funext
    intro t
    rw [section_eval, map_mul, eval_C, shift_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.taylor_eval, show q j = sectionPoly x v (p j) from rfl, section_eval, add_smul,
      add_assoc]
  intro h
  apply shifts_ne_zero q a hq ha
  rw [← he, ← RingHom.map_det, h, map_zero]

private theorem gridMat_deg {l k : ℕ} (p : Fin l → A) (a : Fin l → ℂ) (v : V)
    (hp : ∀ j, (p j).totalDegree ≤ k) : (gridMat p a v).det.totalDegree ≤ l * k := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  rw [← map_intCast (C : ℂ →+* A)]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  suffices h : ∀ s : Finset (Fin l), (∏ i ∈ s, gridMat p a v (σ i) i).totalDegree ≤ s.card * k by
    simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, add_mul, one_mul, add_comm (s.card * k)]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    rw [gridMat, Matrix.of_apply]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (shift_degree _ _).trans (hp i)

private theorem grid_pivot {l k m : ℕ} {s D : Finset (V)} (hthin : Thin s m)
    (hdiff : ∀ x ∈ s, ∀ y ∈ s, y - x ∈ D) (hcard : D.card ≤ m ^ 2)
    (hsize : (m + 1) * (l * k) < s.card) (p : Fin l → A) (a : Fin l → ℂ) (v : V)
    (hp : ∀ j, p j ≠ 0) (ha : Function.Injective a) (hdeg : ∀ j, (p j).totalDegree ≤ k) :
    ∃ x ∈ s, ∀ c : Fin l → ℂ,
      (∀ i : Fin l, ∑ j, a j ^ i.val * eval (x + (i.val : ℂ) • v) (p j) * c j = 0) → c = 0 := by
  have hex : ∃ x ∈ s, eval x (gridMat p a v).det ≠ 0 := by
    by_contra! h
    have hc := grid_count hthin hdiff hcard _ (gridMat_ne p a v hp ha) h
    exact not_le.mpr hsize (hc.trans (Nat.mul_le_mul_left _ (gridMat_deg p a v hdeg)))
  obtain ⟨x, hx, h⟩ := hex
  refine ⟨x, hx, ?_⟩
  intro c hc
  rw [RingHom.map_det] at h
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  funext i
  change (∑ j, eval x (C (a j ^ i.val) * shift ((i.val : ℂ) • v) (p j)) * c j) = 0
  simp only [map_mul, eval_C, shift_apply]
  exact hc i

end

end MetaMathlibExt.PerrinNegSq

/-
# Distinct powers of the nonreal Perrin root ratio
-/

namespace MetaMathlibExt.PerrinNegSq

open Polynomial

private theorem xi_pow_ne_one {k : ℕ} (hk : 0 < k) : xi ^ k ≠ 1 := by
  intro h
  rw [xi_def, div_pow, div_eq_one_iff_eq (pow_ne_zero k rb_ne_zero)] at h
  let P : ℚ[X] := (C (perrinSequence k : ℚ) - X ^ k) ^ 2 - C 4 * (X ^ 2 - 1) ^ k
  have hP (x : ℂ) : aeval x P =
      ((perrinSequence k : ℂ) - x ^ k) ^ 2 - 4 * (x ^ 2 - 1) ^ k := by simp [P]
  have h0 : aeval (ra : ℂ) P = 0 := by
    have hc : (ra : ℂ) ^ 2 - 1 = rb * rc := by rw [rb_mul_rc]; push_cast; rfl
    rw [hP, perrinSequence_eq, hc, mul_pow, h]
    ring
  have h1 := (aeval_conj_eq_zero h0).1
  have hb : rb ^ 2 - 1 = (ra : ℂ) * rc := by
    linear_combination rb * sum_roots - pair_roots
  rw [hP, perrinSequence_eq, hb, mul_pow] at h1
  have he : (ra : ℂ) ^ k = rc ^ k := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination h1
  have hn := congrArg norm he
  rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ra_pos, norm_rc] at hn
  have hlo := one_lt_pow₀ one_lt_ra hk.ne'
  have hhi : sa⁻¹ ^ k ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr sa_pos.le) (inv_le_one_of_one_le₀ one_lt_sa.le)
  linarith

private theorem xi_powers_injective : Function.Injective (fun k : ℕ => xi ^ k) := by
  have h {a b : ℕ} (hlt : a < b) (he : xi ^ a = xi ^ b) : False := by
    apply xi_pow_ne_one (Nat.sub_pos_of_lt hlt)
    rw [pow_sub₀ _ xi_ne_zero hlt.le, ← he, mul_inv_cancel₀ (pow_ne_zero _ xi_ne_zero)]
  intro a b he
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (h hlt he).elim
  · rfl
  · exact (h hgt he.symm).elim

private theorem xi_stride_injective {r : ℕ} (hr : 0 < r) (l : ℕ) :
    Function.Injective (fun j : Fin l => (xi ^ r) ^ j.val) := by
  intro a b he
  dsimp only at he
  rw [← pow_mul, ← pow_mul] at he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (xi_powers_injective he))

end MetaMathlibExt.PerrinNegSq

/-
# Interpolation matrices for the Perrin quotient
-/

namespace MetaMathlibExt.PerrinNegSq

open Finset Matrix MvPolynomial

noncomputable section

local notation "V" => Fin 2 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem nonsingular_minor {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    (M : Matrix α ι ℂ) (h : ∀ c, M *ᵥ c = 0 → c = 0) :
    ∃ f : ι → α, (M.submatrix f id).det ≠ 0 := by
  let : Fintype α := Fintype.ofFinite α
  have hinj : Function.Injective M.mulVec := by
    intro a b he
    exact sub_eq_zero.mp (h (a - b) (by rw [mulVec_sub, he, sub_self]))
  have hlin : LinearIndependent ℂ Mᵀ.row := Matrix.mulVec_injective_iff.mp hinj
  have hr : M.rank = Fintype.card ι := by simpa using hlin.rank_matrix
  obtain ⟨κ, g, hg, hspan, hli⟩ := exists_linearIndependent' ℂ M.row
  let : Fintype κ := Fintype.ofInjective g hg
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← hr, M.rank_eq_finrank_span_row, ← hspan,
      linearIndependent_iff_card_eq_finrank_span.mp hli]
    rfl
  let e := Fintype.equivOfCardEq hcard
  refine ⟨g ∘ e, ?_⟩
  have hrows : LinearIndependent ℂ (M.submatrix (g ∘ e) id).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows)).ne_zero

variable {k l : ℕ}

private def degreePair (j : Fin k × Fin k) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![j.1.val, j.2.val]

private theorem degreePair_injective : Function.Injective (degreePair (k := k)) := by
  intro a b h
  have h₁ := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h₂ := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  change a.1.val = b.1.val at h₁
  change a.2.val = b.2.val at h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

private def poly2 (c : Fin k × Fin k → ℂ) : A := ∑ j, monomial (degreePair j) (c j)

private theorem poly2_coeff (c : Fin k × Fin k → ℂ) (i : Fin k × Fin k) :
    (poly2 c).coeff (degreePair i) = c i := by
  simp [poly2, coeff_monomial, degreePair_injective.eq_iff]

private theorem poly2_eval (c : Fin k × Fin k → ℂ) (x : V) :
    eval x (poly2 c) = ∑ j, c j * (x 0 ^ j.1.val * x 1 ^ j.2.val) := by
  rw [poly2, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [degreePair]

private theorem poly2_deg (c : Fin k × Fin k → ℂ) : (poly2 c).totalDegree ≤ 2 * k := by
  apply totalDegree_finsetSum_le
  intro j _
  by_cases h : c j = 0
  · simp [h]
  rw [totalDegree_monomial _ h, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  change j.1.val + j.2.val ≤ 2 * k
  omega

private def colValue (x : V) (a : ℂ) (i : Fin l × Fin k × Fin k) : ℂ :=
  x 0 ^ i.2.1.val * x 1 ^ i.2.2.val * a ^ i.1.val

private theorem grid_minor {m : ℕ} {s D : Finset (V)} (hthin : Thin s m)
    (hdiff : ∀ x ∈ s, ∀ y ∈ s, y - x ∈ D) (hcard : D.card ≤ m ^ 2)
    (hsize : (m + 1) * (l * (2 * k)) < s.card) (v : V) (b : s → ℂ) (hb : ∀ x, b x ≠ 0) :
    ∃ f : Fin l × Fin k × Fin k → s × Fin l,
      (Matrix.of fun i j : Fin l × Fin k × Fin k => colValue
        ((f i).1.val + ((f i).2.val : ℂ) • v) (b (f i).1 * xi ^ (f i).2.val) j).det ≠ 0 := by
  let M : Matrix (s × Fin l) (Fin l × Fin k × Fin k) ℂ := Matrix.of fun i j =>
    colValue (i.1.val + (i.2.val : ℂ) • v) (b i.1 * xi ^ i.2.val) j
  refine nonsingular_minor M ?_
  intro c hc
  let q := fun i : Fin l => poly2 (fun j => c (i, j))
  let p := fun i => if q i = 0 then (1 : A) else q i
  have hp (i) : p i ≠ 0 := by
    unfold p
    split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true]
  have hdeg (i) : (p i).totalDegree ≤ 2 * k := by
    unfold p
    split
    · simp
    · exact poly2_deg _
  have hinj : Function.Injective (fun i : Fin l => xi ^ i.val) :=
    xi_powers_injective.comp Fin.val_injective
  obtain ⟨x, hx, h⟩ := grid_pivot hthin hdiff hcard hsize p _ v hp hinj hdeg
  let X : s := ⟨x, hx⟩
  let w := fun i : Fin l => if q i = 0 then (0 : ℂ) else b X ^ i.val
  have hw : w = 0 := by
    apply h
    intro i
    have hh : ∑ j, M (X, i) j * c j = 0 := congrFun hc (X, i)
    rw [← hh, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    have he : eval (x + (i.val : ℂ) • v) (p j) * w j =
        eval (x + (i.val : ℂ) • v) (q j) * b X ^ j.val := by
      simp only [p, w]
      split <;> simp_all only [map_zero, mul_zero, zero_mul]
    rw [mul_assoc, he, show q j = poly2 (fun a => c (j, a)) from rfl, poly2_eval,
      sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [M, of_apply, colValue, X, mul_pow, ← pow_mul, mul_comm i.val j.val]
    ring
  funext ji
  obtain ⟨j, i⟩ := ji
  have hq : q j = 0 := by
    by_contra hj
    have h0 : w j = 0 := congrFun hw j
    rw [show w j = b X ^ j.val by simp [w, hj]] at h0
    exact pow_ne_zero _ (hb X) h0
  change c (j, i) = 0
  rw [← poly2_coeff (fun a => c (j, a)) i, ← show q j = poly2 (fun a => c (j, a)) from rfl,
    hq]
  simp

private def poly1 (r : ℂ) (c : Fin k → ℂ) : Polynomial ℂ :=
  ∑ j, Polynomial.C (c j * r ^ j.val) * Polynomial.X ^ j.val

private theorem poly1_degree (r : ℂ) (c : Fin k → ℂ) : (poly1 r c).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  exact j.isLt.le

private theorem poly1_eval (r x : ℂ) (c : Fin k → ℂ) :
    (poly1 r c).eval x = ∑ j, c j * (r * x) ^ j.val := by
  simp only [poly1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_pow, mul_assoc]

private theorem poly1_coeff (r : ℂ) (c : Fin k → ℂ) (i : Fin k) :
    (poly1 r c).coeff i.val = c i * r ^ i.val := by
  simp only [poly1, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp [Fin.val_inj]

private theorem line_minor {s : Finset ℂ} (hsize : l * k < s.card) {r : ℕ}
    (hr : 0 < r) (b : s → ℂ) (hb : ∀ x, b x ≠ 0) :
    ∃ f : Fin l × Fin k → s × Fin l,
      (Matrix.of fun i j : Fin l × Fin k =>
        ((f i).1.val + (f i).2.val * (r : ℂ)) ^ j.2.val *
          (b (f i).1 * (xi ^ r) ^ (f i).2.val) ^ j.1.val).det ≠ 0 := by
  let M : Matrix (s × Fin l) (Fin l × Fin k) ℂ := Matrix.of fun i j =>
    (i.1.val + i.2.val * (r : ℂ)) ^ j.2.val * (b i.1 * (xi ^ r) ^ i.2.val) ^ j.1.val
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine nonsingular_minor M ?_
  intro c hc
  let q := fun i : Fin l => poly1 r (fun j => c (i, j))
  let p := fun i => if q i = 0 then (1 : Polynomial ℂ) else q i
  have hp (i) : p i ≠ 0 := by
    unfold p
    split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true]
  have hdeg (i) : (p i).natDegree ≤ k := by
    unfold p
    split
    · simp
    · exact poly1_degree _ _
  let a := fun i : Fin l => (xi ^ r) ^ i.val
  have hn := shifts_ne_zero p a hp (xi_stride_injective hr l)
  have hex : ∃ x ∈ s, (shifts p a).det.eval (x / r) ≠ 0 := by
    by_contra! h
    have hsub : s.image (fun x : ℂ => x / r) ⊆ (shifts p a).det.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
      exact h x hx
    have hle := (card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hinj : Function.Injective (fun a : ℂ => a / r) := by
      intro a b he
      simpa [hr'] using congrArg (· * (r : ℂ)) he
    rw [card_image_of_injective _ hinj] at hle
    exact hsize.not_ge (hle.trans ((Polynomial.card_roots' _).trans (shifts_degree p a hdeg)))
  obtain ⟨x, hx, h⟩ := hex
  let y : s := ⟨x, hx⟩
  let w := fun i : Fin l => if q i = 0 then (0 : ℂ) else b y ^ i.val
  have hw : w = 0 := by
    change Polynomial.evalRingHom (x / r) (shifts p a).det ≠ 0 at h
    rw [RingHom.map_det] at h
    apply Matrix.eq_zero_of_mulVec_eq_zero h
    funext i
    change (∑ j, Polynomial.eval (x / r) (shifts p a i j) * w j) = 0
    have hh : ∑ j, M (y, i) j * c j = 0 := congrFun hc (y, i)
    rw [← hh, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    have he : (p j).eval (x / r + i.val) * w j = (q j).eval (x / r + i.val) * b y ^ j.val := by
      simp only [p, w]
      split <;> simp_all only [Polynomial.eval_zero, mul_zero, zero_mul]
    rw [shifts, of_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_eval,
      mul_assoc, he, show q j = poly1 r (fun a => c (j, a)) from rfl, poly1_eval,
      show (r : ℂ) * (x / r + i.val) = x + i.val * (r : ℂ) by field_simp, sum_mul, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [M, of_apply, y, a, mul_pow, ← pow_mul]
    ring
  funext ji
  obtain ⟨j, i⟩ := ji
  have hq : q j = 0 := by
    by_contra hj
    have h0 : w j = 0 := congrFun hw j
    rw [show w j = b y ^ j.val by simp [w, hj]] at h0
    exact pow_ne_zero _ (hb y) h0
  have hci := congrArg (fun P : Polynomial ℂ => P.coeff i.val) hq
  change (poly1 r (fun i => c (j, i))).coeff i.val = (0 : Polynomial ℂ).coeff i.val at hci
  rw [poly1_coeff, Polynomial.coeff_zero] at hci
  exact (mul_eq_zero.mp hci).resolve_right (pow_ne_zero _ hr')

end

end MetaMathlibExt.PerrinNegSq

/-
# Integer sampling boxes for the Perrin quotient
-/

namespace MetaMathlibExt.PerrinNegSq

open Finset Matrix

section

private structure Sample where
  r : ℕ
  s : ℕ
  t : ℤ

variable {n : ℕ} {H : ℝ}

namespace Sample

private def Valid (q : Sizes n H) (x : Sample) : Prop :=
  x.r ≤ 2 * q.R ∧ x.s ≤ q.S ∧ |x.t| ≤ 2 * q.R

private def u (n : ℕ) (x : Sample) : ℤ := x.r - (n : ℤ) * x.s

private def v (p : ℤ) (x : Sample) : ℤ := x.t - p * x.s

private noncomputable def point (n : ℕ) (p : ℤ) (x : Sample) : Fin 2 → ℂ := ![x.u n, x.v p]

private noncomputable def weight (z : ℂ) (x : Sample) := xi ^ x.r * z ^ x.s

private def move (x : Sample) (a : ℕ) (b : ℤ) (i : ℕ) : Sample := ⟨x.r + i * a, x.s, x.t + i * b⟩

private theorem point_move (p : ℤ) (x : Sample) (a : ℕ) (b : ℤ) (i : ℕ) :
    (x.move a b i).point n p = x.point n p + (i : ℂ) • ![(a : ℂ), (b : ℂ)] := by
  ext j
  fin_cases j <;> simp [point, move, u, v] <;> ring

private theorem weight_move (z : ℂ) (x : Sample) (a : ℕ) (b : ℤ) (i : ℕ) :
    (x.move a b i).weight z = x.weight z * (xi ^ a) ^ i := by
  simp only [weight, move, pow_add, mul_comm i a, pow_mul]
  ring

private theorem weight_ne {z : ℂ} (hz : ‖z‖ = 1) (x : Sample) : x.weight z ≠ 0 := by
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  exact mul_ne_zero (pow_ne_zero _ xi_ne_zero) (pow_ne_zero _ hz')

end Sample

namespace Sizes

variable (q : Sizes n H)

private theorem L_pos : 0 < q.L := lt_of_lt_of_le (by decide) q.lower

private theorem R_pos : 0 < q.R := q.L_pos.trans_le q.stride

private theorem R_le : q.R ≤ n := by
  have h := Nat.le_mul_of_pos_right (10000 * q.R) q.L_pos
  have := q.maxDeg
  omega

private theorem R_le_m : q.R ≤ q.m := by
  have h := Nat.le_mul_of_pos_left (10000 * q.R) q.L_pos
  have := q.line
  omega

private abbrev Box := Fin q.R × Fin q.R × Fin q.S

private def sample (b : q.Box) : Sample := ⟨b.1.val, b.2.2.val, b.2.1.val⟩

local notation "V" => Fin 2 → ℂ

private noncomputable def grid (p : ℤ) : Finset (V) :=
  univ.image fun b : q.Box => (q.sample b).point n p

private theorem same_first {b c : q.Box}
    (h : (q.sample b).u n = (q.sample c).u n) : b.1 = c.1 ∧ b.2.2 = c.2.2 := by
  simp only [sample, Sample.u] at h
  have hb := b.1.isLt.trans_le q.R_le
  have hc := c.1.isLt.trans_le q.R_le
  have hs : b.2.2.val = c.2.2.val := by
    rcases lt_trichotomy b.2.2.val c.2.2.val with hlt | he | hgt
    · have hh := Nat.mul_le_mul_left n (show b.2.2.val + 1 ≤ c.2.2.val from hlt)
      rw [Nat.mul_add, mul_one] at hh
      omega
    · exact he
    · have hh := Nat.mul_le_mul_left n (show c.2.2.val + 1 ≤ b.2.2.val from hgt)
      rw [Nat.mul_add, mul_one] at hh
      omega
  rw [hs] at h
  exact ⟨Fin.ext (by omega), Fin.ext hs⟩

private theorem grid_inj (p : ℤ) :
    Function.Injective (fun b : q.Box => (q.sample b).point n p) := by
  intro a b he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  change ((q.sample a).u n : ℂ) = ((q.sample b).u n : ℂ) at h0
  change ((q.sample a).v p : ℂ) = ((q.sample b).v p : ℂ) at h1
  obtain ⟨hr, hs⟩ := q.same_first (Int.cast_injective h0)
  have ht := Int.cast_injective h1
  simp only [Sample.v, sample, hs, sub_left_inj, Int.natCast_inj] at ht
  exact Prod.ext hr (Prod.ext (Fin.ext ht) hs)

private theorem grid_card (p : ℤ) : (q.grid p).card = q.R * q.R * q.S := by
  rw [grid, card_image_of_injective _ (q.grid_inj p)]
  simp [Box, mul_assoc]

private theorem grid_mem (p : ℤ) (x : q.grid p) : ∃ b : q.Box, (q.sample b).point n p = x.val := by
  obtain ⟨b, _, hb⟩ := mem_image.mp x.property
  exact ⟨b, hb⟩

private theorem diffs (p : ℤ) : ∃ D : Finset (V), D.card ≤ q.m ^ 2 ∧
    ∀ x ∈ q.grid p, ∀ y ∈ q.grid p, y - x ∈ D := by
  let f := fun a : Fin (2*q.R) × Fin (2*q.R) × Fin (2*q.S) =>
    ![(a.1.val : ℂ) - q.R - n * ((a.2.2.val : ℂ) - q.S),
      (a.2.1.val : ℂ) - q.R - p * ((a.2.2.val : ℂ) - q.S)]
  refine ⟨univ.image f, card_image_le.trans ?_, ?_⟩
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    convert q.differences using 1
    ring
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    let d {N : ℕ} (i j : Fin N) : Fin (2 * N) := ⟨i.val + N - j.val, by omega⟩
    have hd {N : ℕ} (i j : Fin N) : ((d i j).val : ℂ) = i.val + (N : ℂ) - j.val := by
      simp [d, Nat.cast_sub (show j.val ≤ i.val + N by omega)]
    refine mem_image.mpr ⟨(d b.1 a.1, d b.2.1 a.2.1, d b.2.2 a.2.2), mem_univ _, ?_⟩
    ext i
    fin_cases i <;> simp [f, Sample.point, Sample.u, Sample.v, sample, hd] <;> ring

private def bucket (a : Fin q.R) : Fin q.L :=
  ⟨a.val * q.L / q.R, (Nat.div_lt_iff_lt_mul q.R_pos).mpr (by
    rw [mul_comm q.L]
    exact Nat.mul_lt_mul_of_pos_right a.isLt q.L_pos)⟩

private theorem bucket_close {a b : Fin q.R} (h : q.bucket a = q.bucket b) :
    a.val * q.L ≤ b.val * q.L + q.R := by
  have h0 := congrArg Fin.val h
  change a.val * q.L / q.R = b.val * q.L / q.R at h0
  have h1 := Nat.lt_div_mul_add (a := a.val * q.L) q.R_pos
  rw [h0] at h1
  exact h1.le.trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private theorem long_line (p : ℤ) (h : ¬ Thin (q.grid p) q.m) :
    ∃ (s : Finset ℂ) (b : s → q.Box) (a : ℕ) (d : ℤ) (A B : ℂ),
    q.L * (10000 * q.R) < s.card ∧ 0 < a ∧ q.L * a ≤ q.R ∧ (q.L : ℤ) * |d| ≤ q.R ∧
      (d : ℂ) = A * a ∧ ∀ x, ((q.sample (b x)).u n : ℂ) = x.val ∧
        ((q.sample (b x)).v p : ℂ) = A * x.val + B := by
  classical
  unfold Thin at h
  push Not at h
  obtain ⟨x, v, _, T, ht, hline, hcard⟩ := h
  have hm (y : T) := q.grid_mem p ⟨y.val, ht y.property⟩
  choose f hf using hm
  have hf0 (y : T) : ((q.sample (f y)).u n : ℂ) = y.val 0 := congrFun (hf y) 0
  have hf1 (y : T) : ((q.sample (f y)).v p : ℂ) = y.val 1 := congrFun (hf y) 1
  have hv0 : v 0 ≠ 0 := by
    intro h0
    have hi : Function.Injective (fun y : T => (f y).2.1) := by
      intro y z hyz
      have he (t : T) : ((q.sample (f t)).u n : ℂ) = x 0 := by
        obtain ⟨c, hc⟩ := hline t.val t.property
        rw [hf0, hc, Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero]
      obtain ⟨hr, hs⟩ := q.same_first (Int.cast_injective ((he y).trans (he z).symm))
      apply Subtype.ext
      rw [← hf y, ← hf z, show f y = f z from Prod.ext hr (Prod.ext hyz hs)]
    have hle := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hcard.not_ge (hle.trans q.R_le_m)
  let A' := v 1 / v 0
  let B := x 1 - A' * x 0
  have he (y : V) (hy : y ∈ T) : y 1 = A' * y 0 + B := by
    obtain ⟨c, rfl⟩ := hline y hy
    simp only [A', B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  let g : T → Fin q.S × Fin q.L × Fin q.L := fun y =>
    ((f y).2.2, q.bucket (f y).1, q.bucket (f y).2.1)
  have hlt : Fintype.card (Fin q.S × Fin q.L × Fin q.L) < Fintype.card T := by
    simpa [sq] using q.buckets.trans_lt hcard
  obtain ⟨y, z, hne, hfg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  have hi : Set.InjOn (fun t : V => t 0) T := by
    intro a ha b hb hab
    change a 0 = b 0 at hab
    have ha' := he a ha
    have hb' := he b hb
    ext i
    fin_cases i
    · exact hab
    · exact ha'.trans ((congrArg (fun w => A' * w + B) hab).trans hb'.symm)
  have hs : (f y).2.2 = (f z).2.2 := congrArg Prod.fst hfg
  have hdiff : (f y).1.val ≠ (f z).1.val := by
    intro hh
    apply hne
    apply Subtype.ext
    apply hi y.property z.property
    change y.val 0 = z.val 0
    rw [← hf0, ← hf0]
    simp [Sample.u, sample, hh, hs]
  obtain ⟨y, z, hyz, hfg⟩ : ∃ y z, (f y).1.val < (f z).1.val ∧ g y = g z := by
    rcases lt_or_gt_of_ne hdiff with h1 | h2
    · exact ⟨y, z, h1, hfg⟩
    · exact ⟨z, y, h2, hfg.symm⟩
  have hs' : (f y).2.2 = (f z).2.2 := congrArg Prod.fst hfg
  have h1 : q.bucket (f y).1 = q.bucket (f z).1 := congrArg (fun b => b.2.1) hfg
  have h2 : q.bucket (f y).2.1 = q.bucket (f z).2.1 := congrArg (fun b => b.2.2) hfg
  let a := (f z).1.val - (f y).1.val
  let d := ((f z).2.1.val : ℤ) - (f y).2.1.val
  have ha : q.L * a ≤ q.R := by
    have := q.bucket_close h1.symm
    rw [mul_comm, show a = _ from rfl, Nat.sub_mul]
    omega
  have hd : (q.L : ℤ) * |d| ≤ q.R := by
    have hp := q.bucket_close h2
    have hm' := q.bucket_close h2.symm
    rw [mul_comm, ← abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℤ) ≤ q.L), ← abs_mul]
    unfold d
    rw [sub_mul, abs_le]
    omega
  have hv : (d : ℂ) = A' * a := by
    have hzy : z.val 1 - y.val 1 = A' * (z.val 0 - y.val 0) := by
      rw [he _ z.property, he _ y.property]
      ring
    rw [← hf0, ← hf0, ← hf1, ← hf1] at hzy
    simp only [Sample.u, Sample.v, sample, hs', Int.cast_sub, Int.cast_natCast, Int.cast_mul,
      sub_sub_sub_cancel_right] at hzy
    unfold d a
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hyz.le]
    exact hzy
  let s := T.image (fun x => x 0)
  have hex (u : s) : ∃ t : T, t.val 0 = u.val := by
    obtain ⟨t, ht', he'⟩ := mem_image.mp u.property
    exact ⟨⟨t, ht'⟩, he'⟩
  choose j hj using hex
  have hsz : s.card = T.card := card_image_of_injOn hi
  refine ⟨s, f ∘ j, a, d, A', B, hsz.symm ▸ (q.line.trans_lt hcard),
    Nat.sub_pos_of_lt hyz, ha, hd, hv, ?_⟩
  intro u
  exact ⟨(hf0 (j u)).trans (hj u), (hf1 (j u)).trans ((he _ (j u).property).trans (by rw [hj]))⟩

private abbrev Big := Fin q.L × Fin (10000 * q.R) × Fin (10000 * q.R)

private abbrev Small := Fin q.L × Fin (10000 * q.R)

private def Wide (p : ℤ) (z : ℂ) : Prop := ∃ f : q.Big → Sample, (∀ i, (f i).Valid q) ∧
  (Matrix.of fun i j : q.Big => colValue ((f i).point n p) ((f i).weight z) j).det ≠ 0

private def Narrow (p : ℤ) (z : ℂ) : Prop := ∃ (f : q.Small → Sample) (a b : ℂ),
  (∀ i, (f i).Valid q) ∧ (∀ i, ((f i).v p : ℂ) = a * (f i).u n + b) ∧
  (Matrix.of fun i j : q.Small => ((f i).u n : ℂ) ^ j.2.val * (f i).weight z ^ j.1.val).det ≠ 0

private theorem valid_move {a : ℕ} {d : ℤ} (ha : q.L * a ≤ q.R) (hd : (q.L : ℤ) * |d| ≤ q.R)
    (b : q.Box) (i : Fin q.L) : ((q.sample b).move a d i.val).Valid q := by
  have h₁ := (Nat.mul_le_mul_right a i.isLt.le).trans ha
  have h₂ := (mul_le_mul_of_nonneg_right (show (i.val : ℤ) ≤ q.L by exact_mod_cast i.isLt.le)
    (abs_nonneg d)).trans hd
  simp only [Sample.Valid, Sample.move, sample]
  refine ⟨by omega, b.2.2.isLt.le, ?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
  omega

private theorem thin_samples (p : ℤ) (z : ℂ) (hz : ‖z‖ = 1) (h : Thin (q.grid p) q.m) :
    q.Wide p z := by
  choose b hb using q.grid_mem p
  obtain ⟨D, hD, hd⟩ := q.diffs p
  have hc := q.size
  rw [← q.grid_card p] at hc
  obtain ⟨f, hf⟩ := grid_minor h hd hD hc ![1, 0]
    (fun x => (q.sample (b x)).weight z) (fun _ => Sample.weight_ne hz _)
  refine ⟨fun i => (q.sample (b (f i).1)).move 1 0 (f i).2.val,
    fun i => q.valid_move (by simpa using q.stride) (by simp) _ _, ?_⟩
  simpa only [Sample.point_move, Sample.weight_move, hb, Nat.cast_one, Int.cast_zero, pow_one]
    using hf

private theorem line_samples (p : ℤ) (z : ℂ) (hz : ‖z‖ = 1) (h : ¬ Thin (q.grid p) q.m) :
    q.Narrow p z := by
  obtain ⟨s, b, a, d, u, v, hs, ha, har, hdr, hd, hb⟩ := q.long_line p h
  obtain ⟨f, hf⟩ := line_minor hs ha (fun x => (q.sample (b x)).weight z)
    (fun _ => Sample.weight_ne hz _)
  let g := fun i : q.Small => (q.sample (b (f i).1)).move a d (f i).2.val
  have h0 (i : q.Small) : ((g i).u n : ℂ) = (f i).1.val + (f i).2.val * (a : ℂ) := by
    have hpt := congrFun (Sample.point_move (n := n) p (q.sample (b (f i).1)) a d (f i).2.val) 0
    change ((g i).u n : ℂ) = ((q.sample (b (f i).1)).u n : ℂ) + (f i).2.val * (a : ℂ) at hpt
    rw [(hb _).1] at hpt
    exact hpt
  refine ⟨g, u, v, fun _ => q.valid_move har hdr _ _, ?_, ?_⟩
  · intro i
    have hpt := congrFun (Sample.point_move (n := n) p (q.sample (b (f i).1)) a d (f i).2.val) 1
    change ((g i).v p : ℂ) = ((q.sample (b (f i).1)).v p : ℂ) + (f i).2.val * (d : ℂ) at hpt
    rw [hpt, (hb _).2, h0, hd]
    ring
  · simp only [h0]
    simpa only [g, Sample.weight_move] using hf

private theorem samples (p : ℤ) (z : ℂ) (hz : ‖z‖ = 1) : q.Wide p z ∨ q.Narrow p z := by
  by_cases h : Thin (q.grid p) q.m
  · exact Or.inl (q.thin_samples p z hz h)
  · exact Or.inr (q.line_samples p z hz h)

end Sizes

end

end MetaMathlibExt.PerrinNegSq

/-
# The bounded complex phase of a sample
-/

namespace MetaMathlibExt.PerrinNegSq

open Finset

section

variable {n : ℕ} {H : ℝ}

namespace Sizes

variable (q : Sizes n H)

private noncomputable def X : ℝ := q.R * (q.L : ℝ)

private def T : ℕ := 1000 * q.R * q.L

private theorem T_eq : (q.T : ℝ) = 1000 * q.X := by simp [T, X, mul_assoc]

private theorem X_ge : (q.L : ℝ) ≤ q.X := by
  unfold X
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast q.R_pos)

private theorem X_one : 1 ≤ q.X := by
  have h : (100 : ℝ) ≤ q.L := by exact_mod_cast q.lower
  linarith [q.X_ge]

include q in
private theorem n_ge : (10 : ℝ) ^ 95 ≤ n := by exact_mod_cast q.large

private theorem card_le {N : ℕ} (h : N ≤ n * n * n) : (N : ℝ) ≤ Real.exp q.X := by
  have hn := q.n_ge
  have h1 : Real.log ((n : ℝ) * n * n) ≤ q.X := by
    rw [show (n : ℝ) * n * n = (n : ℝ) ^ 3 by ring, Real.log_pow]
    push_cast
    linarith [q.log_le, q.X_ge, q.X_one]
  exact le_trans (by exact_mod_cast h : (N : ℝ) ≤ n * (n : ℝ) * n)
    ((Real.log_le_iff_le_exp (by
      have : (0 : ℝ) < n := by linarith
      positivity)).mp h1)

private theorem poly_le : 10000 * q.R ≤ n := (Nat.le_mul_of_pos_right _ q.L_pos).trans q.maxDeg

private theorem big_card : (Fintype.card q.Big : ℝ) ≤ Real.exp q.X := by
  apply q.card_le
  simp only [Big, Fintype.card_prod, Fintype.card_fin]
  rw [mul_assoc n n n]
  exact Nat.mul_le_mul (q.stride.trans q.R_le) (Nat.mul_le_mul q.poly_le q.poly_le)

private theorem small_card : (Fintype.card q.Small : ℝ) ≤ Real.exp q.X := by
  apply q.card_le
  simp only [Small, Fintype.card_prod, Fintype.card_fin]
  rw [mul_comm q.L]
  exact q.maxDeg.trans (le_trans (Nat.le_mul_of_pos_left _ (by have := q.large; omega : 0 < n))
    (Nat.le_mul_of_pos_right _ (by have := q.large; omega)))

end Sizes

private def Branch (n : ℕ) (p : ℤ) : Prop := |(p : ℝ)| ≤ 2 * n ∧ |(n : ℝ) * kappa + p| ≤ 1

private theorem branch_exists (hn : 10 ^ 95 ≤ n) : ∃ p : ℤ, Branch n p := by
  refine ⟨-round (n * kappa), ?_⟩
  have hk : kappa ≤ 1 := by
    unfold kappa
    rw [div_le_iff₀ (by positivity)]
    linarith [le_abs_self (Complex.arg xi), Complex.abs_arg_le_pi xi, Real.pi_pos]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)
  have h3 := mul_nonneg (Nat.cast_nonneg n) kappa_nonneg
  have h4 := abs_le.mp (abs_sub_round (n * kappa))
  unfold Branch
  push_cast
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

private noncomputable def phase (u v : ℂ) : ℂ :=
  Complex.I * (2 * (Real.pi : ℂ) * (kappa * u + v))

private theorem phase_real (u v : ℤ) :
    phase u v = Complex.I * ((2 * Real.pi * (kappa * u + v) : ℝ) : ℂ) := by
  simp only [phase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]

namespace Sample

variable {q : Sizes n H} {x : Sample} {p : ℤ}

private theorem norm_phase (hx : x.Valid q) (hp : Branch n p) :
    ‖phase (x.u n) (x.v p)‖ ≤ 40 * q.R := by
  have hπ := Real.pi_pos
  have hk : |kappa| ≤ 1 := by
    rw [abs_of_nonneg kappa_nonneg, kappa, div_le_iff₀ (by positivity)]
    linarith [le_abs_self (Complex.arg xi), Complex.abs_arg_le_pi xi]
  have hr : (x.r : ℝ) ≤ 2 * q.R := by exact_mod_cast hx.1
  have hs : (x.s : ℝ) ≤ q.R := by exact_mod_cast hx.2.1.trans q.width
  have ht : |(x.t : ℝ)| ≤ 2 * q.R := by exact_mod_cast hx.2.2
  have he : kappa * (x.u n : ℝ) + x.v p =
      (x.r : ℝ) * kappa + x.t - x.s * ((n : ℝ) * kappa + p) := by
    simp only [u, v, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  rw [phase_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), he]
  have h1 : |(x.r : ℝ) * kappa| ≤ 2 * q.R := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) hk).trans hr
  have h2 : |(x.s : ℝ) * ((n : ℝ) * kappa + p)| ≤ q.R := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_of_le_one_right (by positivity) hp.2).trans hs
  have h3 := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 ht)) h2)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).trans ?_
  nlinarith [Real.pi_lt_four, Nat.cast_nonneg q.R (α := ℝ)]

private theorem exp_phase (x : Sample) (n : ℕ) (p : ℤ) :
    Complex.exp (phase (x.u n) (x.v p)) * (xi ^ n) ^ x.s = xi ^ x.r := by
  rw [phase_real]
  change ex (kappa * (x.u n : ℝ) + x.v p) * (xi ^ n) ^ x.s = xi ^ x.r
  rw [ex_add, ex_int, mul_one, ← ex_kappa, ← ex_nat_mul, ← ex_nat_mul, ← ex_nat_mul, ← ex_add]
  congr 1
  unfold u
  push_cast
  ring

private theorem phase_unit (x : Sample) (n : ℕ) (p : ℤ) :
    ‖Complex.exp (phase (x.u n) (x.v p))‖ = 1 := by
  have h := congrArg norm (exp_phase x n p)
  simpa only [norm_mul, norm_pow, norm_xi, one_pow, mul_one] using h

private theorem pow_difference {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  rw [← geom_sum₂_mul a b k, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (by simp [norm_pow, ha, hb])

private theorem weight_norm {z : ℂ} (hz : ‖z‖ = 1) (x : Sample) : ‖x.weight z‖ = 1 := by
  simp only [weight, norm_mul, norm_pow, norm_xi, hz, one_pow, one_mul]

private theorem phase_error {z : ℂ} (hz : ‖z‖ = 1) (x : Sample) (n : ℕ) (p : ℤ) (l : ℕ) :
    ‖x.weight z ^ l - Complex.exp (l * phase (x.u n) (x.v p))‖ ≤
      l * ((x.s : ℝ) * ‖xi ^ n * z - 1‖) := by
  rw [Complex.exp_nat_mul]
  refine (pow_difference (weight_norm hz x) (phase_unit x n p) l).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hunit : ‖xi ^ n * z‖ = 1 := by simp [norm_pow, norm_xi, hz]
  have hh := pow_difference hunit norm_one x.s
  rw [one_pow] at hh
  have he : x.weight z - Complex.exp (phase (x.u n) (x.v p)) =
      Complex.exp (phase (x.u n) (x.v p)) * ((xi ^ n * z) ^ x.s - 1) := by
    rw [mul_sub, mul_one, mul_pow, ← mul_assoc, exp_phase, weight]
  rwa [he, norm_mul, phase_unit, one_mul]

end Sample

end

end MetaMathlibExt.PerrinNegSq

/-
# Taylor approximation for the sample phases
-/

namespace MetaMathlibExt.PerrinNegSq

open Finset

section

variable {n : ℕ} {H : ℝ} {q : Sizes n H} {p : ℤ} {x : Sample}

private theorem coordinates (hp : Branch n p) (hx : x.Valid q) :
    |(x.u n : ℝ)| ≤ (n : ℝ) ^ 4 ∧ |(x.v p : ℝ)| ≤ (n : ℝ) ^ 4 := by
  have hr : (x.r : ℝ) ≤ 2 * n := by exact_mod_cast hx.1.trans (Nat.mul_le_mul_left _ q.R_le)
  have hs : (x.s : ℝ) ≤ n := by exact_mod_cast (hx.2.1.trans q.width).trans q.R_le
  have ht : |(x.t : ℝ)| ≤ 2 * n := by
    have h : |x.t| ≤ 2 * (n : ℤ) := hx.2.2.trans (by have := q.R_le; omega)
    exact_mod_cast h
  have hn : (10 : ℝ) ≤ n := by linarith [q.n_ge]
  have h4 : 2 * (n : ℝ) + 2 * n * n ≤ (n : ℝ) ^ 4 := by
    have h2 : (10 : ℝ) * n ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 2)]
  simp only [Sample.u, Sample.v, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * x.s)]
    nlinarith
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x.s : (0 : ℝ) ≤ x.s)]
    exact (add_le_add ht (mul_le_mul hp.1 hs (by positivity) (by positivity))).trans h4

private theorem int_power_bound {a : ℤ} (ha : |(a : ℝ)| ≤ (n : ℝ) ^ 4)
    {j : ℕ} (hj : j ≤ 10000 * q.R) : |(a : ℝ)| ^ j ≤ Real.exp (4 * q.X) := by
  have hn := q.n_ge
  have hlog := q.log_le
  have hR := Nat.cast_nonneg q.R (α := ℝ)
  calc
    _ ≤ ((n : ℝ) ^ 4) ^ (10000 * q.R) :=
      (pow_le_pow_left₀ (abs_nonneg _) ha _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hj)
    _ ≤ _ := by
      have h : (0 : ℝ) < n := by linarith
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow]
      unfold Sizes.X
      push_cast
      linarith [mul_le_mul_of_nonneg_left hlog hR]

private theorem coeff_bound (hp : Branch n p) (hx : x.Valid q) {i j : ℕ}
    (hi : i ≤ 10000 * q.R) (hj : j ≤ 10000 * q.R) :
    |(x.u n : ℝ)| ^ i * |(x.v p : ℝ)| ^ j ≤ Real.exp (8 * q.X) := by
  obtain ⟨hu, hv⟩ := coordinates hp hx
  refine (mul_le_mul (int_power_bound hu hi) (int_power_bound hv hj) (by positivity)
    (by positivity)).trans ?_
  rw [← Real.exp_add, show 4 * q.X + 4 * q.X = 8 * q.X by ring]

private noncomputable def truncExp (T : ℕ) (w : ℂ) := ∑ i ∈ range T, w ^ i / (i.factorial : ℂ)

private theorem trunc_error {w : ℂ} (hw : ‖w‖ ≤ 40 * q.X) :
    ‖Complex.exp w - truncExp q.T w‖ ≤ Real.exp (-1100 * q.X) := by
  have hT := q.T_eq
  have hX := q.X_one
  have hdiv : ‖w‖ / (q.T.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith
  have hfac := Real.pow_div_factorial_le_exp (16 * ‖w‖) (by positivity) q.T
  rw [mul_pow, mul_div_assoc] at hfac
  refine (Complex.exp_bound' hdiv).trans ?_
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 16 ^ q.T by positivity)
  rw [← mul_assoc, show (16 : ℝ) ^ q.T = Real.exp (q.T * Real.log 16) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  rw [show (16 : ℝ) ^ q.T = Real.exp (q.T * Real.log 16) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hfac
  refine (mul_le_mul_of_nonneg_right hfac (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h16 : (2.7 : ℝ) ≤ Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  linarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg q.T)]

private noncomputable def approxEntry (T i j l : ℕ) (u v : ℂ) : ℂ :=
  u ^ i * v ^ j * truncExp T (l * phase u v)

private theorem entry_error {z : ℂ} (hz : ‖z‖ = 1) (hp : Branch n p) (hx : x.Valid q)
    (hsmall : ‖xi ^ n * z - 1‖ ≤ Real.exp (-(Real.sqrt n * (H + 1) / 1000)))
    {i j l : ℕ} (hi : i ≤ 10000 * q.R) (hj : j ≤ 10000 * q.R) (hl : l ≤ q.L) :
    ‖(x.u n : ℂ) ^ i * (x.v p : ℂ) ^ j * x.weight z ^ l -
      approxEntry q.T i j l (x.u n) (x.v p)‖ ≤ Real.exp (-1000 * q.X) := by
  have hX := q.X_one
  have hT := q.T_eq
  have hl' : (l : ℝ) ≤ q.L := by exact_mod_cast hl
  have hph : ‖(l : ℂ) * phase (x.u n) (x.v p)‖ ≤ 40 * q.X := by
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul hl' (Sample.norm_phase hx hp) (norm_nonneg _) (by positivity)).trans ?_
    unfold Sizes.X
    exact le_of_eq (by ring)
  have h1 := x.phase_error hz n p l
  have h2 : (l : ℝ) * (x.s * ‖xi ^ n * z - 1‖) ≤ Real.exp (-1100 * q.X) := by
    rw [← mul_assoc]
    have hs : (x.s : ℝ) ≤ q.R := by exact_mod_cast hx.2.1.trans q.width
    have hlx : (l : ℝ) * x.s ≤ Real.exp q.X := by
      have h := mul_le_mul hl' hs (by positivity) (by positivity)
      rw [mul_comm (q.L : ℝ)] at h
      exact h.trans (by change q.X ≤ Real.exp q.X; linarith [Real.add_one_le_exp q.X])
    refine (mul_le_mul hlx hsmall (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := q.accuracy
    unfold Sizes.X at *
    linarith
  have h3 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h1.trans h2) (trunc_error hph))
  rw [approxEntry, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_intCast,
    Complex.norm_intCast]
  refine (mul_le_mul (coeff_bound hp hx hi hj) h3 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← two_mul, ← mul_assoc, mul_comm (Real.exp (8 * q.X)), mul_assoc, ← Real.exp_add]
  have htwo : 2 ≤ Real.exp q.X := by linarith [Real.add_one_le_exp q.X]
  refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

end

end MetaMathlibExt.PerrinNegSq

/-
# A height bound for nonzero interpolation determinants
-/

namespace MetaMathlibExt.PerrinNegSq

open NumberField Matrix Finset IntermediateField

noncomputable section

private theorem integral_lower {K : Type} [Field K] [NumberField K]
    (hD : Module.finrank ℚ K ≤ 12) (y : K) (hi : IsIntegral ℤ y)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ f : K →+* ℂ, ‖f y‖ ≤ Real.exp B) (g : K →+* ℂ) :
    -(12 * B) ≤ Real.log ‖g y‖ := by
  have h0 := log_norm_le_height g y⁻¹
  rw [map_inv₀, norm_inv, Real.log_inv, absLogHeight₁_inv, absLogHeight₁_eq,
    mul_div_cancel₀ _ (finrank_pos_real (K := K)).ne'] at h0
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v y) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)]
    have he := FinitePlace.norm_le_one (K := K) (R := 𝓞 K) (v := FinitePlace.maximalIdeal v)
      ⟨y, hi⟩
    rwa [FinitePlace.norm_embedding_eq] at he
  have hi' (v : InfinitePlace K) : Real.posLog (v y) ≤ B := by
    rw [← InfinitePlace.norm_embedding_eq v y]
    unfold Real.posLog
    apply max_le hB
    rcases (norm_nonneg (v.embedding y)).eq_or_lt with hz | hpos
    · rwa [← hz, Real.log_zero]
    · exact (Real.log_le_iff_le_exp hpos).mpr (h v.embedding)
  have hb : Height.logHeight₁ y ≤ 12 * B := by
    rw [NumberField.logHeight₁_eq, hfin, add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hD :
      (Module.finrank ℚ K : ℝ) ≤ 12) hB)
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hi' v) (Nat.cast_nonneg _)
  linarith

private theorem integral_cube {K : Type} [Field K] {x : K} (h : x ^ 3 = x + 1) :
    IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 3 - (Polynomial.X + Polynomial.C 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · rw [Polynomial.degree_add_C (by simp)]
    simp
  · simp [h]

private theorem xi_integral_bound (L : IntermediateField ℚ ℂ) (hK : K1 ≤ L) :
    IsIntegral ℤ (⟨xi, hK xi_mem_K1⟩ : L) ∧
      ∀ f : L →+* ℂ, ‖f (⟨xi, hK xi_mem_K1⟩ : L)‖ ≤ Real.exp 2 := by
  let b : L := ⟨rb, hK rb_mem_K1⟩
  let c : L := ⟨rc, hK rc_mem_K1⟩
  have hb : b ^ 3 = b + 1 := by ext; simp [b, rb_cube]
  have hc : c ^ 3 = c + 1 := by ext; simp [c, rc_cube]
  have he : (⟨xi, hK xi_mem_K1⟩ : L) = c * (b ^ 2 - 1) := by
    apply Subtype.ext
    change xi = rc * (rb ^ 2 - 1)
    rw [xi_def, div_eq_iff rb_ne_zero]
    linear_combination -rc * rb_cube
  rw [he]
  refine ⟨(integral_cube hc).mul (((integral_cube hb).pow 2).sub isIntegral_one), ?_⟩
  intro f
  have h1 := norm_le_of_cube (z := f b) (by rw [← map_pow, hb, map_add, map_one])
  have h2 := norm_le_of_cube (z := f c) (by rw [← map_pow, hc, map_add, map_one])
  rw [map_mul, map_sub, map_pow, map_one, norm_mul]
  have h3 := norm_sub_le (f b ^ 2) 1
  rw [norm_pow, norm_one] at h3
  have h4 : ‖f b ^ 2 - 1‖ ≤ 3 := by nlinarith [norm_nonneg (f b)]
  have hexp : (4 : ℝ) ≤ Real.exp 2 := by
    rw [← Real.log_le_iff_le_exp (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  exact (mul_le_mul h2 h4 (norm_nonneg _) (by norm_num)).trans (by linarith)

private theorem denominator (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hd : Module.finrank ℚ L ≤ 12) (z : L) {H : ℝ} (hh : absLogHeight₁ z ≤ H) :
    ∃ d : ℕ, d ≠ 0 ∧ (d : ℝ) ≤ Real.exp (12 * H) ∧ IsIntegral ℤ ((d : L) * z) ∧
      ∀ f : L →+* ℂ, ‖f z‖ ≤ Real.exp (12 * H) := by
  have : NumberField L := {}
  have hm : (Module.finrank ℚ L : ℝ) * absLogHeight₁ z ≤ 12 * H :=
    mul_le_mul (by exact_mod_cast hd) hh (absLogHeight₁_nonneg _) (by norm_num)
  obtain ⟨d, hd0, hd', hi⟩ := NumberField.exists_nat_le_mulHeight₁ z
  refine ⟨d, hd0, hd'.trans ?_, hi, fun f => ?_⟩
  · rw [← Real.log_le_iff_le_exp (Height.mulHeight₁_pos _), ← Height.logHeight₁_eq_log_mulHeight₁]
    rwa [absLogHeight₁_eq, mul_div_cancel₀ _ (finrank_pos_real (K := L)).ne'] at hm
  · rcases (norm_nonneg (f z)).eq_or_lt with hz | hz
    · rw [← hz]; positivity
    · exact (Real.log_le_iff_le_exp hz).mp ((log_norm_le_height f z).trans hm)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {H : ℝ}

private theorem matrix_lower {K : Type} [Field K] [NumberField K]
    (hD : Module.finrank ℚ K ≤ 12) (g : K →+* ℂ) (M : Matrix ι ι K) {X : ℝ} (hX : 1 ≤ X)
    (hN : (Fintype.card ι : ℝ) ≤ Real.exp X) (hM : (g.mapMatrix M).det ≠ 0)
    {d : ℕ} (hd : d ≠ 0) (hd' : (d : ℝ) ≤ Real.exp (12 * X))
    (hi : ∀ i j, IsIntegral ℤ ((d : K) * M i j))
    (hb : ∀ (f : K →+* ℂ) i j, ‖f (M i j)‖ ≤ Real.exp (24 * X)) :
    Real.exp (Fintype.card ι * (-456 * X)) ≤ ‖(g.mapMatrix M).det‖ := by
  let N := Fintype.card ι
  let A := (d : K) • M
  have hi' : IsIntegral ℤ A.det := IsIntegral.det hi
  have hh (f : K →+* ℂ) : ‖f A.det‖ ≤ Real.exp (N * (X + 36 * X)) := by
    rw [RingHom.map_det]
    apply det_norm_exp _ hN
    intro i j
    change ‖f ((d : K) * M i j)‖ ≤ _
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    refine (mul_le_mul hd' (hb f i j) (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add, show 12 * X + 24 * X = 36 * X by ring]
  have hpos : 0 ≤ X := by linarith
  have hl := integral_lower hD A.det hi' (by positivity) hh g
  have he : g A.det = (d : ℂ) ^ N * (g.mapMatrix M).det := by
    rw [show A = _ from rfl, det_smul, map_mul, map_pow, map_natCast, RingHom.map_det]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hl' := (Real.log_le_iff_le_exp hd0).mpr hd'
  rw [he, norm_mul, norm_pow, Complex.norm_natCast,
    Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hM), Real.log_pow] at hl
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hM)]
  change (N : ℝ) * (-456 * X) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg N)]

private def sampleMatrix (n : ℕ) (p : ℤ) (z : ℂ) (f : ι → Sample) (i j l : ι → ℕ) :
    Matrix ι ι ℂ := Matrix.of fun a b => ((f a).u n : ℂ) ^ i b * ((f a).v p : ℂ) ^ j b *
      ((f a).weight z) ^ l b

private theorem norm_pow_exp {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ Real.exp b) {k m : ℕ}
    (hk : k ≤ m) (hb : 0 ≤ b) : a ^ k ≤ Real.exp (m * b) := by
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ ha h _).trans (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hb) hk)

private theorem sample_lower (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hK : K1 ≤ L) (hd : Module.finrank ℚ L ≤ 12) {z : ℂ} (hz : z ∈ L)
    (hh : absLogHeight₁ (⟨z, hz⟩ : L) ≤ H) (q : Sizes n H) {p : ℤ} (hp : Branch n p)
    (hN : (Fintype.card ι : ℝ) ≤ Real.exp q.X) (f : ι → Sample) (hf : ∀ a, (f a).Valid q)
    (i j l : ι → ℕ) (hi : ∀ a, i a ≤ 10000 * q.R) (hj : ∀ a, j a ≤ 10000 * q.R)
    (hl : ∀ a, l a ≤ q.L) (hne : (sampleMatrix n p z f i j l).det ≠ 0) :
    Real.exp (Fintype.card ι * (-456 * q.X)) ≤ ‖(sampleMatrix n p z f i j l).det‖ := by
  have : NumberField L := {}
  let x : L := ⟨xi, hK xi_mem_K1⟩
  let y : L := ⟨z, hz⟩
  let M : Matrix ι ι L := Matrix.of fun a b =>
    ((f a).u n : L) ^ i b * ((f a).v p : L) ^ j b *
      (x ^ (f a).r * y ^ (f a).s) ^ l b
  let g := L.val.toRingHom
  have e : sampleMatrix n p z f i j l = g.mapMatrix M := by
    ext a b
    change _ = g (M a b)
    simp only [M, sampleMatrix, of_apply, Sample.weight, map_mul, map_intCast, map_pow]
    rfl
  rw [e] at hne ⊢
  obtain ⟨d, hd0, hd', hy, hy'⟩ := denominator L hd y hh
  obtain ⟨hx, hx'⟩ := xi_integral_bound L hK
  have hH := q.nonneg
  have hds : ((d : ℝ) ^ (q.S * q.L)) ≤ Real.exp (12 * q.X) := by
    refine (norm_pow_exp (Nat.cast_nonneg _) hd' le_rfl (by positivity)).trans ?_
    rw [Real.exp_le_exp, Nat.cast_mul, Sizes.X]
    linarith [mul_le_mul_of_nonneg_right q.height (Nat.cast_nonneg q.L)]
  refine matrix_lower hd g M q.X_one hN hne (d := d ^ (q.S * q.L))
    (pow_ne_zero _ hd0) (by rw [Nat.cast_pow]; exact hds) ?_ ?_
  · intro a b
    have hle := Nat.mul_le_mul (hf a).2.1 (hl b)
    have hiy : IsIntegral ℤ ((d : L) ^ (q.S * q.L) * y ^ ((f a).s * l b)) := by
      have hei : (d : L) ^ (q.S * q.L) * y ^ ((f a).s * l b) =
          (d : L) ^ (q.S * q.L - (f a).s * l b) * ((d : L) * y) ^ ((f a).s * l b) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hei]
      exact ((isIntegral_natCast _).pow _).mul (hy.pow _)
    simp only [M, of_apply, Nat.cast_pow]
    rw [mul_pow (x ^ (f a).r), ← pow_mul y]
    rw [show ∀ a b c d e : L, a * (b * c * (d * e)) = b * c * d * (a * e) by intros; ring]
    exact (((isIntegral_intCast _).pow _).mul ((isIntegral_intCast _).pow _)).mul
      ((hx.pow _).pow _) |>.mul hiy
  · intro φ a b
    have hs := Nat.mul_le_mul (hf a).2.1 (hl b)
    have hr := Nat.mul_le_mul (hf a).1 (hl b)
    have h1 : ‖φ x‖ ^ ((f a).r * l b) ≤ Real.exp (4 * q.X) := by
      refine (norm_pow_exp (norm_nonneg _) (hx' φ) hr (by norm_num)).trans ?_
      rw [Real.exp_le_exp, Sizes.X]
      push_cast
      exact le_of_eq (by ring)
    have h2 : ‖φ y‖ ^ ((f a).s * l b) ≤ Real.exp (12 * q.X) := by
      refine (norm_pow_exp (norm_nonneg _) (hy' φ) hs (by positivity)).trans ?_
      rw [Real.exp_le_exp, Sizes.X]
      push_cast
      linarith [mul_le_mul_of_nonneg_right q.height (Nat.cast_nonneg q.L)]
    simp only [M, of_apply, map_mul, map_pow, map_intCast, norm_mul, norm_pow,
      Complex.norm_intCast]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    refine (mul_le_mul (coeff_bound hp (hf a) (hi b) (hj b))
      (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)

end

end MetaMathlibExt.PerrinNegSq

/-
# Rank of the Taylor approximation on the plane and on a line
-/

namespace MetaMathlibExt.PerrinNegSq

open Finset Matrix Submodule

noncomputable section

variable {ι : Type} {K T : ℕ}

private def powers (u w : ι → ℂ) (K T : ℕ) : Submodule ℂ (ι → ℂ) :=
  span ℂ (Set.range (fun (j : Fin K × Fin T) (x : ι) => u x ^ j.1.val * w x ^ j.2.val))

private theorem powers_rank [Fintype ι] (A : Matrix ι ι ℂ) {u w : ι → ℂ}
    (h : ∀ j, A.col j ∈ powers u w K T) : A.rank ≤ K * T := by
  rw [rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono (show span ℂ (Set.range A.col) ≤ powers u w K T from
    span_le.mpr (Set.range_subset_iff.mpr h))).trans ?_
  unfold powers
  exact (finrank_range_le_card (R := ℂ) (fun (j : Fin K × Fin T) (x : ι) =>
    u x ^ j.1.val * w x ^ j.2.val)).trans (by simp)

private theorem power_term (u w : ι → ℂ) (a b : ℂ) {i j r : ℕ}
    (hi : i + j < K) (hr : r + j < T) :
    (fun x => u x ^ i * (a * u x + b * w x) ^ j * w x ^ r) ∈ powers u w K T := by
  induction j generalizing i r with
  | zero =>
    simp only [pow_zero, mul_one]
    exact subset_span ⟨(⟨i, hi⟩, ⟨r, hr⟩), rfl⟩
  | succ j ih =>
    have h1 := (powers u w K T).smul_mem a (ih (i := i+1) (r := r) (by omega) (by omega))
    have h2 := (powers u w K T).smul_mem b (ih (i := i) (r := r+1) (by omega) (by omega))
    convert (powers u w K T).add_mem h1 h2 using 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

private theorem linear_phase {u v w : ι → ℂ} (h : ∀ x, w x = phase (u x) (v x)) :
    ∃ a b : ℂ, ∀ x, v x = a * u x + b * w x := by
  refine ⟨-(kappa : ℂ), (Complex.I * (2 * Real.pi : ℂ))⁻¹, fun x => ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h, phase, ← mul_assoc Complex.I (2 * (Real.pi : ℂ)) (kappa * u x + v x),
    inv_mul_cancel_left₀ (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hπ))]
  ring

private theorem wide_col (u v : ι → ℂ) (T l i j : ℕ) (hi : i < K) (hj : j < K) :
    (fun x => approxEntry T i j l (u x) (v x)) ∈
      powers u (fun x => phase (u x) (v x)) (2 * K) (2 * K + T) := by
  let w := fun x => phase (u x) (v x)
  obtain ⟨a, b, hab⟩ := linear_phase (u := u) (v := v) (w := w) (fun _ => rfl)
  let term (r : ℕ) (x : ι) := u x ^ i * (a * u x + b * w x) ^ j * w x ^ r
  have he : (fun x => approxEntry T i j l (u x) (v x)) =
      ∑ r ∈ range T, ((l : ℂ) ^ r / (r.factorial : ℂ)) • term r := by
    funext x
    simp only [approxEntry, truncExp, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]
    apply sum_congr rfl
    intro r _
    rw [← hab]
    dsimp [w]
    ring
  rw [he]
  refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ ?_
  have h := mem_range.mp hr
  exact power_term u w a b (by omega) (by omega)

private theorem narrow_col (u : ι → ℂ) (a b : ℂ) (T l i : ℕ) (hi : i < K) :
    (fun x => approxEntry T i 0 l (u x) (a * u x + b)) ∈ powers u (fun _ => 1) (K + T) 1 := by
  let c := (l : ℂ) * Complex.I * (2 * Real.pi) * (kappa + a)
  let d := (l : ℂ) * Complex.I * (2 * Real.pi) * b
  have hphase (x : ι) : (l : ℂ) * phase (u x) (a * u x + b) = c * u x + d := by
    unfold c d phase
    ring
  have hterm (j : ℕ) (t : ℕ) (ht : t + j < K + T) :
      (fun x => u x ^ t * (c * u x + d) ^ j) ∈ powers u (fun _ => 1) (K + T) 1 := by
    induction j generalizing t with
    | zero =>
      simp only [pow_zero, mul_one]
      apply subset_span
      exact ⟨(⟨t, ht⟩, 0), by simp⟩
    | succ j ih =>
      have h₁ := Submodule.smul_mem _ c (ih (t+1) (by omega))
      have h₂ := Submodule.smul_mem _ d (ih t (by omega))
      convert Submodule.add_mem _ h₁ h₂ using 1
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  have he : (fun x => approxEntry T i 0 l (u x) (a * u x + b)) =
      ∑ r ∈ range T, ((r.factorial : ℂ)⁻¹) • (fun x => u x ^ i * (c * u x + d) ^ r) := by
    funext x
    simp only [approxEntry, pow_zero, mul_one, truncExp, hphase, mul_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl (fun r _ => by ring)
  rw [he]
  exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _
    (hterm r i (by have := mem_range.mp hr; omega))

namespace Sizes

variable {n : ℕ} {H : ℝ} (q : Sizes n H)

private def wideApprox (u v : q.Big → ℂ) : Matrix q.Big q.Big ℂ :=
  Matrix.of fun x j => approxEntry q.T j.2.1.val j.2.2.val j.1.val (u x) (v x)

private def narrowApprox (u : q.Small → ℂ) (a b : ℂ) : Matrix q.Small q.Small ℂ :=
  Matrix.of fun x j => approxEntry q.T j.2.val 0 j.1.val (u x) (a * u x + b)

private theorem wide_rank (u v : q.Big → ℂ) : 2 * (q.wideApprox u v).rank ≤ Fintype.card q.Big := by
  have hr : (q.wideApprox u v).rank ≤ 2 * (10000 * q.R) * (2 * (10000 * q.R) + q.T) := by
    apply powers_rank _ (u := u) (w := fun x => phase (u x) (v x))
    exact fun j => wide_col u v q.T j.1.val j.2.1.val j.2.2.val j.2.1.isLt j.2.2.isLt
  refine (Nat.mul_le_mul_left _ hr).trans ?_
  simp only [Big, Fintype.card_prod, Fintype.card_fin, T]
  nlinarith [Nat.mul_le_mul_right (q.R ^ 2) q.lower]

private theorem narrow_rank (u : q.Small → ℂ) (a b : ℂ) :
    2 * (q.narrowApprox u a b).rank ≤ Fintype.card q.Small := by
  have hr : (q.narrowApprox u a b).rank ≤ (10000 * q.R + q.T) * 1 := by
    apply powers_rank _ (u := u) (w := fun _ => 1)
    exact fun j => narrow_col u a b q.T j.1.val j.2.val j.2.isLt
  refine (Nat.mul_le_mul_left _ hr).trans ?_
  simp only [Small, Fintype.card_prod, Fintype.card_fin, T]
  nlinarith [Nat.mul_le_mul_right q.R q.lower]

end Sizes

end

end MetaMathlibExt.PerrinNegSq

/-
# Separation of large powers of the Perrin root ratio
-/

namespace MetaMathlibExt.PerrinNegSq

open Matrix NumberField IntermediateField

private theorem det_contradiction {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {H : ℝ}
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hK : K1 ≤ L)
    (hd : Module.finrank ℚ L ≤ 12) {z : ℂ} (hz : z ∈ L) (hu : ‖z‖ = 1)
    (hh : absLogHeight₁ (⟨z, hz⟩ : L) ≤ H) (q : Sizes n H) {p : ℤ} (hp : Branch n p)
    (hsmall : ‖xi ^ n * z - 1‖ ≤ Real.exp (-(Real.sqrt n * (H + 1) / 1000)))
    (hpos : 0 < Fintype.card ι) (hN : (Fintype.card ι : ℝ) ≤ Real.exp q.X)
    (f : ι → Sample) (hf : ∀ a, (f a).Valid q) (i j l : ι → ℕ)
    (hi : ∀ a, i a ≤ 10000 * q.R) (hj : ∀ a, j a ≤ 10000 * q.R) (hl : ∀ a, l a ≤ q.L)
    (hne : (sampleMatrix n p z f i j l).det ≠ 0)
    (hrank : 2 * (Matrix.of fun a b : ι =>
      approxEntry q.T (i b) (j b) (l b) ((f a).u n) ((f a).v p)).rank ≤ Fintype.card ι) :
    False := by
  have hlow := sample_lower L hK hd hz hh q hp hN f hf i j l hi hj hl hne
  have hnorm (a b : ι) : ‖sampleMatrix n p z f i j l a b‖ ≤ Real.exp (8 * q.X) := by
    rw [sampleMatrix, Matrix.of_apply, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      Sample.weight_norm hu, one_pow, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    exact coeff_bound hp (hf a) (hi b) (hj b)
  have hhigh := det_approximation _ _ q.X_one hN hrank hnorm
    (fun a b => entry_error hu hp (hf a) hsmall (hi b) (hj b) (hl b))
  have hc := Real.exp_le_exp.mp (hlow.trans hhigh)
  have hpos' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  have h := le_of_mul_le_mul_left hc hpos'
  linarith [q.X_one]

private theorem perrin_unit_separation : UnitSeparation := by
  intro L _ hK hd n hn z hz hu H hh hH _
  by_contra! hsmall
  obtain ⟨q⟩ := sizes_exist hn ((absLogHeight₁_nonneg _).trans hh) hH
  obtain ⟨p, hp⟩ := branch_exists hn
  have hL := q.L_pos
  have hR := q.R_pos
  rcases q.samples p z hu with ⟨f, hf, hne⟩ | ⟨f, a, b, hf, hab, hne⟩
  · have hs : 0 < Fintype.card q.Big := by
      simp only [Sizes.Big, Fintype.card_prod, Fintype.card_fin]
      positivity
    exact det_contradiction L hK hd hz hu hh q hp hsmall hs q.big_card f hf
      (fun i => i.2.1.val) (fun i => i.2.2.val) (fun i => i.1.val)
      (fun i => i.2.1.isLt.le) (fun i => i.2.2.isLt.le) (fun i => i.1.isLt.le) hne
      (q.wide_rank (fun i => (f i).u n) (fun i => (f i).v p))
  · have hs : 0 < Fintype.card q.Small := by
      simp only [Sizes.Small, Fintype.card_prod, Fintype.card_fin]
      positivity
    refine det_contradiction L hK hd hz hu hh q hp hsmall hs q.small_card f hf
      (fun i => i.2.val) (fun _ => 0) (fun i => i.1.val)
      (fun i => i.2.isLt.le) (fun _ => Nat.zero_le _) (fun i => i.1.isLt.le) ?_ ?_
    · simpa only [sampleMatrix, pow_zero, mul_one] using hne
    · simp only [hab]
      exact q.narrow_rank (fun i => (f i).u n) a b

/-- The quotient `xi` of the nonreal Perrin roots satisfies `XiSeparation`. -/
public theorem perrin_separation : XiSeparation := xiSeparation_of_unit perrin_unit_separation

end MetaMathlibExt.PerrinNegSq

/-
# Negative-index Perrin squares with bounded index gap
-/

namespace MetaMathlibExt.PerrinNegSq

/-- The consecutive triples of the backward Perrin recurrence starting at $(5,5,2)$, with update
$(x,y,z)\mapsto(y,z,x-z)$. -/
@[expose] public def state : ℕ → ℤ × ℤ × ℤ
  | 0 => (5, 5, 2)
  | n + 1 => let x := state n; (x.2.1, x.2.2, x.1 - x.2.2)

/-- The first entry after $i$ updates of the recurrence `state`. -/
@[expose] public def value (i : ℕ) := (state i).1

/-- The backward Perrin recurrence $f(i+3)=f(i)-f(i+2)$ on an integer sequence indexed by the
naturals. -/
@[expose] public def Rec (f : ℕ → ℤ) : Prop := ∀ i, f (i + 3) = f i - f (i + 2)

/-- The integer linear combination $10f(i)+13f(i+1)+8f(i+2)$ for a sequence on the naturals. -/
@[expose] public def jump (f : ℕ → ℤ) (i : ℕ) : ℤ := 10 * f i + 13 * f (i + 1) + 8 * f (i + 2)

/-- The indices $a,b$ are at most 35, their values satisfy $V(a)=eV(b)^2$, and either
$2(JV(a)-eV(b)JV(b))$ is nonzero modulo 25 or $a=b$, $eV(b)=1$, and $J^2V(a)-e(JV(b))^2$ is
nonzero modulo 25, where $V$ is `value` and $J$ is `jump`. -/
public abbrev Good (a b : ℕ) (e : ℤ) : Prop :=
  a ≤ 35 ∧ b ≤ 35 ∧ value a = e * value b ^ 2 ∧
  ((2 * (jump value a - e * value b * jump value b)) % 25 ≠ 0 ∨
    (a = b ∧ e * value b = 1 ∧ (jump (jump value) a - e * jump value b ^ 2) % 25 ≠ 0))

private theorem value_rec : Rec value := fun _ => rfl

/-- For natural $n$, `value` at $n+6$ gives the Perrin term at index $-n$. -/
public theorem value_eq (n : ℕ) : value (n + 6) = perrinNeg n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [show k + 3 + 6 = k + 6 + 3 by omega, value_rec _, perrinNeg.eq_4,
        show k + 6 + 2 = k + 2 + 6 by omega, ih k (by omega), ih (k + 2) (by omega)]

/-- If the first three entries of `value` agree modulo $g$ with their translates by $p$, then
every entry agrees modulo $g$ with its translate by $p$. -/
public theorem period (p : ℕ) (g : ℤ) (h : ∀ i : Fin 3, value (i + p) ≡ value i [ZMOD g])
    (n : ℕ) : value (n + p) ≡ value n [ZMOD g] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h 0
    | 1 => exact h 1
    | 2 => exact h 2
    | k + 3 =>
      rw [show k + 3 + p = k + p + 3 by omega, value_rec _, value_rec k,
        show k + p + 2 = k + 2 + p by omega]
      exact (ih k (by omega)).sub (ih (k + 2) (by omega))

/-- If the first three entries of `value` agree modulo $g$ with their translates by a positive
$p$, reducing any natural index modulo $p$ preserves its value modulo $g$. -/
public theorem reduce (p : ℕ) (g : ℤ) (hp : 0 < p)
    (h : ∀ i : Fin 3, value (i + p) ≡ value i [ZMOD g]) (n : ℕ) :
    value (n % p) ≡ value n [ZMOD g] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · rw [Nat.mod_eq_of_lt hn]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + p := ⟨n - p, by omega⟩
    rw [Nat.add_mod_right]
    exact (ih k (by omega)).trans (period p g h k).symm

/-- The test for $V(a) \equiv eV(b)^2 \pmod g$, where $V$ is `value`. -/
@[expose] public def test (a b : ℕ) (e g : ℤ) := value a % g == e * value b ^ 2 % g

private def last (a b : ℕ) (e : ℤ) :=
  !test a b e 274603492609600 || decide (Good a b e)

private def allPairs (f : ℕ → ℕ → Bool) (k : ℕ) :=
  (List.range k).all fun a => (List.range k).all fun b => f a b

private def middle (a b : ℕ) (e : ℤ) :=
  !test a b e 1925 || allPairs (fun i j => last (a + 240 * i) (b + 240 * j) e) 14

private def firstTest (a b : ℕ) (e : ℤ) :=
  !test a b e 35 || allPairs (fun i j => middle (a + 48 * i) (b + 48 * j) e) 5

private theorem sieve_check (e : ℤ) (he : e = 1 ∨ e = -1) :
    allPairs (fun a b => firstTest a b e) 48 = true := by
  have both : (allPairs (fun i j => firstTest i j 1) 48 &&
      allPairs (fun i j => firstTest i j (-1)) 48) = true := by decide +kernel
  rw [Bool.and_eq_true] at both
  exact he.elim (fun h => h.symm ▸ both.1) (fun h => h.symm ▸ both.2)

private theorem pair {f : ℕ → ℕ → Bool} {k : ℕ} (h : allPairs f k = true) (a b : ℕ)
    (ha : a < k) (hb : b < k) : f a b = true := by
  simp only [allPairs, List.all_eq_true, List.mem_range] at h
  exact h a ha b hb

private theorem test_true {a b : ℕ} {e : ℤ} (h : value a = e * value b ^ 2)
    (p : ℕ) (g : ℤ) (hp : 0 < p) (h0 : ∀ i : Fin 3, value (i + p) ≡ value i [ZMOD g]) :
    test (a % p) (b % p) e g = true := by
  rw [test, beq_iff_eq]
  exact (reduce p g hp h0 a).trans ((congrArg (fun z => z % g) h).trans
    (((reduce p g hp h0 b).pow 2).mul_left e).symm)

/-- For $e=1$ or $-1$, if the signed square tests modulo 35, 1925, and 274603492609600
hold at the indices reduced modulo 48, 240, and 3360 respectively, the residues modulo
3360 satisfy `Good`. -/
public theorem sieve_of_tests {a b : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (h₁ : test (a % 48) (b % 48) e 35 = true)
    (h₂ : test (a % 240) (b % 240) e 1925 = true)
    (h₃ : test (a % 3360) (b % 3360) e 274603492609600 = true) :
    Good (a % 3360) (b % 3360) e := by
  have h1 := pair (sieve_check e he) (a % 48) (b % 48) (by omega) (by omega)
  rw [firstTest, h₁, Bool.not_true, Bool.false_or] at h1
  have h2 := pair h1 (a % 240 / 48) (b % 240 / 48) (by omega) (by omega)
  rw [show a % 48 + 48 * (a % 240 / 48) = a % 240 by omega,
    show b % 48 + 48 * (b % 240 / 48) = b % 240 by omega, middle,
    h₂, Bool.not_true, Bool.false_or] at h2
  have h3 := pair h2 (a % 3360 / 240) (b % 3360 / 240) (by omega) (by omega)
  rw [show a % 240 + 240 * (a % 3360 / 240) = a % 3360 by omega,
    show b % 240 + 240 * (b % 3360 / 240) = b % 3360 by omega, last,
    h₃, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h3
  exact h3

private theorem sieve {a b : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (h : value a = e * value b ^ 2) : Good (a % 3360) (b % 3360) e :=
  sieve_of_tests he
    (test_true h 48 35 (by decide) (by decide +kernel))
    (test_true h 240 1925 (by decide) (by decide +kernel))
    (test_true h 3360 274603492609600 (by decide) (by decide +kernel))

private def coeff : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => let x := coeff n; (x.2.2, x.1, x.2.1 - x.2.2)

private theorem linear {f : ℕ → ℤ} (hf : Rec f) (i n : ℕ) :
    f (i + n) = (coeff n).1 * f i + (coeff n).2.1 * f (i + 1) + (coeff n).2.2 * f (i + 2) := by
  induction n generalizing i with
  | zero => simp [coeff]
  | succ n ih =>
    rw [show i + n.succ = i + 1 + n by omega, ih, show i + 1 + 2 = i + 3 by omega, hf]
    simp only [coeff]
    ring

/-- For every integer sequence $f$ satisfying `Rec` there is a sequence $g$ satisfying `Rec` with
$f(i+p)=f(i)+d g(i)$ and $g(i)\equiv u\,(\mathrm{jump}\ f)(i)\pmod{25}$ at every natural index. -/
@[expose] public def Motion (p : ℕ) (d u : ℤ) : Prop := ∀ f, Rec f →
  ∃ g, Rec g ∧ ∀ i, f (i + p) = f i + d * g i ∧ g i ≡ u * jump f i [ZMOD 25]

private theorem motion_of {p : ℕ} {d u : ℤ} (hd : d ≠ 0)
    (h : ∀ f, Rec f → ∀ i, ∃ z : ℤ, f (i + p) = f i + d * z ∧ z ≡ u * jump f i [ZMOD 25]) :
    Motion p d u := by
  intro f hf
  choose g hg using h f hf
  refine ⟨g, ?_, hg⟩
  intro i
  apply mul_left_cancel₀ hd
  have h0 := (hg i).1
  have h2 := (hg (i + 2)).1
  have h3 := (hg (i + 3)).1
  rw [show i + 3 + p = i + p + 3 by omega, hf, hf i, show i + p + 2 = i + 2 + p by omega] at h3
  linear_combination h0 - h2 - h3

private theorem motion_one : Motion 1680 25 1 := by
  apply motion_of (by decide)
  intro f hf i
  have hc : ((coeff 1680).1 - 1) % 625 = 250 ∧ (coeff 1680).2.1 % 625 = 325 ∧
      (coeff 1680).2.2 % 625 = 200 := by decide +kernel
  obtain ⟨c₀, h₀⟩ := Int.modEq_iff_dvd.mp
    (show (250 : ℤ) ≡ (coeff 1680).1 - 1 [ZMOD 625] from hc.1.symm)
  obtain ⟨c₁, h₁⟩ := Int.modEq_iff_dvd.mp
    (show (325 : ℤ) ≡ (coeff 1680).2.1 [ZMOD 625] from hc.2.1.symm)
  obtain ⟨c₂, h₂⟩ := Int.modEq_iff_dvd.mp
    (show (200 : ℤ) ≡ (coeff 1680).2.2 [ZMOD 625] from hc.2.2.symm)
  refine ⟨jump f i + 25 * (c₀ * f i + c₁ * f (i + 1) + c₂ * f (i + 2)), ?_, ?_⟩
  · rw [linear hf i 1680, jump]
    linear_combination f i * h₀ + f (i + 1) * h₁ + f (i + 2) * h₂
  · rw [one_mul, Int.ModEq, Int.add_mul_emod_self_left]

private theorem motion_mult (t : ℕ) : Motion (1680 * t) 25 t := by
  induction t with
  | zero =>
    intro f _
    exact ⟨fun _ => 0, by intro i; simp, by intro i; simp⟩
  | succ t ih =>
    apply motion_of (by decide)
    intro f hf i
    obtain ⟨g, hg, hg'⟩ := ih f hf
    obtain ⟨b, _, hb⟩ := motion_one f hf
    obtain ⟨c, _, hc⟩ := motion_one g hg
    refine ⟨b i + g i + 25 * c i, ?_, ?_⟩
    · rw [show i + 1680 * t.succ = i + 1680 + 1680 * t by omega, (hg' _).1, (hb i).1,
        (hc i).1]
      ring
    · rw [Nat.cast_succ, add_mul, add_comm ((t : ℤ) * _), Int.ModEq, Int.add_mul_emod_self_left]
      exact (hb i).2.add (hg' i).2

private theorem motion_five {p : ℕ} {d u : ℤ} (hd : d ≠ 0) (hd' : 25 ∣ d)
    (h : Motion p d u) : Motion (5 * p) (5 * d) u := by
  apply motion_of (mul_ne_zero (by decide) hd)
  intro f hf i
  obtain ⟨g, hg, hg'⟩ := h f hf
  obtain ⟨b, hb, hb'⟩ := h g hg
  obtain ⟨c, _, hc⟩ := h b hb
  obtain ⟨k, rfl⟩ := hd'
  let z := 2 * k * b i + 5 * k ^ 2 * (6 * c i + 3 * c (i + p) + c (i + p + p))
  refine ⟨g i + 25 * z, ?_, ?_⟩
  · rw [show i + 5 * p = i + p + p + p + p + p by omega, (hg' _).1, (hg' _).1, (hg' _).1,
      (hg' _).1, (hg' _).1, (hb' (i + p + p + p)).1, (hb' (i + p + p)).1, (hb' (i + p)).1,
      (hb' i).1, (hc (i + p + p)).1, (hc (i + p)).1, (hc i).1]
    unfold z
    ring
  · rw [Int.ModEq, Int.add_mul_emod_self_left]
    exact (hg' i).2

/-- For every positive natural $t$, the shift by $1680t$ satisfies `Motion` for some nonzero step
divisible by 25 and a multiplier coprime to 25. -/
public theorem lift_jump {t : ℕ} (ht : 0 < t) :
    ∃ d u : ℤ, d ≠ 0 ∧ 25 ∣ d ∧ IsCoprime u 25 ∧ Motion (1680 * t) d u := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h5 : 5 ∣ t
    · obtain ⟨s, rfl⟩ := h5
      obtain ⟨d, u, hd, hd', hu, h⟩ := ih s (by omega) (by omega)
      rw [show 1680 * (5 * s) = 5 * (1680 * s) by ring]
      exact ⟨5 * d, u, mul_ne_zero (by decide) hd, dvd_mul_of_dvd_right hd' _, hu,
        motion_five hd hd' h⟩
    · have hcop := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm.pow_right 2
      exact ⟨25, t, by decide, dvd_refl _, hcop.isCoprime, motion_mult t⟩

private theorem unique {a b t : ℕ} {e : ℤ} (hg : Good a b e)
    (h : value (a + 1680 * t + 1680 * t) = e * value (b + 1680 * t) ^ 2) : t = 0 := by
  by_contra ht
  obtain ⟨d, u, hd, hd', hu, hmove⟩ := lift_jump (Nat.pos_of_ne_zero ht)
  obtain ⟨g, hgr, hg'⟩ := hmove value value_rec
  obtain ⟨c, _, hc⟩ := hmove g hgr
  rw [(hg' (a + 1680 * t)).1, (hg' a).1, (hc a).1, (hg' b).1, hg.2.2.1] at h
  have heq : 2 * (g a - e * value b * g b) + d * (c a - e * g b ^ 2) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination h
  rcases hg.2.2.2 with h1 | ⟨rfl, he, h2⟩
  · apply h1
    apply Int.dvd_iff_emod_eq_zero.mp
    apply hu.symm.dvd_of_dvd_mul_left
    apply Int.modEq_zero_iff_dvd.mp
    rw [show u * (2 * (jump value a - e * value b * jump value b)) =
      2 * (u * jump value a - e * value b * (u * jump value b)) by ring]
    refine (((hg' a).2.sub ((hg' b).2.mul_left (e * value b))).mul_left 2).symm.trans ?_
    rw [eq_neg_of_add_eq_zero_left heq, Int.modEq_zero_iff_dvd, dvd_neg]
    exact dvd_mul_of_dvd_left hd' _
  · rw [he, one_mul, sub_self, mul_zero, zero_add] at heq
    have h0 := (mul_eq_zero.mp heq).resolve_left hd
    have hJ : jump g a ≡ u * jump (jump value) a [ZMOD 25] := by
      rw [jump, jump, mul_add, mul_add, mul_left_comm u 10, mul_left_comm u 13,
        mul_left_comm u 8]
      exact (((hg' a).2.mul_left 10).add ((hg' (a + 1)).2.mul_left 13)).add
        ((hg' (a + 2)).2.mul_left 8)
    have hmod := ((hc a).2.trans (hJ.mul_left u)).sub (((hg' a).2.pow 2).mul_left e)
    rw [h0, show u * (u * jump (jump value) a) - e * (u * jump value a) ^ 2 =
      u ^ 2 * (jump (jump value) a - e * jump value a ^ 2) by ring] at hmod
    exact h2 (Int.dvd_iff_emod_eq_zero.mp
      (hu.pow_left.symm.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hmod.symm)))

private theorem short_gap {n m : ℕ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (h : perrinNeg n = e * perrinNeg m ^ 2) (hl : n ≤ 2 * m + 3279) (hr : 2 * m ≤ n + 3279) :
    n ≤ 29 ∧ m ≤ 29 := by
  rw [← value_eq, ← value_eq] at h
  have hg := sieve he h
  have ha := hg.1
  have hb := hg.2.1
  have ht := unique (t := 2 * ((m + 6) / 3360)) hg (by
    rw [show (n + 6) % 3360 + 1680 * (2 * ((m + 6) / 3360)) +
        1680 * (2 * ((m + 6) / 3360)) = n + 6 by omega,
      show (m + 6) % 3360 + 1680 * (2 * ((m + 6) / 3360)) = m + 6 by omega]
    exact h)
  omega

private theorem small_of_short_gap {n m : ℕ}
    (h : perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2))
    (hl : n ≤ 2 * m + 3279) (hr : 2 * m ≤ n + 3279) : n ≤ 29 ∧ m ≤ 29 := by
  rcases h with h | h
  · exact short_gap (Or.inl rfl) (by rwa [one_mul]) hl hr
  · exact short_gap (Or.inr rfl) (by rwa [neg_one_mul]) hl hr

end MetaMathlibExt.PerrinNegSq

namespace MetaMathlibExt

open PerrinNegSq

private theorem small_of_coarse_bound {n m : ℕ} (hn : n ≤ 10 ^ 97) (hm : m ≤ 10 ^ 97)
    (h : perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2)) :
    n ≤ 29 ∧ m ≤ 29 := by
  apply small_of_short_gap h
  · by_cases hgt : 2 * m < n
    · have := round1_pos hgt (abs_eq_sq_of_sol h) hn
      omega
    omega
  · by_cases hlt : n < 2 * m
    · have := round1_neg hlt (abs_eq_sq_of_sol h) hm
      omega
    omega

private theorem box : ∀ n m : Fin 30,
    (perrinNeg n = perrinNeg m ^ 2 ∨ perrinNeg n = -(perrinNeg m ^ 2)) →
    ((n.val = 1 ∨ n.val = 2 ∨ n.val = 7 ∨ n.val = 11 ∨ n.val = 29) ∧
      (m.val = 1 ∨ m.val = 2 ∨ m.val = 7 ∨ m.val = 11 ∨ m.val = 29)) ∨
      (n.val = 5 ∧ m.val = 3 ∨ n.val = 5 ∧ m.val = 6 ∨ n.val = 5 ∧ m.val = 20 ∨
        n.val = 18 ∧ m.val = 8 ∨ n.val = 18 ∧ m.val = 16) := by
  simp_rw [← abs_eq_abs]
  decide +kernel

/-- **Negative-index Perrin numbers equal to plus or minus a negative-index Perrin square.** Let
$R_{-k}$ denote the Perrin sequence extended to negative indices. The pairs of positive integers
$(n, m)$ with $R_{-n} = R_{-m}^2$ or $R_{-n} = -R_{-m}^2$ are exactly the pairs with
$n, m \in \{1, 2, 7, 11, 29\}$, together with $(5, 3)$, $(5, 6)$, $(5, 20)$, $(18, 8)$ and
$(18, 16)$.

Here $R_{-m} = \pm 1$ for $m \in \{1, 2, 7, 11, 29\}$, while
$R_{-5} = 4 = R_{-3}^2 = R_{-6}^2 = R_{-20}^2$ and $R_{-18} = 25 = R_{-8}^2 = R_{-16}^2$.

Source: Karen J. Sacanamboy, Eric F. Bravo, and Jhon J. Bravo, *Perrin Squares
Which Are Again Perrin*, INTEGERS 25 (2025), Article A70, Theorem 4
(`integers-2025-A70-thm-4`). -/
public theorem perrinNeg_eq_pm_perrinNeg_sq :
    {nm : ℕ × ℕ | 0 < nm.1 ∧ 0 < nm.2 ∧
      (perrinNeg nm.1 = perrinNeg nm.2 ^ 2 ∨ perrinNeg nm.1 = -(perrinNeg nm.2 ^ 2))} =
      ({1, 2, 7, 11, 29} : Set ℕ) ×ˢ ({1, 2, 7, 11, 29} : Set ℕ) ∪
        {(5, 3), (5, 6), (5, 20), (18, 8), (18, 16)} := by
  ext ⟨n, m⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, h⟩
    obtain ⟨hn, hm⟩ := coarse_bound perrin_separation h
    obtain ⟨hN, hM⟩ := small_of_coarse_bound hn hm h
    exact box ⟨n, by omega⟩ ⟨m, by omega⟩ h
  · rintro (⟨hn, hm⟩ | h)
    · rcases hn with rfl | rfl | rfl | rfl | rfl <;>
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end MetaMathlibExt
