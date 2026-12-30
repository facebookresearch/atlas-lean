/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# The 2-dissection of `f_3 / f_1^3`

Evaluating Ramanujan's theta product identity at the parameters `(q, q)` and
`(-ωq, -ω²q)`, where `ω` is a primitive cube root of unity, gives the 2-dissection
`f3_div_f1_cube_two_dissection`. The proof writes `f(q, q)`, `f(-ωq, -ω²q)`,
`f(-ω²q², -ωq²)` and `f(-ωq², -ω²q²)` as quotients of Euler products by the Jacobi
triple product. It shows that the product `f(-ω, -ω²q⁴) * f(-ω², -ωq⁴)` equals
`3 * f_12^2`, where the `3` comes from the `n = 0` factor `(1 - ω)(1 - ω²)`. The
identity is then moved from the punctured open unit disk to integer power series.

Statements from Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of
Kathiravan, Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of
Integer Sequences 28 (2025), Article 25.6.1.
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct

open QPochhammer

namespace f3_div_f1_cube_two_dissection

local notation "P" => qPochhammerInfRaw

open f1_mul_f3_two_dissection (norm_pow_lt_one)

/-- A primitive cube root of unity. -/
private noncomputable def omega : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

private lemma omega_sq : omega ^ 2 + omega + 1 = 0 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : (omega ^ 2 + omega + 1).re = (0 : ℂ).re := by
    simp [omega, pow_two, Complex.add_re, Complex.mul_re]
    nlinarith [h3]
  have him : (omega ^ 2 + omega + 1).im = (0 : ℂ).im := by
    simp [omega, pow_two, Complex.add_im, Complex.mul_im]
    ring
  exact Complex.ext_iff.mpr ⟨hre, him⟩

private lemma omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_sq

/-- For `r = a * b` with `‖r‖ < 1`, the theta function `f(a, b)` is `(r; r)∞ (-a; r)∞ (-b; r)∞`. -/
private lemma theta_eval {a b r : ℂ} (hab : a * b = r) (hr : ‖r‖ < 1) :
    ramanujanThetaRaw a b = eulerFunction r * P (-a) r * P (-b) r := by
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (hab ▸ hr), hab, qPochhammerInfRaw_eq_eulerFunction hr]

/-- For `y = x ^ 2` with `‖x‖ < 1`, the Euler product at `x` is `(x; y)∞` times that at `y`. -/
private lemma euler_split {x y : ℂ} (hy : x ^ 2 = y) (hx : ‖x‖ < 1) :
    eulerFunction x = P x y * eulerFunction y := by
  subst hy
  rw [← qPochhammerInfRaw_eq_eulerFunction hx,
    ← qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hx two_ne_zero)]
  simpa [Fin.prod_univ_two, ← pow_two] using qPochhammerInfRaw_split x x hx 2

/-- For `y = x ^ 3` and `s = r ^ 3` with `‖r‖ < 1`, the product of `(ωx; r)∞`, `(ω²x; r)∞` and
`(x; r)∞` is `(y; s)∞`, where `ω` is the cube root of unity `omega`. -/
private lemma cube_prod {x y r s : ℂ} (hy : x ^ 3 = y) (hs : r ^ 3 = s) (hr : ‖r‖ < 1) :
    P (omega * x) r * P (omega ^ 2 * x) r * P x r = P y s := by
  subst hy hs
  refine ((((hasProd_qPochhammerInf (omega * x) r hr).mul
    (hasProd_qPochhammerInf (omega ^ 2 * x) r hr)).mul
    (hasProd_qPochhammerInf x r hr)).congr_fun fun n => ?_).unique
    (hasProd_qPochhammerInf (x ^ 3) (r ^ 3) (norm_pow_lt_one hr three_ne_zero))
  linear_combination x * r ^ n * (1 - x * r ^ n) * omega_sq
    - (x * r ^ n) ^ 2 * (1 - x * r ^ n) * omega_cube

/-- For `‖r‖ < 1`, the `n = 0` factor of `(a; r)∞` is `1 - a`, and the others form `(ar; r)∞`. -/
private lemma peel {a r : ℂ} (hr : ‖r‖ < 1) : P a r = (1 - a) * P (a * r) r := by
  simpa [qPochhammerInf] using (hasProd_qPochhammerInf a r hr).unique
    (HasProd.zero_mul (f := fun n : ℕ => 1 - a * r ^ n)
      ((hasProd_qPochhammerInf (a * r) r hr).congr_fun fun n => by ring))

private lemma key_T1a {q : ℂ} (h : ‖q‖ < 1) :
    P (-q) (q ^ 2) * P q (q ^ 2) = P (q ^ 2) (q ^ 4) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  refine (((hasProd_qPochhammerInf (-q) (q ^ 2) h2).mul
    (hasProd_qPochhammerInf q (q ^ 2) h2)).congr_fun fun n => ?_).unique
    (hasProd_qPochhammerInf (q ^ 2) (q ^ 4) h4)
  ring

private lemma prod_T1 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q * eulerFunction q ^ 2 * eulerFunction (q ^ 4) ^ 2
      = eulerFunction (q ^ 2) ^ 5 := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  rw [theta_eval (pow_two q).symm h2, euler_split rfl h,
    euler_split (y := q ^ 4) (by ring) h2]
  linear_combination (P (q ^ 2) (q ^ 4)) ^ 3 * eulerFunction (q ^ 4) ^ 5 *
    (P (-q) (q ^ 2) * P q (q ^ 2) + P (q ^ 2) (q ^ 4)) * key_T1a h

private lemma prod_T2 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q) * eulerFunction q
        * eulerFunction (q ^ 6)
      = eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) := by
  have h2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one h two_ne_zero
  rw [theta_eval (r := q ^ 2) (by linear_combination q ^ 2 * omega_cube) h2, euler_split rfl h,
    euler_split (y := q ^ 6) (by ring) (norm_pow_lt_one h three_ne_zero)]
  simp only [neg_mul, neg_neg]
  linear_combination eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 6)
    * cube_prod (x := q) (s := q ^ 6) rfl (by ring) h2

private lemma prod_T3 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega ^ 2 * q ^ 2) (-omega * q ^ 2)
        * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      = eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6) := by
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  rw [theta_eval (r := q ^ 4) (by linear_combination q ^ 4 * omega_cube) h4,
    euler_split (y := q ^ 4) (by ring) (norm_pow_lt_one h two_ne_zero),
    euler_split (y := q ^ 12) (by ring) (norm_pow_lt_one h (n := 6) (by decide))]
  simp only [neg_mul, neg_neg]
  linear_combination eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 12)
    * cube_prod (x := q ^ 2) (y := q ^ 6) (s := q ^ 12) (by ring) (by ring) h4

private lemma prod_AB {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega) (-omega ^ 2 * q ^ 4)
        * ramanujanThetaRaw (-omega ^ 2) (-omega * q ^ 4)
      = 3 * eulerFunction (q ^ 12) ^ 2 := by
  have h4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one h (by decide)
  have hV := cube_prod (x := q ^ 4) (y := q ^ 12) (s := q ^ 12) (by ring) (by ring) h4
  rw [qPochhammerInfRaw_eq_eulerFunction h4,
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one h (by decide))] at hV
  rw [theta_eval (r := q ^ 4) (by linear_combination q ^ 4 * omega_cube) h4,
    theta_eval (r := q ^ 4) (by linear_combination q ^ 4 * omega_cube) h4]
  simp only [neg_mul, neg_neg]
  rw [peel (a := omega) h4, peel (a := omega ^ 2) h4, ← hV]
  linear_combination (eulerFunction (q ^ 4) * P (omega * q ^ 4) (q ^ 4)
    * P (omega ^ 2 * q ^ 4) (q ^ 4)) ^ 2 * (omega_cube - omega_sq)

private lemma theta_mul {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q q * ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q)
      = ramanujanThetaRaw (-omega ^ 2 * q ^ 2) (-omega * q ^ 2)
          * ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)
        + q * ramanujanThetaRaw (-omega) (-omega ^ 2 * q ^ 4)
          * ramanujanThetaRaw (-omega ^ 2) (-omega * q ^ 4) := by
  have hab : ‖q * q‖ < 1 := by
    rw [show q * q = q ^ 2 by ring]
    exact norm_pow_lt_one h two_ne_zero
  have hmeq : q * q = (-omega * q) * (-omega ^ 2 * q) := by
    linear_combination -(q ^ 2) * omega_cube
  have hmul := ramanujanTheta_mul_of_mul_eq (a := q) (b := q) (c := -omega * q)
    (d := -omega ^ 2 * q) hq hab hmeq
  have e1 : q * (-omega ^ 2 * q) = -omega ^ 2 * q ^ 2 := by ring
  have e2 : q * (-omega * q) = -omega * q ^ 2 := by ring
  have e3 : (-omega * q) / q = -omega := by field_simp
  have e4 : (-omega ^ 2 * q) / q = -omega ^ 2 := by field_simp
  have e5 : q ^ 2 * q * (-omega ^ 2 * q) = -omega ^ 2 * q ^ 4 := by ring
  have e6 : q ^ 2 * q * (-omega * q) = -omega * q ^ 4 := by ring
  rw [e1, e2, e3, e4, e5, e6] at hmul
  exact hmul

private lemma prod_T4 {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)
        * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      = eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6) := by
  rw [ramanujanThetaRaw_symm]
  exact prod_T3 h

private lemma analytic_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    eulerFunction (q ^ 3) * eulerFunction (q ^ 2) ^ 9 * eulerFunction (q ^ 12) ^ 2
      = eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 6 * eulerFunction (q ^ 6) ^ 3
        + 3 * q * eulerFunction q ^ 3 * eulerFunction (q ^ 2) ^ 2
          * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
          * eulerFunction (q ^ 12) ^ 4 := by
  have hR := theta_mul hq h
  have h1 := prod_T1 h
  have h2 := prod_T2 h
  have h3 := prod_T3 h
  have h4 := prod_T4 h
  have h5 := prod_AB h
  linear_combination (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2
      * eulerFunction (q ^ 6) * eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 12) ^ 2) * hR
    + (-(eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 2) ^ 2
      * eulerFunction (q ^ 12) ^ 2
      * ramanujanThetaRaw (-omega * q) (-omega ^ 2 * q))) * h1
    + (-(eulerFunction (q ^ 2) ^ 7 * eulerFunction (q ^ 12) ^ 2)) * h2
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
      * eulerFunction (q ^ 2) * eulerFunction (q ^ 12)
      * ramanujanThetaRaw (-omega * q ^ 2) (-omega ^ 2 * q ^ 2)) * h3
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 4 * eulerFunction (q ^ 6) ^ 2) * h4
    + (eulerFunction q ^ 3 * eulerFunction (q ^ 4) ^ 2 * eulerFunction (q ^ 6)
      * eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 12) ^ 2 * q) * h5

end f3_div_f1_cube_two_dissection

/-- **The 2-dissection of $f_3/f_1^3$.** Write $f_k = (q^k; q^k)_\infty$ for the Euler products. In
the ring of integer power series in $q$,
$$
f_3 f_2^9 f_{12}^2 = f_1^3 f_4^6 f_6^3 + 3q f_1^3 f_2^2 f_4^2 f_6 f_{12}^4.
$$
Since each $f_k$ with $k \ge 1$ has constant term $1$ and is therefore invertible, this is the
identity $f_3 / f_1^3 = f_4^6 f_6^3 / (f_2^9 f_{12}^2) + 3q f_4^2 f_6 f_{12}^2 / f_2^7$ with both
sides multiplied by $f_1^3 f_2^9 f_{12}^2$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 8 (`jis-2025-25.6.1-lem-8`). -/
public theorem f3_div_f1_cube_two_dissection :
    𝔣 3 * 𝔣 2 ^ 9 * 𝔣 12 ^ 2 =
      𝔣 1 ^ 3 * 𝔣 4 ^ 6 * 𝔣 6 ^ 3 + 3 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4 := by
  have h1 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 2 two_ne_zero
  have h3 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 3 (by decide)
  have h4 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 4 (by decide)
  have h6 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 6 (by decide)
  have h12 := one_div_f1_pow_four_eight_twelve_two_dissection.represents_euler 12 (by decide)
  have hc : one_div_f1_pow_four_eight_twelve_two_dissection.Represents 3 (fun _ ↦ 3) := by
    simpa using one_div_f1_pow_four_eight_twelve_two_dissection.represents_const 3
  have hlhs := ((h3.mul (h2.pow 9)).mul (h12.pow 2))
  have hrhs1 := (((h1.pow 3).mul (h4.pow 6)).mul (h6.pow 3))
  have hrhs2 := ((((((hc.mul one_div_f1_pow_four_eight_twelve_two_dissection.represents_X).mul
    (h1.pow 3)).mul (h2.pow 2)).mul (h4.pow 2)).mul h6).mul (h12.pow 4))
  exact hlhs.eq_of_eval (hrhs1.add hrhs2) fun q hq h =>
    f3_div_f1_cube_two_dissection.analytic_dissection hq h

end MetaMathlibExt
