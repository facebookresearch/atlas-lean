/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Expand
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import all MathlibExt.Combinatorics.Enumerative.Partition.LevelFiveEulerDissection
import all MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence
import MathlibExt.NumberTheory.RamanujanFiveDissection
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Golden-ratio relation for the Rogers–Ramanujan continued fraction

`MetaMathlibExt.rogersRamanujanContFracReal` is the real Rogers–Ramanujan continued fraction, and
`MetaMathlibExt.rogersRamanujan_golden_ratio_theta_relation` relates two of its values to the
triangular theta series.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The real Rogers–Ramanujan continued fraction.** For a real number $x$,
$$
R(x) = x^{1/5} \prod_{n \ge 0}
\frac{(1 - x^{5n+1})(1 - x^{5n+4})}{(1 - x^{5n+2})(1 - x^{5n+3})},
$$
where $x^{1/5}$ is the real power function (the nonnegative fifth root for $x \ge 0$, and
$|x|^{1/5} \cos(\pi/5)$ for $x < 0$), a factor whose denominator is $0$ is read as $0$, and the
infinite product is taken to be $1$ when it does not converge unconditionally. For $0 \le x < 1$
this is the product formula
$R(x) = x^{1/5} (x; x^5)_\infty (x^4; x^5)_\infty / ((x^2; x^5)_\infty (x^3; x^5)_\infty)$ of the
Rogers–Ramanujan continued fraction, where $(c; q)_\infty = \prod_{m \ge 0} (1 - c q^m)$.

Source: S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43,
Section 1 (the Rogers-Ramanujan continued fraction formula). -/
public noncomputable def rogersRamanujanContFracReal (x : ℝ) : ℝ :=
  x ^ (1 / 5 : ℝ) * ∏' n : ℕ, ((1 - x ^ (5 * n + 1)) * (1 - x ^ (5 * n + 4)) /
    ((1 - x ^ (5 * n + 2)) * (1 - x ^ (5 * n + 3))))

/-- **The Rogers–Ramanujan continued fraction vanishes at zero.** The real Rogers–Ramanujan
continued fraction $R$ satisfies $R(0) = 0$.

Source: S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43,
Section 1 (the Rogers-Ramanujan continued fraction formula). -/
public theorem rogersRamanujanContFracReal_zero : rogersRamanujanContFracReal 0 = 0 := by
  simp [rogersRamanujanContFracReal]

section Helpers

open QPochhammer

private noncomputable def residueProd (x : ℝ) (d k : ℕ) : ℝ :=
  ∏' n : ℕ, (1 - x ^ (d * n + k))

private lemma residue_hasProd {x : ℝ} (hx : 0 < x) (h : x < 1) {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) :
    HasProd (fun n : ℕ => 1 - x ^ (d * n + k)) (residueProd x d k) ∧
      Summable (fun n : ℕ => ‖-(x ^ (d * n + k))‖) := by
  have hs := (summable_geometric_of_lt_one (pow_pos hx d).le
    (pow_lt_one₀ hx.le h hd)).mul_right (x ^ k)
  have hn : Summable (fun n : ℕ => ‖-(x ^ (d * n + k))‖) := by
    simpa only [norm_neg, pow_add, pow_mul] using hs.norm
  refine ⟨?_, hn⟩
  simpa only [residueProd, sub_eq_add_neg] using (multipliable_one_add_of_summable hn).hasProd

private lemma residue_pos {x : ℝ} (hx : 0 < x) (h : x < 1) {d k : ℕ} (hd : d ≠ 0)
    (hk : k ≠ 0) : 0 < residueProd x d k := by
  obtain ⟨hp, hs⟩ := residue_hasProd hx h hd k
  have hf (n : ℕ) : 0 < 1 - x ^ (d * n + k) :=
    sub_pos.mpr (pow_lt_one₀ hx.le h (by omega))
  refine lt_of_le_of_ne (ge_of_tendsto hp (Filter.Eventually.of_forall fun s =>
    Finset.prod_nonneg fun n _ => (hf n).le)) (Ne.symm ?_)
  simpa only [residueProd, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(x ^ (d * n + k)))
      (fun n => by simpa only [sub_eq_add_neg] using (hf n).ne') hs

private lemma residue_complex {x : ℝ} (hx : 0 < x) (h : x < 1) {d : ℕ} (hd : d ≠ 0)
    (k : ℕ) : qPochhammerInfRaw ((x : ℂ) ^ k) ((x : ℂ) ^ d) = ↑(residueProd x d k) := by
  have hp := (residue_hasProd hx h hd k).1
  have hc := hp.map Complex.ofRealHom Complex.continuous_ofReal
  apply HasProd.tprod_eq
  apply hc.congr_fun
  intro n
  simp [pow_add, pow_mul, mul_comm]

private lemma fraction_product {x : ℝ} (hx : 0 < x) (h : x < 1) :
    rogersRamanujanContFracReal x = x ^ (1 / 5 : ℝ) *
      (residueProd x 5 1 * residueProd x 5 4 / (residueProd x 5 2 * residueProd x 5 3)) := by
  have hp (k : ℕ) := (residue_hasProd hx h (by decide : 5 ≠ 0) k).1
  have hn := mul_pos (residue_pos hx h (by decide : 5 ≠ 0) (by decide : 2 ≠ 0))
    (residue_pos hx h (by decide : 5 ≠ 0) (by decide : 3 ≠ 0))
  unfold rogersRamanujanContFracReal
  congr 1
  apply HasProd.tprod_eq
  unfold HasProd
  simp only [Finset.prod_div_distrib]
  exact Filter.Tendsto.div ((hp 1).mul (hp 4)) ((hp 2).mul (hp 3)) hn.ne'

private lemma fraction_pos {x : ℝ} (hx : 0 < x) (h : x < 1) :
    0 < rogersRamanujanContFracReal x := by
  rw [fraction_product hx h]
  exact mul_pos (Real.rpow_pos_of_pos hx _)
    (div_pos (mul_pos (residue_pos hx h (by decide) (by decide))
      (residue_pos hx h (by decide) (by decide)))
      (mul_pos (residue_pos hx h (by decide) (by decide))
        (residue_pos hx h (by decide) (by decide))))

private noncomputable def euler (x : ℝ) : ℝ := ∏' n : ℕ, (1 - x ^ (n + 1))

private lemma euler_pos {x : ℝ} (hx : 0 < x) (h : x < 1) : 0 < euler x := by
  simpa only [euler, residueProd, one_mul] using
    residue_pos hx h (by decide : 1 ≠ 0) (by decide : 1 ≠ 0)

private lemma euler_complex {x : ℝ} (hx : 0 < x) (h : x < 1) :
    qPochhammerInfRaw x x = ↑(euler x) := by
  simpa only [pow_one, residueProd, one_mul, euler] using
    residue_complex hx h (by decide : 1 ≠ 0) 1

private lemma theta_complex {x : ℝ} (hx : 0 < x) (h : x < 1) (a b : ℕ) (hab : a + b = 5) :
    ramanujanThetaRaw (-(x : ℂ) ^ a) (-(x : ℂ) ^ b) =
      ↑(euler (x ^ 5) * residueProd x 5 a * residueProd x 5 b) := by
  have hp : -(x : ℂ) ^ a * -((x : ℂ) ^ b) = (x : ℂ) ^ 5 := by
    rw [neg_mul_neg, ← pow_add, hab]
  have h5 := pow_lt_one₀ hx.le h (by decide : 5 ≠ 0)
  have hn : ‖-(x : ℂ) ^ a * -((x : ℂ) ^ b)‖ < 1 := by
    rw [hp, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact h5
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw hn, hp, neg_neg, neg_neg,
    residue_complex hx h (by decide) a, residue_complex hx h (by decide) b,
    ← Complex.ofReal_pow, euler_complex (pow_pos hx 5) h5, Complex.ofReal_mul, Complex.ofReal_mul]

private lemma fifth_root {x : ℝ} (hx : 0 < x) :
    (x ^ 5) ^ (1 / 5 : ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx.le]
  norm_num

private lemma euler_dissection {x : ℝ} (hx : 0 < x) (h : x < 1) :
    let r := rogersRamanujanContFracReal (x ^ 5)
    euler x = euler (x ^ 25) * x * (1 / r - 1 - r) := by
  have hn : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_pos hx] using h
  have hh := qPochhammerInf_five_dissection x hn
  dsimp only at hh
  have h5 := pow_lt_one₀ hx.le h (by decide : 5 ≠ 0)
  have hx5 := pow_pos hx 5
  have h25 := pow_lt_one₀ hx.le h (by decide : 25 ≠ 0)
  rw [euler_complex hx h, ← Complex.ofReal_pow, euler_complex (pow_pos hx 25) h25,
    ← Complex.ofReal_pow] at hh
  have ha := theta_complex hx5 h5 1 4 rfl
  rw [pow_one] at ha
  simp only [ha, theta_complex hx5 h5 2 3 rfl] at hh
  norm_cast at hh
  dsimp only
  rw [hh, fraction_product hx5 h5, fifth_root hx]
  have he := euler_pos (pow_pos hx5 5) (pow_lt_one₀ hx5.le h5 (by decide : 5 ≠ 0))
  rw [← pow_mul] at he
  have hp (k : ℕ) (hk : k ≠ 0) := residue_pos hx5 h5 (by decide : 5 ≠ 0) hk
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  rw [← pow_mul]
  field_simp

open Complex (I)
open ModularForm (eta)

private noncomputable def nome (s : ℝ) := Real.exp (-Real.pi * s)

private lemma nome_pos (s : ℝ) : 0 < nome s := Real.exp_pos _

private lemma nome_lt {s : ℝ} (hs : 0 < s) : nome s < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hs)

private noncomputable def etaAxis (s : ℝ) := ‖eta (s * I / 2)‖

private lemma etaAxis_eq {s : ℝ} (hs : 0 < s) :
    etaAxis s = Real.exp (-Real.pi * s / 24) * euler (nome s) := by
  have hq (d : ℝ) : Function.Periodic.qParam d (s * I / 2) =
      ↑(Real.exp (-Real.pi * s / d)) := by
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    push_cast
    congr 1
    ring_nf
    simp [Complex.I_sq]
  have he := euler_complex (nome_pos s) (nome_lt hs)
  unfold qPochhammerInfRaw at he
  simp_rw [← pow_succ'] at he
  unfold etaAxis
  change ‖Function.Periodic.qParam 24 (s * I / 2) *
    ∏' n : ℕ, (1 - Function.Periodic.qParam 1 (s * I / 2) ^ (n + 1))‖ = _
  simp_rw [hq, div_one]
  unfold nome at *
  rw [he, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (show 0 < euler (Real.exp (-Real.pi * s)) from
      euler_pos (nome_pos s) (nome_lt hs))]

private lemma etaAxis_inv {s : ℝ} (hs : 0 < s) :
    etaAxis (4 / s) = Real.sqrt (s / 2) * etaAxis s := by
  have hw : 0 < ((s : ℂ) * I / 2).im  := by
    simpa using hs
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hw
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have he : (↑(4 / s : ℝ) : ℂ) * I / 2 = -1 / ((s : ℂ) * I / 2) := by
    push_cast
    field_simp
    norm_num [Complex.I_sq, neg_div]
  have hn (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
    have hz : Complex.sqrt z ^ 2 = z := by
      have hz' := Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)
      rw [Nat.cast_ofNat] at hz'
      exact hz'
    conv_rhs => rw [← hz, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  unfold etaAxis
  rw [he, h, norm_mul, norm_inv, norm_mul, hn, hn,
    norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  norm_num

private lemma etaAxis_pos {s : ℝ} (hs : 0 < s) : 0 < etaAxis s := by
  rw [etaAxis_eq hs]
  exact mul_pos (Real.exp_pos _) (euler_pos (nome_pos s) (nome_lt hs))

private lemma nome_pow (s : ℝ) (k : ℕ) : nome s ^ k = nome (k * s) := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma etaAxis_ratio {s : ℝ} (hs : 0 < s) :
    let r := rogersRamanujanContFracReal (nome s ^ 5)
    1 / r - 1 - r = etaAxis s / etaAxis (25 * s) := by
  apply (eq_div_iff (etaAxis_pos (by positivity : 0 < 25 * s)).ne').mpr
  have hd := euler_dissection (nome_pos s) (nome_lt hs)
  dsimp only at hd
  have hp := nome_pow s 25
  norm_num at hp
  rw [etaAxis_eq hs, etaAxis_eq (by positivity : 0 < 25 * s), hd, hp]
  rw [show Real.exp (-Real.pi * (25 * s) / 24) =
      Real.exp (-Real.pi * s / 24) * nome s by
    unfold nome
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

private lemma reciprocal_product {t : ℝ} (ht : 0 < t) :
    let u := rogersRamanujanContFracReal (nome t ^ 5)
    let v := rogersRamanujanContFracReal (Real.exp (-Real.pi / t) ^ (4 / 5 : ℝ))
    (1 / u - 1 - u) * (1 / v - 1 - v) = 5 := by
  have ht' : 0 < 25 * t := by positivity
  have hq : Real.exp (-Real.pi / t) ^ (4 / 5 : ℝ) = nome (4 / (25 * t)) ^ 5 := by
    rw [← Real.exp_mul, nome_pow]
    unfold nome
    congr 1
    push_cast
    ring
  dsimp only
  rw [hq, etaAxis_ratio ht, etaAxis_ratio (by positivity : 0 < 4 / (25 * t)),
    show 25 * (4 / (25 * t)) = 4 / t by ring, etaAxis_inv ht, etaAxis_inv ht',
    show Real.sqrt (25 * t / 2) = 5 * Real.sqrt (t / 2) by
      rw [show 25 * t / 2 = 5 ^ 2 * (t / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
  have ha := etaAxis_pos ht
  have hb := etaAxis_pos ht'
  field_simp

private lemma fraction_lt_one {x : ℝ} (hx : 0 < x) (h : x < 1) :
    rogersRamanujanContFracReal x < 1 := by
  let y := x ^ (1 / 5 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy' : y < 1 := Real.rpow_lt_one hx.le h (by norm_num)
  have he : y ^ 5 = x := by
    unfold y
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hd := euler_dissection hy hy'
  dsimp only at hd
  rw [he] at hd
  have hp := euler_pos hy hy'
  rw [hd] at hp
  have hz := pos_of_mul_pos_right hp
    (mul_pos (euler_pos (pow_pos hy 25) (pow_lt_one₀ hy.le hy' (by decide))) hy).le
  have hr := fraction_pos hx h
  by_contra! hl
  have hb := (div_le_one hr).mpr hl
  linarith

private lemma golden_transform {u v : ℝ} (hu : 0 < u) (hu' : u < 1) (hv : 0 < v)
    (hv' : v < 1) (h : (1 / u - 1 - u) * (1 / v - 1 - v) = 5) :
    let φ := (Real.sqrt 5 + 1) / 2
    v = (1 - φ * u) / (φ + u) := by
  intro φ
  have hf : 1 < φ := by
    unfold φ
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hφ : φ ^ 2 - φ - 1 = 0 := by
    unfold φ
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4
  have hpos : 0 < 1 - u * v + (φ - 1) * (u + v) :=
    add_pos (sub_pos.mpr ((mul_lt_of_lt_one_right hu hv').trans hu'))
      (mul_pos (sub_pos.mpr hf) (add_pos hu hv))
  field_simp at h
  apply (eq_div_iff (by linarith : φ + u ≠ 0)).mpr
  apply mul_right_cancel₀ hpos.ne'
  linear_combination -h + (u + v) ^ 2 * hφ

private lemma fraction_reciprocity {t : ℝ} (ht : 0 < t) :
    let φ := (Real.sqrt 5 + 1) / 2
    let u := rogersRamanujanContFracReal (nome t ^ 5)
    rogersRamanujanContFracReal (Real.exp (-Real.pi / t) ^ (4 / 5 : ℝ)) =
      (1 - φ * u) / (φ + u) := by
  have hq := pow_pos (nome_pos t) 5
  have hq' := pow_lt_one₀ (nome_pos t).le (nome_lt ht) (by decide : 5 ≠ 0)
  have hr := Real.rpow_pos_of_pos (Real.exp_pos (-Real.pi / t)) (4 / 5 : ℝ)
  have hr' := Real.rpow_lt_one (Real.exp_pos (-Real.pi / t)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht))
    (by norm_num : (0 : ℝ) < 4 / 5)
  exact golden_transform (fraction_pos hq hq') (fraction_lt_one hq hq')
    (fraction_pos hr hr') (fraction_lt_one hr hr') (reciprocal_product ht)

local notation "P" => qPochhammerInfRaw

private lemma root_product {z : ℂ} (hz : IsPrimitiveRoot z 5) (x : ℂ) :
    ∏ i ∈ Finset.range 5, (1 - z ^ i * x) = 1 - x ^ 5 := by
  have he := X_pow_sub_C_eq_prod hz (by decide) (rfl : x ^ 5 = _)
  simpa [Polynomial.eval_prod] using (congrArg (Polynomial.eval 1) he).symm

private lemma twist_pow {z : ℂ} (hz : IsPrimitiveRoot z 5) (q : ℂ) (i : ℕ) :
    (z ^ i * q) ^ 5 = q ^ 5 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm i, pow_mul, hz.pow_eq_one, one_pow, one_mul]

private lemma twist_norm {z : ℂ} (hz : IsPrimitiveRoot z 5) {q : ℂ} (h : ‖q‖ < 1) (i : ℕ) :
    ‖z ^ i * q‖ < 1 := by
  rwa [norm_mul, norm_pow, hz.norm'_eq_one (by decide), one_pow, one_mul]

private lemma twist_factor {z : ℂ} (hz : IsPrimitiveRoot z 5) {q : ℂ} (h : ‖q‖ < 1)
    (k : ℕ) (hk : ¬ 5 ∣ k) :
    ∏ i ∈ Finset.range 5, P ((z ^ i * q) ^ k) (q ^ 5) = P ((q ^ 5) ^ k) ((q ^ 5) ^ 5) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have h25 : ‖(q ^ 5) ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h5 (by decide)
  have hp : HasProd (fun n : ℕ => ∏ i ∈ Finset.range 5, (1 - (z ^ i * q) ^ k * (q ^ 5) ^ n))
      (∏ i ∈ Finset.range 5, P ((z ^ i * q) ^ k) (q ^ 5)) :=
    hasProd_prod fun i _ => hasProd_qPochhammerInf _ _ h5
  apply hp.unique
  apply (hasProd_qPochhammerInf _ _ h25).congr_fun
  intro n
  have hr := hz.pow_of_coprime k
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hk).symm
  convert root_product hr (q ^ k * (q ^ 5) ^ n) using 1
  · apply Finset.prod_congr rfl
    intro i _
    ring
  · ring

private lemma split_euler {q : ℂ} (h : ‖q‖ < 1) :
    P q q = P (q ^ 1) (q ^ 5) * P (q ^ 2) (q ^ 5) * P (q ^ 3) (q ^ 5) *
      P (q ^ 4) (q ^ 5) * P (q ^ 5) (q ^ 5) := by
  rw [qPochhammerInfRaw_split q q h 5]
  simp [Fin.prod_univ_succ, pow_succ', mul_assoc]

private lemma twist_euler {z : ℂ} (hz : IsPrimitiveRoot z 5) {q : ℂ} (h : ‖q‖ < 1) :
    (∏ i ∈ Finset.range 5, P (z ^ i * q) (z ^ i * q)) * P (q ^ 25) (q ^ 25) =
      P (q ^ 5) (q ^ 5) ^ 6 := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  simp_rw [fun i => split_euler (twist_norm hz h i), twist_pow hz, Finset.prod_mul_distrib,
    twist_factor hz h 1 (by decide), twist_factor hz h 2 (by decide),
    twist_factor hz h 3 (by decide), twist_factor hz h 4 (by decide),
    Finset.prod_const, Finset.card_range]
  rw [show q ^ 25 = (q ^ 5) ^ 5 by ring]
  linear_combination P (q ^ 5) (q ^ 5) ^ 5 * -(split_euler h5)

private lemma twist_quadratic {z : ℂ} (hz : IsPrimitiveRoot z 5) (r : ℂ) :
    ∏ i ∈ Finset.range 5, (1 - z ^ i * r - (z ^ i * r) ^ 2) =
      1 - 11 * r ^ 5 - r ^ 10 := by
  let a : ℂ := (↑(Real.sqrt 5) + 1) / 2
  have ha : a ^ 2 - a - 1 = 0 := by
    have he : (↑(Real.sqrt 5) : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    unfold a
    linear_combination he / 4
  have hf (i : ℕ) : 1 - z ^ i * r - (z ^ i * r) ^ 2 =
      (1 - z ^ i * (a * r)) * (1 - z ^ i * ((1 - a) * r)) := by
    linear_combination (z ^ i * r) ^ 2 * ha
  simp_rw [hf, Finset.prod_mul_distrib, root_product hz]
  have h5 : a ^ 5 = 5 * a + 3 := by
    linear_combination (a ^ 3 + a ^ 2 + 2 * a + 3) * ha
  have hb : (1 - a) ^ 5 = 8 - 5 * a := by
    linear_combination (-a ^ 3 + 4 * a ^ 2 - 7 * a + 7) * ha
  rw [mul_pow, mul_pow, h5, hb]
  linear_combination -25 * r ^ 10 * ha

private lemma twist_dissection {z : ℂ} (hz : IsPrimitiveRoot z 5) {x : ℝ} (hx : 0 < x)
    (h : x < 1) (i : ℕ) :
    let r : ℂ := ↑(rogersRamanujanContFracReal (x ^ 5))
    P (z ^ i * x) (z ^ i * x) =
      (↑(euler (x ^ 25)) * x / r) * (1 - z ^ i * r - (z ^ i * r) ^ 2) := by
  have hn : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_pos hx] using h
  have hd := qPochhammerInf_five_dissection _ (twist_norm hz hn i)
  dsimp only at hd
  have h5 := pow_lt_one₀ hx.le h (by decide : 5 ≠ 0)
  have hx5 := pow_pos hx 5
  have h25 := pow_lt_one₀ hx.le h (by decide : 25 ≠ 0)
  have ht : (z ^ i * x) ^ 25 = (x : ℂ) ^ 25 := by
    rw [show (25 : ℕ) = 5 * 5 by decide, pow_mul, twist_pow hz, ← pow_mul]
  have ha := theta_complex hx5 h5 1 4 rfl
  rw [pow_one] at ha
  rw [ht, twist_pow hz, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ha,
    theta_complex hx5 h5 2 3 rfl, euler_complex (pow_pos hx 25) h25] at hd
  dsimp only
  rw [hd, fraction_product hx5 h5, fifth_root hx]
  have he := euler_pos (pow_pos hx5 5) (pow_lt_one₀ hx5.le h5 (by decide : 5 ≠ 0))
  have hp (k : ℕ) (hk : k ≠ 0) := residue_pos hx5 h5 (by decide : 5 ≠ 0) hk
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  rw [← pow_mul] at he ⊢
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr he.ne', Complex.ofReal_ne_zero.mpr hx.ne',
    Complex.ofReal_ne_zero.mpr h1.ne', Complex.ofReal_ne_zero.mpr h2.ne',
    Complex.ofReal_ne_zero.mpr h3.ne', Complex.ofReal_ne_zero.mpr h4.ne']

private lemma fraction_fifth_aux {x : ℝ} (hx : 0 < x) (h : x < 1) :
    let r := rogersRamanujanContFracReal (x ^ 5)
    (euler (x ^ 25) * x / r) ^ 5 * (1 - 11 * r ^ 5 - r ^ 10) * euler (x ^ 25) =
      euler (x ^ 5) ^ 6 := by
  have hz := Complex.isPrimitiveRoot_exp 5 (by decide)
  have hn : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_pos hx] using h
  have he := twist_euler hz hn
  simp_rw [fun i => twist_dissection hz hx h i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, twist_quadratic hz] at he
  rw [← Complex.ofReal_pow x 25, ← Complex.ofReal_pow x 5,
    euler_complex (pow_pos hx 25) (pow_lt_one₀ hx.le h (by decide)),
    euler_complex (pow_pos hx 5) (pow_lt_one₀ hx.le h (by decide))] at he
  dsimp only
  exact_mod_cast he

private lemma fraction_fifth {q : ℝ} (hq : 0 < q) (h : q < 1) :
    let r := rogersRamanujanContFracReal q
    1 / r ^ 5 - 11 - r ^ 5 = euler q ^ 6 / (q * euler (q ^ 5) ^ 6) := by
  let x := q ^ (1 / 5 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  have hx' : x < 1 := Real.rpow_lt_one hq.le h (by norm_num)
  have he : x ^ 5 = q := by
    unfold x
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  have hh := fraction_fifth_aux hx hx'
  dsimp only at hh ⊢
  rw [show x ^ 25 = (x ^ 5) ^ 5 by ring, he, div_pow, mul_pow, he] at hh
  have hr := fraction_pos hq h
  have hp := euler_pos (pow_pos hq 5) (pow_lt_one₀ hq.le h (by decide))
  rw [← hh]
  field_simp

private noncomputable def psi (q : ℝ) := ∑' n : ℕ, q ^ (n * (n + 1) / 2)

private lemma complex_euler_pow {q : ℝ} (hq : 0 < q) (h : q < 1) (k : ℕ) (hk : k ≠ 0) :
    eulerFunction ((q : ℂ) ^ k) = ↑(euler (q ^ k)) := by
  have hn : ‖(q : ℂ) ^ k‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact pow_lt_one₀ hq.le h hk
  rw [← qPochhammerInfRaw_eq_eulerFunction hn, ← Complex.ofReal_pow,
    euler_complex (pow_pos hq k) (pow_lt_one₀ hq.le h hk)]

private lemma psi_euler {q : ℝ} (hq : 0 < q) (h : q < 1) :
    psi q = euler (q ^ 2) ^ 2 / euler q := by
  have hn : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq] using h
  have he := distinctEvenPartsSquareAux.triangular_tsum_mul_euler hn
  have h1 := complex_euler_pow hq h 1 one_ne_zero
  rw [pow_one, pow_one] at h1
  rw [h1, complex_euler_pow hq h 2 two_ne_zero] at he
  apply (eq_div_iff (euler_pos hq h).ne').mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← he, psi, Complex.ofReal_tsum]
  simp only [Complex.ofReal_pow, distinctEvenPartsSquareAux.triangular]

private lemma level_equations {q : ℝ} (hq : 0 < q) (h : q < 1) :
    euler (q ^ 2) ^ 2 * euler (q ^ 5) ^ 5 =
      euler q ^ 4 * euler (q ^ 5) * euler (q ^ 10) ^ 2 +
        4 * q * euler q * euler (q ^ 2) * euler (q ^ 10) ^ 5 ∧
    euler (q ^ 5) ^ 2 * euler (q ^ 2) ^ 5 =
      euler q ^ 5 * euler (q ^ 5) * euler (q ^ 10) +
        5 * q * euler q ^ 2 * euler (q ^ 2) * euler (q ^ 10) ^ 4 := by
  have hn : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq] using h
  have hz := Complex.ofReal_ne_zero.mpr hq.ne'
  have h₁ := one_div_f1_cube_f5_two_dissection.level_five hz hn
  have h₂ := one_div_f1_cube_f5_two_dissection.dual_level_five hz hn
  have he := complex_euler_pow hq h 1 one_ne_zero
  rw [pow_one, pow_one] at he
  simp only [one_div_f1_cube_f5_two_dissection.E, he,
    complex_euler_pow hq h 2 two_ne_zero, complex_euler_pow hq h 5 (by decide),
    complex_euler_pow hq h 10 (by decide), pow_one] at h₁ h₂
  exact_mod_cast And.intro h₁ h₂

private lemma level_algebra {a b c d m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (h₁ : b ^ 2 * c ^ 5 = a ^ 4 * c * d ^ 2 + 4 * m ^ 2 * a * b * d ^ 5)
    (h₂ : c ^ 2 * b ^ 5 = a ^ 5 * c * d + 5 * m ^ 2 * a ^ 2 * b * d ^ 4) :
    let p := (b ^ 2 / a) / (m * (d ^ 2 / c))
    let r := a ^ 3 / (m * c ^ 3)
    let k := (m * (d ^ 2 / c)) ^ 4 / (a * c) ^ 2
    5 < p ^ 2 ∧ r * (p ^ 2 - 1) = p * (p ^ 2 - 5) ∧
      k * ((p ^ 2 - 1) * (p ^ 2 - 5)) = 1 := by
  intro p r k
  have h₃ : p - r = 4 * m * b * d ^ 3 / c ^ 4 := by
    unfold p r
    field_simp
    linear_combination h₁
  have h₄ : p ^ 2 - 5 = a ^ 3 * c / (m ^ 2 * b * d ^ 3) := by
    unfold p
    field_simp
    linear_combination h₂
  have h₅ : 0 < p ^ 2 - 5 := by rw [h₄]; positivity
  have h₆ : (p - r) * (p ^ 2 - 5) = 4 * r := by
    rw [h₃, h₄]
    unfold r
    field_simp
  have h₇ : r * (p ^ 2 - 1) = p * (p ^ 2 - 5) := by linear_combination -h₆
  refine ⟨sub_pos.mp h₅, h₇, ?_⟩
  have h₈ : k * (p ^ 2 - 5) ^ 2 * p = r := by
    rw [h₄]
    unfold k p r
    field_simp
  apply mul_left_cancel₀ (show r ≠ 0 by unfold r; positivity)
  linear_combination k * (p ^ 2 - 5) * h₇ + h₈

private lemma psi_pos {q : ℝ} (hq : 0 < q) (h : q < 1) : 0 < psi q := by
  rw [psi_euler hq h]
  exact div_pos (pow_pos (euler_pos (pow_pos hq 2) (pow_lt_one₀ hq.le h two_ne_zero)) 2)
    (euler_pos hq h)

private lemma level_ratios {q m : ℝ} (hq : 0 < q) (h : q < 1) (hm : 0 < m) (hs : m ^ 2 = q) :
    let p := psi q / (m * psi (q ^ 5))
    let r := euler q ^ 3 / (m * euler (q ^ 5) ^ 3)
    let k := (m * psi (q ^ 5)) ^ 4 / (euler q * euler (q ^ 5)) ^ 2
    5 < p ^ 2 ∧ r * (p ^ 2 - 1) = p * (p ^ 2 - 5) ∧
      k * ((p ^ 2 - 1) * (p ^ 2 - 5)) = 1 := by
  obtain ⟨h₁, h₂⟩ := level_equations hq h
  have hp (i : ℕ) (hi : i ≠ 0) := euler_pos (pow_pos hq i) (pow_lt_one₀ hq.le h hi)
  rw [psi_euler hq h, psi_euler (pow_pos hq 5) (pow_lt_one₀ hq.le h (by decide)), ← pow_mul]
  exact level_algebra (euler_pos hq h) (hp 2 (by decide)) (hp 5 (by decide))
    (hp 10 (by decide)) hm (by rwa [hs]) (by rwa [hs])

private noncomputable def modularPoly (p b : ℝ) :=
  -1 + b * p * (p ^ 4 - 5 * p ^ 2 + 5) - 5 * b ^ 2 * p ^ 2 * (p ^ 2 - 3) +
    5 * b ^ 3 * p * (3 * p ^ 2 - 5) - 25 * b ^ 4 * p ^ 2 + 25 * b ^ 5 * p

private lemma modular_branch {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (hp' : 5 < p ^ 2)
    (hb' : 5 * b ^ 2 < 1)
    (h : p ^ 2 * (1 - 5 * b ^ 2) ^ 5 * (1 - b ^ 2) =
      b ^ 2 * (p ^ 2 - 1) ^ 5 * (p ^ 2 - 5)) : modularPoly p b = 0 := by
  have hneg : modularPoly p (-b) < 0 := by
    have h₁ : 0 < p ^ 4 - 5 * p ^ 2 + 5 := by
      nlinarith [mul_pos (sub_pos.mpr hp') (sq_pos_of_pos hp)]
    have h₂ : 0 < p ^ 2 - 3 := by linarith
    have h₃ : 0 < 3 * p ^ 2 - 5 := by linarith
    unfold modularPoly
    linarith only [show 0 < b * p * (p ^ 4 - 5 * p ^ 2 + 5) by positivity,
      show 0 < b ^ 2 * p ^ 2 * (p ^ 2 - 3) by positivity,
      show 0 < b ^ 3 * p * (3 * p ^ 2 - 5) by positivity,
      show 0 < b ^ 4 * p ^ 2 by positivity, show 0 < b ^ 5 * p by positivity]
  have he : (p ^ 2 - 5 * b ^ 2) * (modularPoly p b * modularPoly p (-b)) = 0 := by
    unfold modularPoly
    linear_combination h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by linarith))).resolve_right hneg.ne

private lemma modular_relation {p b y r s : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hp' : 5 < p ^ 2) (hb' : 5 * b ^ 2 < 1)
    (hr : r * (p ^ 2 - 1) = p * (p ^ 2 - 5))
    (hs : s * b * (1 - b ^ 2) = 1 - 5 * b ^ 2) (hc : r * s = y ^ 3)
    (he : y ^ 2 * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) = (p ^ 2 - 1) * (p ^ 2 - 5)) :
    y * b * (p ^ 2 - 1) ^ 2 = p * (1 - 5 * b ^ 2) ^ 2 ∧ modularPoly p b = 0 := by
  have h₁ : y * b * (p ^ 2 - 1) ^ 2 = p * (1 - 5 * b ^ 2) ^ 2 := by
    apply mul_right_cancel₀ (sub_pos.mpr hp').ne'
    calc
      _ = y ^ 3 * b * (p ^ 2 - 1) * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) := by
        linear_combination -y * b * (p ^ 2 - 1) * he
      _ = r * (p ^ 2 - 1) * (s * b * (1 - b ^ 2)) * (1 - 5 * b ^ 2) := by rw [← hc]; ring
      _ = _ := by rw [hr, hs]; ring
  refine ⟨h₁, modular_branch hp hb hp' hb' ?_⟩
  calc
    _ = (p * (1 - 5 * b ^ 2) ^ 2) ^ 2 * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) := by ring
    _ = _ := by
      rw [← h₁]
      linear_combination b ^ 2 * (p ^ 2 - 1) ^ 4 * he

private noncomputable def thetaNum (p b : ℝ) :=
  16 * p ^ 5 - (p - 5 * b) * ((p - 5 * b) ^ 4 +
    5 * (p - 5 * b) ^ 2 * (p ^ 2 - 5) + 5 * (p ^ 2 - 5) ^ 2)

private noncomputable def etaPoly (y : ℝ) :=
  20 * y ^ 4 + 110 * y ^ 3 + 350 * y ^ 2 + 600 * y + 625

set_option maxHeartbeats 1600000 in
-- Expanding the polynomial multiple of the modular equation exceeds the default limit.
private lemma theta_certificate {p b : ℝ} (h : modularPoly p b = 0) :
    let A := p ^ 2 - 1
    let B := p ^ 2 - 5
    let C := 1 - b ^ 2
    let D := 1 - 5 * b ^ 2
    (b * thetaNum p b - 5 * (D ^ 2 + 625 * b ^ 2 * C ^ 2)) * A ^ 2 * D ^ 2 =
      5 * (20 * b ^ 2 * A ^ 4 * B ^ 2 + 110 * b * p * C * D ^ 3 * A * B +
        350 * b ^ 2 * C * A ^ 3 * B * D + 600 * b * C ^ 2 * p * D ^ 4) := by
  dsimp only [thetaNum]
  unfold modularPoly at h
  linear_combination
    (5 * p ^ 4 - 10 * p ^ 2 + 5 +
      b * (-100 * p ^ 7 + 900 * p ^ 5 - 3700 * p ^ 3 + 5900 * p) +
      b ^ 2 * (-500 * p ^ 6 + 3450 * p ^ 4 - 13600 * p ^ 2 + 13650) +
      b ^ 3 * (-1000 * p ^ 5 + 13000 * p ^ 3 - 45000 * p) +
      b ^ 4 * (125 * p ^ 4 + 46750 * p ^ 2 - 79875) + 105000 * p * b ^ 5 +
      b ^ 6 * (135000 - 30000 * p ^ 2) - 75000 * p * b ^ 7 - 75000 * b ^ 8) * h

private lemma theta_clear {A B C D p b y s n : ℝ} (ha : 0 < A) (hd : 0 < D) (hb : 0 < b)
    (hs : s * b * C = D) (hy : y ^ 2 * (C * D) = A * B)
    (hz : y * b * A ^ 2 = p * D ^ 2)
    (h : (b * n - 5 * (D ^ 2 + 625 * b ^ 2 * C ^ 2)) * A ^ 2 * D ^ 2 =
      5 * (20 * b ^ 2 * A ^ 4 * B ^ 2 + 110 * b * p * C * D ^ 3 * A * B +
        350 * b ^ 2 * C * A ^ 3 * B * D + 600 * b * C ^ 2 * p * D ^ 4)) :
    n = 5 * b * C ^ 2 * (s ^ 2 + etaPoly y) := by
  have he : (b * n - 5 * (D ^ 2 + 625 * b ^ 2 * C ^ 2)) * A ^ 2 * D ^ 2 =
      5 * (20 * b ^ 2 * A ^ 2 * (A * B) ^ 2 +
        110 * b * (p * D ^ 2) * C * D * (A * B) +
        350 * b ^ 2 * C * A ^ 2 * (A * B) * D + 600 * b * C ^ 2 * (p * D ^ 2) * D ^ 2) := by
    rw [h]
    ring
  rw [← hz, ← hy, ← hs] at he
  apply mul_left_cancel₀ (show b * A ^ 2 * D ^ 2 ≠ 0 by positivity)
  unfold etaPoly
  rw [← hs]
  linear_combination he

private lemma theta_evaluation {p b y r s k : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hy : 0 < y) (hs : 0 < s) (hp' : 5 < p ^ 2) (hb' : 5 * b ^ 2 < 1)
    (hr : r * (p ^ 2 - 1) = p * (p ^ 2 - 5))
    (hs' : s * b * (1 - b ^ 2) = 1 - 5 * b ^ 2) (hc : r * s = y ^ 3)
    (hk : k * ((p ^ 2 - 1) * (p ^ 2 - 5)) = 1)
    (hl : k * y ^ 2 * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) = 1) :
    k * thetaNum p b / 5 = (s ^ 2 + etaPoly y) / (y ^ 2 * s) := by
  have he : y ^ 2 * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) = (p ^ 2 - 1) * (p ^ 2 - 5) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hk)
    rw [← mul_assoc, hl, hk]
  obtain ⟨hz, hm⟩ := modular_relation hp hb hp' hb' hr hs' hc he
  rw [theta_clear (by linarith : 0 < p ^ 2 - 1) (sub_pos.mpr hb') hb hs' he hz
    (theta_certificate hm)]
  rw [← hs'] at hl
  field_simp
  linear_combination (s ^ 2 + etaPoly y) * hl

private lemma theta_inverse {b s l : ℝ} (hb : 0 < b)
    (h : 5 < (1 / b) ^ 2 ∧ s * ((1 / b) ^ 2 - 1) = 1 / b * ((1 / b) ^ 2 - 5) ∧
      l * ((1 / b) ^ 2 - 1) * ((1 / b) ^ 2 - 5) = 1) :
    5 * b ^ 2 < 1 ∧ s * b * (1 - b ^ 2) = 1 - 5 * b ^ 2 ∧
      l * ((1 - b ^ 2) * (1 - 5 * b ^ 2)) = b ^ 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  field_simp at h₁ h₂ h₃
  exact ⟨h₁, by linear_combination h₂, by linear_combination h₃⟩

private lemma theta_ratio {q m : ℝ} (hq : 0 < q) (h : q < 1) (hm : 0 < m) (hs : m ^ 2 = q) :
    let p := psi q / (m * psi (q ^ 5))
    let b := m ^ 5 * psi (q ^ 25) / psi (q ^ 5)
    let k := (m * psi (q ^ 5)) ^ 4 / (euler q * euler (q ^ 5)) ^ 2
    let y := euler q / (q * euler (q ^ 25))
    let s := euler (q ^ 5) ^ 3 / (m ^ 5 * euler (q ^ 25) ^ 3)
    k * thetaNum p b / 5 = (s ^ 2 + etaPoly y) / (y ^ 2 * s) := by
  intro p b k y s
  have h5 := pow_lt_one₀ hq.le h (by decide : 5 ≠ 0)
  have h25 := pow_lt_one₀ hq.le h (by decide : 25 ≠ 0)
  have hq5 := pow_pos hq 5
  have hq25 := pow_pos hq 25
  have he := euler_pos hq h
  have he5 := euler_pos hq5 h5
  have he25 := euler_pos hq25 h25
  have hf := psi_pos hq h
  have hf5 := psi_pos hq5 h5
  have hf25 := psi_pos hq25 h25
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hp, hr, hk⟩ := level_ratios hq h hm hs
  have hl := level_ratios hq5 h5 (pow_pos hm 5) (by rw [← hs]; ring)
  dsimp only at hl
  rw [show (q ^ 5) ^ 5 = q ^ 25 by ring, show psi (q ^ 5) / (m ^ 5 * psi (q ^ 25)) =
      1 / b by unfold b; field_simp, ← mul_assoc _ (_ - 1) (_ - 5)] at hl
  obtain ⟨hb', ht, hu⟩ := theta_inverse hb hl
  refine theta_evaluation (by unfold p; positivity) hb (by unfold y; positivity)
    (by unfold s; positivity) hp hb' hr ht ?_ hk ?_
  · unfold y s
    rw [show q * euler (q ^ 25) = m ^ 2 * euler (q ^ 25) by rw [hs]]
    field_simp
  · have hb4 : b ^ 4 * (k * y ^ 2) =
        (m ^ 5 * psi (q ^ 25)) ^ 4 / (euler (q ^ 5) * euler (q ^ 25)) ^ 2 := by
      unfold b k y
      rw [show q * euler (q ^ 25) = m ^ 2 * euler (q ^ 25) by rw [hs]]
      field_simp
    apply mul_left_cancel₀ (pow_ne_zero 4 hb.ne')
    linear_combination ((1 - b ^ 2) * (1 - 5 * b ^ 2)) * hb4 + hu

private noncomputable def coeffZero (q : ℝ) :=
  let τ := psi q - 5 * q ^ 3 * psi (q ^ 25)
  let ρ := psi q ^ 2 - 5 * q * psi (q ^ 5) ^ 2
  (16 * psi q ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) / (5 * psi (q ^ 5))

private lemma theta_scale {a c d m e : ℝ} (hc : 0 < c) (hm : 0 < m) (he : 0 < e) :
    let τ := a - 5 * (m ^ 2) ^ 3 * d
    let ρ := a ^ 2 - 5 * m ^ 2 * c ^ 2
    1 / m * (((16 * a ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) / (5 * c)) / e ^ 2) =
      (m * c) ^ 4 / e ^ 2 * thetaNum (a / (m * c)) (m ^ 5 * d / c) / 5 := by
  dsimp only [thetaNum]
  field_simp

private lemma theta_side {q : ℝ} (hq : 0 < q) (h : q < 1) :
    let y := euler q / (q * euler (q ^ 25))
    let s := euler (q ^ 5) ^ 3 / (Real.sqrt q ^ 5 * euler (q ^ 25) ^ 3)
    1 / Real.sqrt q * (coeffZero q / (euler q * euler (q ^ 5)) ^ 2) =
      (s ^ 2 + etaPoly y) / (y ^ 2 * s) := by
  have h5 := pow_lt_one₀ hq.le h (by decide : 5 ≠ 0)
  have hm := Real.sqrt_pos.mpr hq
  have hs := Real.sq_sqrt hq.le
  have ht := theta_scale (a := psi q) (d := psi (q ^ 25)) (psi_pos (pow_pos hq 5) h5)
    hm (mul_pos (euler_pos hq h) (euler_pos (pow_pos hq 5) h5))
  rw [hs] at ht
  exact ht.trans (theta_ratio hq h hm hs)

private noncomputable def rrN (v : ℝ) := 1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4

private noncomputable def rrD (v : ℝ) := 1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4

private noncomputable def rrP (v : ℝ) :=
  -v ^ 10 + 20 * v ^ 9 - 30 * v ^ 8 + 60 * v ^ 7 - 60 * v ^ 6 + 114 * v ^ 5 + 60 * v ^ 4 +
    60 * v ^ 3 + 30 * v ^ 2 + 20 * v + 1

private lemma golden_numerator (f v : ℝ) (hf : f ^ 2 = f + 1) :
    (f - 1) * (v * rrN v * (1 - f * v) ^ 5 + rrD v * (f + v) ^ 5) +
        (f + 1) * (v * rrN v * (f + v) ^ 5 - rrD v * (1 - f * v) ^ 5) = f ^ 3 * rrP v := by
  unfold rrN rrD rrP
  linear_combination
    (f ^ 4 * (-v ^ 10 + 4 * v ^ 9 - 2 * v ^ 8 + 6 * v ^ 7 + 2 * v ^ 6 + 2 * v ^ 5 - 2 * v ^ 4 +
        6 * v ^ 3 + 2 * v ^ 2 + 4 * v + 1) +
      f ^ 3 * (7 * v ^ 9 - 16 * v ^ 8 + 18 * v ^ 7 - 19 * v ^ 6 - 16 * v ^ 5 + 19 * v ^ 4 +
        18 * v ^ 3 + 16 * v ^ 2 + 7 * v) +
      f ^ 2 * (-v ^ 10 + 6 * v ^ 9 - 18 * v ^ 8 + 44 * v ^ 7 - 62 * v ^ 6 + 66 * v ^ 5 +
        62 * v ^ 4 + 44 * v ^ 3 + 18 * v ^ 2 + 6 * v + 1) +
      f * (-7 * v ^ 9 + 16 * v ^ 8 - 18 * v ^ 7 + 19 * v ^ 6 + 16 * v ^ 5 - 19 * v ^ 4 -
        18 * v ^ 3 - 16 * v ^ 2 - 7 * v) -
      v ^ 10 + 4 * v ^ 9 - 2 * v ^ 8 + 6 * v ^ 7 + 2 * v ^ 6 + 2 * v ^ 5 - 2 * v ^ 4 +
        6 * v ^ 3 + 2 * v ^ 2 + 4 * v + 1) * hf

private lemma golden_algebra {v y s A B c f : ℝ} (hv : 0 < v) (hy : 0 < y)
    (hyv : y = 1 / v - 1 - v) (hs : 0 < s) (hs2 : s ^ 2 = 1 / v ^ 5 - 11 - v ^ 5)
    (hA : 0 < A) (hX : 1 / A ^ 2 - 11 - A ^ 2 = y ^ 6 / s ^ 2) (hB : 0 < B) (hc : 0 < c)
    (hcf : c ^ 2 = f) (hf : f ^ 2 = f + 1) (hW : B ^ 2 = ((1 - f * v) / (f + v)) ^ 5) :
    (c - 1 / c) * (A * B + 1 / (A * B)) + (c + 1 / c) * (A / B - 1 / (A / B)) =
      (s ^ 2 + etaPoly y) / (y ^ 2 * s) := by
  subst hcf
  have hN : 0 < rrN v := by
    rw [show rrN v = (1 - v) ^ 4 + v * ((1 - v) ^ 2 + 1) by unfold rrN; ring]
    positivity
  have hD : 0 < rrD v := by unfold rrD; positivity
  have hfac : 1 - 11 * v ^ 5 - v ^ 10 = (1 - v - v ^ 2) * rrD v * rrN v := by
    unfold rrD rrN
    ring
  have hyv2 : y * v = 1 - v - v ^ 2 := by
    rw [hyv]
    field_simp
  have hm : 0 < 1 - v - v ^ 2 := by rw [← hyv2]; positivity
  have hsv : s ^ 2 * v ^ 5 = (1 - v - v ^ 2) * rrD v * rrN v := by
    rw [hs2, ← hfac]
    field_simp
  have hk : y ^ 6 / s ^ 2 * (v * rrD v * rrN v) = (1 - v - v ^ 2) ^ 5 := by
    apply mul_left_cancel₀ hm.ne'
    calc
      (1 - v - v ^ 2) * (y ^ 6 / s ^ 2 * (v * rrD v * rrN v)) =
          y ^ 6 / s ^ 2 * v * ((1 - v - v ^ 2) * rrD v * rrN v) := by ring
      _ = y ^ 6 / s ^ 2 * v * (s ^ 2 * v ^ 5) := by rw [hsv]
      _ = (y * v) ^ 6 := by field_simp
      _ = (1 - v - v ^ 2) * (1 - v - v ^ 2) ^ 5 := by rw [hyv2]; ring
  have h1 : A ^ 2 * A ^ 2 + (11 + y ^ 6 / s ^ 2) * A ^ 2 - 1 = 0 := by
    have e : 1 / A ^ 2 * A ^ 2 = 1 := one_div_mul_cancel (by positivity)
    linear_combination (-A ^ 2) * hX + e
  have hkey : (v * rrN v) ^ 2 + 11 * (v * rrN v) * rrD v + (1 - v - v ^ 2) ^ 5 -
      rrD v ^ 2 = 0 := by
    unfold rrN rrD
    ring
  have hAD : A ^ 2 * rrD v = v * rrN v := by
    have hp : 0 < A ^ 2 * rrD v + v * rrN v + (11 + y ^ 6 / s ^ 2) * rrD v := by positivity
    have hz : (A ^ 2 * rrD v - v * rrN v) *
        (A ^ 2 * rrD v + v * rrN v + (11 + y ^ 6 / s ^ 2) * rrD v) = 0 := by
      linear_combination rrD v ^ 2 * h1 - hk - hkey
    linear_combination (mul_eq_zero.mp hz).resolve_right hp.ne'
  have hBf : B ^ 2 * (c ^ 2 + v) ^ 5 = (1 - c ^ 2 * v) ^ 5 := by
    rw [hW, div_pow]
    field_simp
  have hmf : c ^ 2 * (1 - v - v ^ 2) = (1 - c ^ 2 * v) * (c ^ 2 + v) := by
    linear_combination v * hf
  have hT : (A * B * ((c ^ 2 + v) ^ 5 * rrD v)) ^ 2 = (c ^ 5 * v ^ 5 * y ^ 2 * s) ^ 2 := by
    rw [show (c ^ 5 * v ^ 5 * y ^ 2 * s) ^ 2 =
        (c ^ 2 * (1 - v - v ^ 2)) ^ 5 * rrD v * rrN v * v by
      rw [show (c ^ 5 * v ^ 5 * y ^ 2 * s) ^ 2 = (c ^ 2) ^ 5 * (y * v) ^ 4 * (s ^ 2 * v ^ 5) * v
        by ring, hyv2, hsv]
      ring, hmf]
    linear_combination (B ^ 2 * (c ^ 2 + v) ^ 5 * (c ^ 2 + v) ^ 5 * rrD v) * hAD +
      (v * rrN v * (c ^ 2 + v) ^ 5 * rrD v) * hBf
  have hAB : A * B * ((c ^ 2 + v) ^ 5 * rrD v) = c ^ 5 * v ^ 5 * y ^ 2 * s :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hT
  have hnum : ((c ^ 2 - 1) * (A ^ 2 * B ^ 2 + 1) + (c ^ 2 + 1) * (A ^ 2 - B ^ 2)) *
      ((c ^ 2 + v) ^ 5 * rrD v) = (c ^ 2) ^ 3 * rrP v := by
    linear_combination (c ^ 2 - 1) * (B ^ 2 * (c ^ 2 + v) ^ 5) * hAD +
      (c ^ 2 - 1) * v * rrN v * hBf + (c ^ 2 + 1) * (c ^ 2 + v) ^ 5 * hAD -
      (c ^ 2 + 1) * rrD v * hBf + golden_numerator (c ^ 2) v hf
  have hP : v ^ 5 * (s ^ 2 + etaPoly y) = rrP v := by
    rw [show v ^ 5 * (s ^ 2 + etaPoly y) = s ^ 2 * v ^ 5 + 20 * (y * v) ^ 4 * v +
        110 * (y * v) ^ 3 * v ^ 2 + 350 * (y * v) ^ 2 * v ^ 3 + 600 * (y * v) * v ^ 4 +
        625 * v ^ 5 by unfold etaPoly; ring, hsv, hyv2]
    unfold rrD rrN rrP
    ring
  have hL : (c - 1 / c) * (A * B + 1 / (A * B)) + (c + 1 / c) * (A / B - 1 / (A / B)) =
      ((c ^ 2 - 1) * (A ^ 2 * B ^ 2 + 1) + (c ^ 2 + 1) * (A ^ 2 - B ^ 2)) / (c * (A * B)) := by
    field_simp
  rw [hL, div_eq_div_iff (by positivity) (by positivity)]
  apply mul_right_cancel₀ (show (c ^ 2 + v) ^ 5 * rrD v ≠ 0 by positivity)
  linear_combination (y ^ 2 * s) * hnum - (s ^ 2 + etaPoly y) * c * hAB -
    y ^ 2 * s * (c ^ 2) ^ 3 * hP

private lemma golden_relation {t : ℝ} (ht : 0 < t) :
    let q := Real.exp (-Real.pi * t)
    let Φ := (Real.sqrt 5 + 1) / 2
    let R₁ := rogersRamanujanContFracReal q
    let R₂ := rogersRamanujanContFracReal (Real.exp (-Real.pi / t) ^ (4 / 5 : ℝ))
    (Real.sqrt Φ - 1 / Real.sqrt Φ) * ((R₁ * R₂) ^ (5 / 2 : ℝ) + 1 / (R₁ * R₂) ^ (5 / 2 : ℝ)) +
        (Real.sqrt Φ + 1 / Real.sqrt Φ) *
          ((R₁ / R₂) ^ (5 / 2 : ℝ) - 1 / (R₁ / R₂) ^ (5 / 2 : ℝ)) =
      1 / Real.sqrt q * (coeffZero q / (euler q * euler (q ^ 5)) ^ 2) := by
  intro q Φ R₁ R₂
  have hq : 0 < q := nome_pos t
  have hq' : q < 1 := nome_lt ht
  have h5 := pow_lt_one₀ hq.le hq' (by decide : 5 ≠ 0)
  have h25 := pow_lt_one₀ hq.le hq' (by decide : 25 ≠ 0)
  have he := euler_pos hq hq'
  have he5 := euler_pos (pow_pos hq 5) h5
  have he25 := euler_pos (pow_pos hq 25) h25
  set v := rogersRamanujanContFracReal (q ^ 5) with hvdef
  have hv := fraction_pos (pow_pos hq 5) h5
  have hR₁ : 0 < R₁ := fraction_pos hq hq'
  have hr := Real.rpow_pos_of_pos (Real.exp_pos (-Real.pi / t)) (4 / 5 : ℝ)
  have hr' := Real.rpow_lt_one (Real.exp_pos (-Real.pi / t)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ht))
    (by norm_num : (0 : ℝ) < 4 / 5)
  have hR₂ : 0 < R₂ := fraction_pos hr hr'
  have hrec : R₂ = (1 - Φ * v) / (Φ + v) := fraction_reciprocity ht
  have hsq (x : ℝ) (hx : 0 < x) : (x ^ (5 / 2 : ℝ)) ^ 2 = x ^ 5 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [Real.mul_rpow hR₁.le hR₂.le, Real.div_rpow hR₁.le hR₂.le, theta_side hq hq']
  have hd := euler_dissection hq hq'
  have hfq := fraction_fifth hq hq'
  have hf5 := fraction_fifth (pow_pos hq 5) h5
  dsimp only at hd hfq hf5
  have hm := Real.sqrt_pos.mpr hq
  have hm2 := Real.sq_sqrt hq.le
  have hΦ : 0 < Φ := by positivity
  apply golden_algebra hv (by positivity) _ (by positivity) _
    (Real.rpow_pos_of_pos hR₁ _) _ (Real.rpow_pos_of_pos hR₂ _) (Real.sqrt_pos.mpr hΦ)
    (Real.sq_sqrt hΦ.le) _ _
  · rw [hd]
    field_simp
  · rw [← hvdef] at hf5
    rw [hf5, show (q ^ 5) ^ 5 = q ^ 25 by ring, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      show Real.sqrt q ^ (5 * 2) = (Real.sqrt q ^ 2) ^ 5 by ring, hm2]
    ring
  · rw [hsq _ hR₁, hfq, div_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show Real.sqrt q ^ (5 * 2) = (Real.sqrt q ^ 2) ^ 5 by ring, hm2]
    field_simp
    ring
  · unfold Φ
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5) / 4
  · rw [hsq _ hR₂, hrec]

end Helpers

/-- **Golden-ratio relation for the Rogers–Ramanujan continued fraction.** Let $t > 0$, and put
$q = e^{-\pi t}$ and $q' = e^{-\pi/t}$. Let $\psi(x) = \sum_{n \ge 0} x^{n(n+1)/2}$ and
$E(x) = (x; x)_\infty = \prod_{n \ge 1} (1 - x^n)$, and set
$\tau(q) = \psi(q) - 5q^3 \psi(q^{25})$, $\rho(q) = \psi(q)^2 - 5q\,\psi(q^5)^2$ and
$$
g(0) = \frac{16\psi(q)^5 - \tau(q)\bigl(\tau(q)^4 + 5\tau(q)^2\rho(q) +
5\rho(q)^2\bigr)}{5\psi(q^5)}.
$$
Let $\Phi = (\sqrt{5} + 1)/2$, let $R$ be the real Rogers–Ramanujan continued fraction, and put
$U = \bigl(R(q)\,R(q'^{4/5})\bigr)^{5/2}$ and $V = \bigl(R(q)/R(q'^{4/5})\bigr)^{5/2}$. Then
$$
\Bigl(\sqrt{\Phi} - \frac{1}{\sqrt{\Phi}}\Bigr)\Bigl(U + \frac{1}{U}\Bigr) +
\Bigl(\sqrt{\Phi} + \frac{1}{\sqrt{\Phi}}\Bigr)\Bigl(V - \frac{1}{V}\Bigr) =
\frac{g(0)}{\sqrt{q}\,\bigl(E(q)\,E(q^5)\bigr)^2}.
$$

This is Theorem 1 of the source on the imaginary axis $z = it$, where $q = e^{\pi i z}$ and
$q' = e^{\pi i z'}$ with $z z' = -1$.

Source: S. E. Gladun and M. P. Chaudhary, *Connecting Ramanujan's Theta Functions, the
Rogers-Ramanujan Continued Fraction, and the Golden Ratio*, INTEGERS 25 (2025), Article A43,
Theorem 1, Equation (3) (`integers-2025-A43-thm-1`). -/
public theorem rogersRamanujan_golden_ratio_theta_relation (t : ℝ) (ht : 0 < t) :
    let q : ℝ := Real.exp (-Real.pi * t)
    let q' : ℝ := Real.exp (-Real.pi / t)
    let ψ : ℝ → ℝ := fun x => ∑' n : ℕ, x ^ (n * (n + 1) / 2)
    let E : ℝ → ℝ := fun x => ∏' n : ℕ, (1 - x ^ (n + 1))
    let τ : ℝ := ψ q - 5 * q ^ 3 * ψ (q ^ 25)
    let ρ : ℝ := ψ q ^ 2 - 5 * q * ψ (q ^ 5) ^ 2
    let g₀ : ℝ := (16 * ψ q ^ 5 - τ * (τ ^ 4 + 5 * τ ^ 2 * ρ + 5 * ρ ^ 2)) / (5 * ψ (q ^ 5))
    let Φ : ℝ := (Real.sqrt 5 + 1) / 2
    let R₁ : ℝ := rogersRamanujanContFracReal q
    let R₂ : ℝ := rogersRamanujanContFracReal (q' ^ (4 / 5 : ℝ))
    let U : ℝ := (R₁ * R₂) ^ (5 / 2 : ℝ)
    let V : ℝ := (R₁ / R₂) ^ (5 / 2 : ℝ)
    (Real.sqrt Φ - 1 / Real.sqrt Φ) * (U + 1 / U) +
        (Real.sqrt Φ + 1 / Real.sqrt Φ) * (V - 1 / V) =
      1 / Real.sqrt q * (g₀ / (E q * E (q ^ 5)) ^ 2) :=
  golden_relation ht

end

end MetaMathlibExt
