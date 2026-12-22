/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import MathlibExt.NumberTheory.CotangentPowerSums
public import MathlibExt.NumberTheory.CotangentPowerSumsBernoulli
public import MathlibExt.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Girstmair's cotangent power sums

Both parities use the same Fourier transform of the Bernoulli polynomials. We multiply the
exponential kernel by `X` before summing over lifts, so the zero residue is included even
at conductor one. The Gauss sum uses the conjugate of the primitive character; the Bernoulli
sum uses the primitive character itself.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Finset PowerSeries
open scoped Nat ContDiff

private noncomputable def expSeries (a : ℂ) : ℂ⟦X⟧ :=
  rescale a (PowerSeries.exp ℂ)

private lemma coeff_expSeries (a : ℂ) (j : ℕ) :
    coeff j (expSeries a) = a ^ j / (j ! : ℂ) := by
  simp [expSeries, coeff_exp, div_eq_mul_inv]

private lemma constantCoeff_expSeries (a : ℂ) : constantCoeff (expSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
  simp

private lemma expSeries_pow (a : ℂ) (k : ℕ) :
    expSeries a ^ k = expSeries (a * k) := by
  induction k with
  | zero => simp [expSeries]
  | succ k ih =>
    rw [pow_succ, ih]
    unfold expSeries
    rw [exp_mul_exp_eq_exp_add, Nat.cast_succ, mul_add, mul_one]

private lemma rescale_expSeries (a b : ℂ) :
    rescale a (expSeries b) = expSeries (a * b) := by
  ext j
  simp [coeff_expSeries, mul_pow, mul_div_assoc]

private noncomputable def root (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / m)

private lemma root_eq_addChar (m : ℕ) [NeZero m] (k : ℕ) :
    root m k = ZMod.stdAddChar (k : ZMod m) := by
  simpa [root] using (ZMod.stdAddChar_coe (N := m) (k : ℤ)).symm

private lemma root_ne_one {m k : ℕ} (hk : k ∈ Ico 1 m) :
    root m k ≠ 1 := by
  obtain ⟨hk, hkm⟩ := mem_Ico.mp hk
  exact fun h ↦ (not_le_of_gt hkm) (Nat.le_of_dvd (by omega)
    ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)).mp h))

private noncomputable def kernel (q a : ℂ) : ℂ⟦X⟧ :=
  let b := C q * expSeries a
  b * (b - 1)⁻¹

private lemma constantCoeff_sub_one (q a : ℂ) :
    constantCoeff (C q * expSeries a - 1) = q - 1 := by
  simp [constantCoeff_expSeries]

private lemma kernel_mul (q a : ℂ) (hq : q ≠ 1) :
    kernel q a * (C q * expSeries a - 1) = C q * expSeries a := by
  rw [kernel, mul_assoc, PowerSeries.inv_mul_cancel _]
  · exact mul_one _
  · simpa [constantCoeff_sub_one] using sub_ne_zero.mpr hq

private lemma kernel_unique (q a : ℂ) (hq : q ≠ 1) (F : ℂ⟦X⟧)
    (h : F * (C q * expSeries a - 1) = C q * expSeries a) : F = kernel q a := by
  exact (PowerSeries.eq_mul_inv_iff_mul_eq
    (by simpa [constantCoeff_sub_one] using sub_ne_zero.mpr hq)).2 h

private lemma rescale_kernel (q a b : ℂ) (hq : q ≠ 1) :
    rescale a (kernel q b) = kernel q (a * b) := by
  refine kernel_unique _ _ hq _ ?_
  have hC : rescale a (C q) = C q := by
    ext j
    cases j <;> simp [coeff_C]
  simpa only [map_mul, map_sub, map_one, hC, rescale_expSeries] using
    congrArg (rescale a) (kernel_mul q b hq)

-- The Taylor coefficients transfer the exponential formula to real cotangent derivatives.
private noncomputable def taylorSeries (f : ℝ → ℂ) (x : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j ↦ iteratedDeriv j f x / (j ! : ℂ)

private lemma taylorSeries_mul (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    taylorSeries (fun y ↦ f y * g y) x = taylorSeries f x * taylorSeries g x := by
  ext j
  rw [taylorSeries, coeff_mk, iteratedDeriv_fun_mul
    (hf.of_le (by simp)) (hg.of_le (by simp)), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  have h' := congrArg (fun n : ℕ ↦ (n : ℂ)) h
  push_cast at h'
  simp only [taylorSeries, coeff_mk]
  have hi' : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj' : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hij' : ((j - i)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j - i)
  field_simp [hi', hj', hij']
  linear_combination (iteratedDeriv i f x * iteratedDeriv (j - i) g x) * h'

private lemma taylorSeries_sub (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    taylorSeries (fun y ↦ f y - g y) x = taylorSeries f x - taylorSeries g x := by
  ext j
  simp only [taylorSeries, coeff_mk, map_sub, ← sub_div]
  rw [iteratedDeriv_fun_sub (hf.of_le (by simp)) (hg.of_le (by simp))]

private lemma taylorSeries_const (c : ℂ) (x : ℝ) :
    taylorSeries (fun _ ↦ c) x = C c := by
  ext j
  cases j <;> simp [taylorSeries, coeff_C, iteratedDeriv_const]

private lemma taylorSeries_congr {f g : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[nhds x] g) :
    taylorSeries f x = taylorSeries g x := by
  ext j
  simp only [taylorSeries, coeff_mk, h.iteratedDeriv_eq j]

private lemma iteratedDeriv_exp_real (a : ℂ) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ ↦ Complex.exp (a * (y : ℂ))) =
      fun y : ℝ ↦ a ^ j * Complex.exp (a * (y : ℂ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ)) a x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
    rw [(h.cexp.const_mul (a ^ j)).deriv, pow_succ]
    ring

private lemma taylorSeries_exp (a : ℂ) (x : ℝ) :
    taylorSeries (fun y ↦ Complex.exp (a * (y : ℂ))) x =
      C (Complex.exp (a * x)) * expSeries a := by
  ext j
  simp only [taylorSeries, coeff_mk, coeff_C_mul, coeff_expSeries, iteratedDeriv_exp_real]
  ring

private lemma cot_smooth {x : ℝ} (hx : Real.sin x ≠ 0) : ContDiffAt ℝ ∞ Real.cot x := by
  have h : Real.cot = Real.cos / Real.sin := funext fun y ↦ Real.cot_eq_cos_div_sin y
  rw [h]
  exact Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hx

private lemma cot_series {x : ℝ} (hx : Real.sin x ≠ 0)
    (hq : Complex.exp (2 * Complex.I * x) ≠ 1) :
    taylorSeries (fun y ↦ Complex.I * (Real.cot y : ℂ)) x =
      1 - C 2 * kernel (Complex.exp (2 * Complex.I * x)) (2 * Complex.I) := by
  let f : ℝ → ℂ := fun y ↦ Complex.exp (2 * Complex.I * y)
  let g : ℝ → ℂ := fun y ↦ Complex.I * (Real.cot y : ℂ)
  have hf : ContDiffAt ℝ ∞ f x := by
    have h : ContDiffAt ℝ ∞ ((↑) : ℝ → ℂ) x := Complex.ofRealCLM.contDiff.contDiffAt
    exact (contDiffAt_const.mul h).cexp
  have hg : ContDiffAt ℝ ∞ g x := by
    dsimp [g]
    exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (cot_smooth hx))
  have he : (fun y ↦ (1 - g y) * (f y - 1)) =ᶠ[nhds x] fun y ↦ 2 * f y := by
    filter_upwards [(hf.continuousAt.eventually_ne hq)] with y hy
    dsimp [f, g] at hy ⊢
    rw [Complex.ofReal_cot, Complex.cot_eq_exp_ratio]
    let z := Complex.exp (2 * Complex.I * y)
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    change (1 - Complex.I * ((z + 1) / (Complex.I * (1 - z)))) * (z - 1) = 2 * z
    field_simp [hne, Complex.I_ne_zero]
    ring
  have h := taylorSeries_congr he
  rw [taylorSeries_mul _ _ _ (contDiffAt_const.sub hg) (hf.sub contDiffAt_const),
    taylorSeries_sub _ _ _ contDiffAt_const hg, taylorSeries_sub _ _ _ hf contDiffAt_const,
    taylorSeries_mul _ _ _ contDiffAt_const hf, taylorSeries_const, taylorSeries_const,
    map_one] at h
  have hF : taylorSeries f x = C (Complex.exp (2 * Complex.I * x)) * expSeries (2 * Complex.I) :=
    taylorSeries_exp _ _
  rw [hF] at h
  have hk := kernel_mul _ (2 * Complex.I) hq
  have hu : IsUnit (C (Complex.exp (2 * Complex.I * x)) * expSeries (2 * Complex.I) - 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_sub_one]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hq)
  change taylorSeries g x = _
  apply hu.mul_left_cancel
  linear_combination -h + C (2 : ℂ) * hk

private lemma bernoulli_coeff (j : ℕ) (x : ℚ) :
    coeff j (expSeries (x : ℂ) * bernoulliPowerSeries ℂ) =
      (((Polynomial.bernoulli j).eval x : ℚ) : ℂ) / (j ! : ℂ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.bernoulli_def,
    Polynomial.eval_finsetSum, Rat.cast_sum, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := congrArg (fun n : ℕ ↦ (n : ℂ))
    (Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi))
  push_cast at h
  simp only [coeff_expSeries, bernoulliPowerSeries, coeff_mk, Polynomial.eval_monomial,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  change _ / _ * (↑(bernoulli (j - i) / ((j - i)! : ℚ)) : ℂ) = _
  push_cast
  have hi' : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj' : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hij' : ((j - i)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j - i)
  field_simp [hi', hj', hij']
  linear_combination -((x : ℂ) ^ i * (bernoulli (j - i) : ℂ)) * h

private lemma sum_Icc_pow_mul_sub {R : Type*} [CommRing R] (b : R) (m : ℕ) :
    (∑ a ∈ Icc 1 m, b ^ a) * (b - 1) = b * (b ^ m - 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [pow_add, pow_one]
  rw [← mul_sum, mul_assoc, geom_sum_mul]

private lemma root_pow (m k a : ℕ) : root m k ^ a = root m (k * a) := by
  unfold root
  rw [← Complex.exp_nat_mul, Nat.cast_mul]
  congr 1
  ring

private lemma root_mul_self (m k : ℕ) (hm : m ≠ 0) : root m (k * m) = 1 := by
  unfold root
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [Nat.cast_mul, show 2 * Real.pi * Complex.I * ((k : ℂ) * m) =
    ((k : ℂ) * (2 * Real.pi * Complex.I)) * m by ring, mul_div_cancel_right₀ _ hm',
    Complex.exp_nat_mul_two_pi_mul_I]

-- For `b = ζ exp(X/m)`, this is the regular series `X b / (b - 1)`, including at `ζ = 1`.
private noncomputable def regularKernel (m k : ℕ) : ℂ⟦X⟧ :=
  (∑ a ∈ Icc 1 m, (C (root m k) * expSeries (1 / m)) ^ a) * bernoulliPowerSeries ℂ

private lemma denominator_ne_zero {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    C (root m k) * expSeries (1 / m) - 1 ≠ 0 := by
  intro h
  have hc := congrArg (coeff 1) h
  simp [coeff_C_mul, coeff_expSeries, root, Complex.exp_ne_zero, hm] at hc

private lemma regularKernel_mul {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    regularKernel m k * (C (root m k) * expSeries (1 / m) - 1) =
      X * (C (root m k) * expSeries (1 / m)) := by
  let b : ℂ⟦X⟧ := C (root m k) * expSeries (1 / m)
  have hbm : b ^ m = PowerSeries.exp ℂ := by
    simp only [b, mul_pow, ← map_pow, root_pow, root_mul_self m k hm, map_one, one_mul,
      expSeries_pow, one_div, inv_mul_cancel₀ (show (m : ℂ) ≠ 0 by exact_mod_cast hm)]
    simp [expSeries]
  change ((∑ a ∈ Icc 1 m, b ^ a) * bernoulliPowerSeries ℂ) * (b - 1) = X * b
  rw [mul_right_comm, sum_Icc_pow_mul_sub, hbm, mul_assoc,
    mul_comm (PowerSeries.exp ℂ - 1), bernoulliPowerSeries_mul_exp_sub_one, mul_comm]

private lemma regularKernel_eq {m k : ℕ} (hm : m ≠ 0) (hq : root m k ≠ 1) :
    regularKernel m k = X * kernel (root m k) (1 / m) := by
  apply mul_right_cancel₀ (denominator_ne_zero hm k)
  rw [regularKernel_mul hm, mul_assoc, kernel_mul _ _ hq]

private lemma kernel_bernoulli (m k j : ℕ) :
    coeff (j + 1) (regularKernel m k) =
      ∑ a ∈ Icc 1 m, root m (k * a) *
        (((Polynomial.bernoulli (j + 1)).eval ((a : ℚ) / m) : ℚ) : ℂ) / ((j + 1)! : ℂ) := by
  let b : ℂ⟦X⟧ := C (root m k) * expSeries (1 / m)
  have hpow (a : ℕ) : b ^ a = C (root m (k * a)) * expSeries (a / m) := by
    simp only [b, mul_pow, ← map_pow, root_pow, expSeries_pow]
    congr 2
    ring
  change coeff (j + 1) ((∑ a ∈ Icc 1 m, b ^ a) * bernoulliPowerSeries ℂ) = _
  simp only [hpow, sum_mul, map_sum, mul_assoc, coeff_C_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show (a : ℂ) / m = (((a : ℚ) / m : ℚ) : ℂ) by push_cast; rfl, bernoulli_coeff]
  ring

private lemma sum_Icc_zmod {m : ℕ} [NeZero m] (F : ZMod m → ℂ) :
    (∑ k ∈ Icc 1 m, F k) = ∑ k, F k := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine sum_bij (fun k _ ↦ (k : ZMod m)) (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha b hb hab
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
    by_cases h : a = m
    · subst a
      rw [ZMod.natCast_self] at hab
      by_contra hne
      have hv := congrArg ZMod.val hab
      simp [ZMod.val_natCast_of_lt (by omega : b < m)] at hv
      omega
    · have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt (by omega : a < m)] at hv
      by_cases h' : b = m
      · subst b
        simp at hv
        omega
      · rw [ZMod.val_natCast_of_lt (by omega : b < m)] at hv
        exact hv
  · intro a _
    by_cases h : a = 0
    · exact ⟨m, mem_Icc.mpr ⟨hm, le_rfl⟩, by simp [h]⟩
    · exact ⟨a.val, mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by simpa using h), a.val_lt.le⟩,
        ZMod.natCast_zmod_val a⟩

private noncomputable def normalizedKernel (m k j : ℕ) : ℂ :=
  coeff (j + 1) (regularKernel m k) / m

private lemma normalizedKernel_split (m d k j : ℕ) (hm : m ≠ 0) (hd : d ≠ 0) :
    normalizedKernel (d * m) (d * k) j = (1 / (d : ℂ) ^ (j + 1)) * normalizedKernel m k j := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hroot : root (d * m) (d * k) = root m k := by
    unfold root
    push_cast
    congr 1
    field_simp
  have hscale : rescale (1 / (d : ℂ)) (regularKernel m k) =
      C (1 / (d : ℂ)) * regularKernel (d * m) (d * k) := by
    apply mul_right_cancel₀ (denominator_ne_zero (mul_ne_zero hd hm) (d * k))
    have h := congrArg (rescale (1 / (d : ℂ))) (regularKernel_mul hm k)
    have hC : rescale (1 / (d : ℂ)) (C (root m k)) = C (root m k) := by
      ext i
      cases i <;> simp [coeff_C]
    rw [mul_assoc (C _), regularKernel_mul (mul_ne_zero hd hm), hroot, Nat.cast_mul]
    simp only [map_mul, map_sub, map_one, hC, rescale_expSeries, rescale_X] at h
    simpa only [mul_assoc, one_div, mul_inv] using h
  have h := congrArg (coeff (j + 1)) hscale
  simp only [coeff_rescale, coeff_C_mul, div_pow, one_pow] at h
  unfold normalizedKernel
  rw [Nat.cast_mul, ← mul_div_assoc, h]
  field_simp

private lemma char_zero_of_dvd {f p : ℕ} (ψ : DirichletCharacter ℂ f)
    (hp : p.Prime) (hpf : p ∣ f) (k : ℕ) (hpk : p ∣ k) : ψ k = 0 := by
  have h := ψ.apply_eq_zero_iff (k : ℤ)
  rw [Int.cast_natCast, Nat.isCoprime_iff_coprime] at h
  exact h.mpr fun hc ↦ hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpk hpf)

private lemma gaussSum_nat {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) :
    gaussSum ψ⁻¹ ZMod.stdAddChar = ∑ a ∈ Icc 1 f, starRingEnd ℂ (ψ a) * root f a := by
  simp only [root_eq_addChar, starRingEnd_apply, MulChar.star_apply']
  exact (sum_Icc_zmod _).symm

-- The primitive Gauss sum evaluates the finite Fourier transform of the character.
private lemma primitive_kernel_sum {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ.IsPrimitive) (j : ℕ) :
    ∑ k ∈ Icc 1 f, starRingEnd ℂ (ψ k) * normalizedKernel f k j =
      gaussSum ψ⁻¹ ZMod.stdAddChar *
        (∑ a ∈ Icc 1 f, (((Polynomial.bernoulli (j + 1)).eval ((a : ℚ) / f) : ℚ) : ℂ) *
          ψ a) / ((f : ℂ) * ((j + 1)! : ℂ)) := by
  let P (a : ℕ) : ℂ := ((Polynomial.bernoulli (j + 1)).eval ((a : ℚ) / f) : ℚ)
  let w (k : ℕ) := starRingEnd ℂ (ψ k)
  let G := gaussSum ψ⁻¹ ZMod.stdAddChar
  let D : ℂ := (j + 1)!
  have hshift (a : ℕ) : (∑ k ∈ Icc 1 f, w k * root f (k * a)) = ψ a * G := by
    let F (k : ZMod f) := ψ⁻¹ k * ZMod.stdAddChar ((a : ZMod f) * k)
    have hh := sum_Icc_zmod F
    simp only [F] at hh
    simp only [w, starRingEnd_apply, MulChar.star_apply', root_eq_addChar, Nat.cast_mul,
      mul_comm _ (a : ZMod f)]
    rw [hh]
    simpa only [G, gaussSum, AddChar.mulShift_apply, inv_inv] using
      gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := f)) hψ.inv (a : ZMod f)
  change (∑ k ∈ Icc 1 f, w k * (coeff (j + 1) (regularKernel f k) / f)) =
    G * (∑ a ∈ Icc 1 f, P a * ψ a) / (f * D)
  simp_rw [← mul_div_assoc]
  rw [← sum_div, mul_comm (f : ℂ), ← div_div]
  congr 1
  calc
    _ = ∑ k ∈ Icc 1 f, w k * (∑ a ∈ Icc 1 f, root f (k * a) * P a / D) := by
      simp only [kernel_bernoulli, P, D]
    _ = ∑ a ∈ Icc 1 f, ((∑ k ∈ Icc 1 f, w k * root f (k * a)) * P a) / D := by
      simp only [mul_sum, mul_div_assoc, ← mul_assoc]
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      simp only [hshift, sum_div, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_Icc_blocks (f d : ℕ) (hf : 0 < f) (F : ℕ → ℂ) :
    (∑ k ∈ Icc 1 (f * d), F k) = ∑ b ∈ Icc 1 f, ∑ t ∈ range d, F (b + f * t) := by
  rw [← sum_product (Icc 1 f) (range d) (fun x : ℕ × ℕ ↦ F (x.1 + f * x.2))]
  symm
  apply sum_bij (fun (x : ℕ × ℕ) _ ↦ x.1 + f * x.2)
  · rintro ⟨b, t⟩ ht
    obtain ⟨hb, ht⟩ := mem_product.mp ht
    obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
    have ht' := Nat.mul_le_mul_left f (mem_range.mp ht)
    rw [Nat.mul_succ] at ht'
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨b, t⟩ ht ⟨b', t'⟩ ht' he
    have hb := mem_Icc.mp (mem_product.mp ht).1
    have hb' := mem_Icc.mp (mem_product.mp ht').1
    have hq (a u : ℕ) (ha : 1 ≤ a ∧ a ≤ f) : (a + f * u - 1) / f = u := by
      rw [show a + f * u - 1 = (a - 1) + f * u by omega, Nat.add_mul_div_left _ _ hf,
        Nat.div_eq_of_lt (by omega), zero_add]
    have he' := congrArg (fun k : ℕ ↦ (k - 1) / f) he
    change (b + f * t - 1) / f = (b' + f * t' - 1) / f at he'
    rw [hq _ _ hb, hq _ _ hb'] at he'
    subst t'
    congr
    exact Nat.add_right_cancel he
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine ⟨((k - 1) % f + 1, (k - 1) / f), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hf⟩
    · rw [mem_range, Nat.div_lt_iff_lt_mul hf, mul_comm]
      omega
    · dsimp only
      have := Nat.mod_add_div (k - 1) f
      omega
  · intros
    rfl

private lemma root_blocks (f d b t : ℕ) (hf : f ≠ 0) (hd : d ≠ 0) :
    root (f * d) (b + f * t) = root (f * d) b * root d 1 ^ t := by
  have hf' : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [root_pow, one_mul]
  unfold root
  rw [← Complex.exp_add]
  push_cast
  congr 1
  field_simp

-- Summing over lifts collapses the regular kernels, also above the zero residue.
private lemma sum_kernel_blocks {f d : ℕ} (hf : 0 < f) (hd : 0 < d) (b : ℕ) :
    ∑ t ∈ range d, regularKernel (f * d) (b + f * t) = C (d : ℂ) * regularKernel f b := by
  let B : ℂ⟦X⟧ := C (root f b) * expSeries (1 / f)
  let A (t : ℕ) : ℂ⟦X⟧ :=
    C (root (f * d) (b + f * t)) * expSeries (1 / (↑(f * d) : ℂ))
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hpow (t : ℕ) : A t ^ d = B := by
    simp only [A, B, mul_pow, ← map_pow, root_pow, expSeries_pow]
    congr 2
    · unfold root
      rw [Nat.add_mul]
      push_cast
      rw [show (2 * Real.pi * Complex.I * ((b : ℂ) * d + f * t * d) /
          (f * d)) = 2 * Real.pi * Complex.I * b / f + t * (2 * Real.pi * Complex.I) by
        field_simp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    · push_cast
      field_simp [hd', hf']
  have hfd := mul_ne_zero hf.ne' hd.ne'
  apply mul_right_cancel₀ (denominator_ne_zero hf.ne' b)
  rw [mul_assoc, regularKernel_mul hf.ne', sum_mul]
  have hterm (t : ℕ) : regularKernel (f * d) (b + f * t) * (B - 1) =
      X * ∑ a ∈ Icc 1 d, A t ^ a := by
    apply mul_right_cancel₀ (denominator_ne_zero hfd (b + f * t))
    change regularKernel (f * d) (b + f * t) * (B - 1) * (A t - 1) =
      X * (∑ a ∈ Icc 1 d, A t ^ a) * (A t - 1)
    rw [mul_assoc X, sum_Icc_pow_mul_sub, hpow, mul_right_comm, regularKernel_mul hfd, mul_assoc]
  change (∑ t ∈ range d, regularKernel (f * d) (b + f * t) * (B - 1)) = C (d : ℂ) * (X * B)
  simp_rw [hterm, ← mul_sum]
  rw [mul_left_comm (C _)]
  congr 1
  rw [sum_comm]
  have hvanish (a : ℕ) (ha : a ∈ Icc 1 d) (had : a ≠ d) :
      ∑ t ∈ range d, A t ^ a = 0 := by
    let z := root d 1 ^ a
    have hz : z ≠ 1 := by
      rw [show z = root d a by simp [z, root_pow]]
      exact root_ne_one (mem_Ico.mpr ⟨(mem_Icc.mp ha).1,
        lt_of_le_of_ne (mem_Icc.mp ha).2 had⟩)
    have hzd : z ^ d = 1 := by
      simp only [z, root_pow]
      exact root_mul_self d (1 * a) hd.ne'
    have hsum : (∑ t ∈ range d, z ^ t) = 0 :=
      (mul_eq_zero.mp ((geom_sum_mul z d).trans (by rw [hzd, sub_self]))).resolve_right
        (sub_ne_zero.mpr hz)
    calc
      _ = (C (root (f * d) b) * expSeries (1 / (↑(f * d) : ℂ))) ^ a *
          C (∑ t ∈ range d, z ^ t) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        dsimp only [A]
        rw [root_blocks _ _ _ _ hf.ne' hd.ne']
        simp only [map_mul, mul_pow, ← map_pow]
        rw [show (root d 1 ^ t) ^ a = z ^ t by
          dsimp [z]
          rw [← pow_mul, ← pow_mul, mul_comm t a]]
        ring
      _ = 0 := by simp [hsum]
  rw [sum_eq_single d]
  · simp [hpow, nsmul_eq_mul]
  · exact hvanish
  · exact fun h ↦ (h (mem_Icc.mpr ⟨hd, le_rfl⟩)).elim

private lemma lift_kernel_sum {f m : ℕ} [NeZero f] (hm : m ≠ 0) (hfm : f ∣ m)
    (ψ : DirichletCharacter ℂ f) (j : ℕ) :
    (∑ k ∈ Icc 1 m, starRingEnd ℂ (ψ k) * normalizedKernel m k j) =
      ∑ b ∈ Icc 1 f, starRingEnd ℂ (ψ b) * normalizedKernel f b j := by
  obtain ⟨d, rfl⟩ := hfm
  have hd : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm)
  have hf' : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  rw [sum_Icc_blocks _ _ hf']
  refine sum_congr rfl fun b hb ↦ ?_
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [← mul_sum]
  congr 1
  have h := congrArg (coeff (j + 1)) (sum_kernel_blocks hf' hd b)
  simp only [map_sum, coeff_C_mul] at h
  unfold normalizedKernel
  rw [← sum_div, h, Nat.cast_mul]
  field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne',
    show (f : ℂ) ≠ 0 by exact_mod_cast hf'.ne']

private noncomputable def siftedSum {f : ℕ} (ψ : DirichletCharacter ℂ f)
    (m j : ℕ) (T : Finset ℕ) : ℂ :=
  ∑ k ∈ (Icc 1 m).filter (fun k ↦ ∀ p ∈ T, ¬ p ∣ k),
    starRingEnd ℂ (ψ k) * normalizedKernel m k j

private lemma siftedSum_mul {f m p : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    (hm : m ≠ 0) (hp : p.Prime)
    (j : ℕ) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ p) :
    (∑ k ∈ ((Icc 1 (p * m)).filter (fun k ↦ ∀ q ∈ T, ¬ q ∣ k)).filter (fun k ↦ p ∣ k),
      starRingEnd ℂ (ψ k) * normalizedKernel (p * m) k j) =
      (starRingEnd ℂ (ψ p) / (p : ℂ) ^ (j + 1)) * siftedSum ψ m j T := by
  rw [siftedSum, mul_sum]
  symm
  apply sum_bij (fun k _ ↦ p * k)
  · intro k hk
    obtain ⟨hk, hkT⟩ := mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.mul_le_mul_left _ hk₂⟩, ?_⟩,
      dvd_mul_right p k⟩
    · exact Nat.mul_pos hp.pos (by omega)
    · intro q hq h
      rcases (hT q hq).1.dvd_mul.mp h with hqp | hqk
      · exact (hT q hq).2 ((Nat.prime_dvd_prime_iff_eq (hT q hq).1 hp).mp hqp)
      · exact hkT q hq hqk
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro k hk
    obtain ⟨hk, d, rfl⟩ := mem_filter.mp hk
    obtain ⟨hk, hkT⟩ := mem_filter.mp hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left hk₂ hp.pos⟩, ?_⟩, rfl⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hk₁)
    · exact fun q hq h ↦ hkT q hq (dvd_mul_of_dvd_right h p)
  · intro k hk
    rw [normalizedKernel_split m p k j hm hp.ne_zero, Nat.cast_mul, map_mul, map_mul]
    ring

-- Removing multiples of each prime supplies one Euler factor.
private lemma sifted_kernel_sum {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    (j : ℕ) (T : Finset ℕ) (m : ℕ) (hm : m ≠ 0) (hfm : f ∣ m)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ m) :
    siftedSum ψ m j T =
      (∏ p ∈ T, (1 - starRingEnd ℂ (ψ p) / (p : ℂ) ^ (j + 1))) *
        (∑ k ∈ Icc 1 f, starRingEnd ℂ (ψ k) * normalizedKernel f k j) := by
  classical
  induction T using Finset.induction_on generalizing m with
  | empty =>
    simpa [siftedSum] using lift_kernel_sum hm hfm ψ j
  | @insert p T hpT ih =>
    have hp := (hT p (mem_insert_self p T)).1
    have htail := fun q (hq : q ∈ T) ↦ hT q (mem_insert_of_mem hq)
    have hne (q : ℕ) (hq : q ∈ T) : q ≠ p := fun h ↦ hpT (h ▸ hq)
    have hs : siftedSum ψ m j (insert p T) =
        siftedSum ψ m j T -
          ∑ k ∈ ((Icc 1 m).filter (fun k ↦ ∀ q ∈ T, ¬ q ∣ k)).filter (fun k ↦ p ∣ k),
            starRingEnd ℂ (ψ k) * normalizedKernel m k j := by
      unfold siftedSum
      rw [show (Icc 1 m).filter (fun k ↦ ∀ q ∈ insert p T, ¬ q ∣ k) =
          ((Icc 1 m).filter (fun k ↦ ∀ q ∈ T, ¬ q ∣ k)).filter (fun k ↦ ¬ p ∣ k) by
        ext k
        simp only [mem_filter, forall_mem_insert]
        tauto]
      apply eq_sub_of_add_eq
      rw [add_comm]
      exact sum_filter_add_sum_filter_not _ (fun k : ℕ ↦ p ∣ k)
        (fun k ↦ starRingEnd ℂ (ψ k) * normalizedKernel m k j)
    rw [hs, prod_insert hpT]
    by_cases hpf : p ∣ f
    · have hz := char_zero_of_dvd ψ hp hpf p (dvd_refl p)
      have hz' : ∑ k ∈ ((Icc 1 m).filter (fun k ↦ ∀ q ∈ T, ¬ q ∣ k)).filter (fun k ↦ p ∣ k),
          starRingEnd ℂ (ψ k) * normalizedKernel m k j = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        simp [char_zero_of_dvd ψ hp hpf k (mem_filter.mp hk).2]
      simpa [hz, hz'] using ih m hm hfm htail
    · obtain ⟨d, rfl⟩ := (hT p (mem_insert_self p T)).2
      have hd : d ≠ 0 := right_ne_zero_of_mul hm
      have hfd : f ∣ d := (hp.coprime_iff_not_dvd.mpr hpf).symm.dvd_of_dvd_mul_left hfm
      have hTd (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ∣ d := by
        have hq' := htail q hq
        refine ⟨hq'.1, (hq'.1.dvd_mul.mp hq'.2).resolve_left ?_⟩
        exact fun h ↦ hne q hq ((Nat.prime_dvd_prime_iff_eq hq'.1 hp).mp h)
      rw [siftedSum_mul ψ hd hp j T (fun q hq ↦ ⟨(htail q hq).1, hne q hq⟩),
        ih (p * d) hm hfm htail, ih d hd hfd hTd]
      ring

private lemma angle_sin_ne_zero {m k : ℕ} (hk : k ∈ Ico 1 m) :
    Real.sin (Real.pi * k / m) ≠ 0 := by
  obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (k : ℝ) < m := by exact_mod_cast hk₂
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hm).mpr (mul_lt_mul_of_pos_left hk' Real.pi_pos))).ne'

private lemma cot_deriv_kernel {m k : ℕ} (hk : k ∈ Ico 1 m) (d : ℕ) :
    Complex.I ^ (d + 1) * ((iteratedDeriv d Real.cot (Real.pi * k / m) : ℝ) : ℂ) =
      (if d = 0 then 1 else 0) +
        (-1) ^ (d + 1) * (2 * m : ℂ) ^ (d + 1) * (d ! : ℂ) * normalizedKernel m k d := by
  let x : ℝ := Real.pi * k / m
  have hx : Real.sin x ≠ 0 := angle_sin_ne_zero hk
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 by have := (mem_Ico.mp hk).2; omega)
  have hq : Complex.exp (2 * Complex.I * x) = root m k := by
    unfold root
    dsimp [x]
    push_cast
    congr 1
    ring
  have h := congrArg (coeff d) (cot_series hx (hq.symm ▸ root_ne_one hk))
  rw [hq] at h
  have hscale : 2 * Complex.I = (2 * Complex.I * m) * (1 / m) := by field_simp
  rw [hscale, ← rescale_kernel _ _ _ (root_ne_one hk)] at h
  simp only [taylorSeries, coeff_mk, map_sub, coeff_C_mul, coeff_rescale, coeff_one] at h
  have hcast : iteratedDeriv d (fun y ↦ (Real.cot y : ℂ)) x =
      ((iteratedDeriv d Real.cot x : ℝ) : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ d (Complex.ofRealCLM ∘ Real.cot) x _ = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (cot_smooth hx) (by simp)]
    rfl
  have hmul : iteratedDeriv d (fun y ↦ Complex.I * (Real.cot y : ℂ)) x =
      Complex.I * iteratedDeriv d (fun y ↦ (Real.cot y : ℂ)) x := by
    simpa only [smul_eq_mul] using
      (iteratedDeriv_fun_const_smul_field (n := d) (x := x) Complex.I
        (fun y ↦ (Real.cot y : ℂ)))
  rw [hmul, hcast] at h
  have hf : (d ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  have he := (div_eq_iff hf).mp h
  have he' := congrArg (fun z : ℂ ↦ Complex.I ^ d * z) he
  have hI : Complex.I ^ d * (2 * Complex.I * m : ℂ) ^ d = (-1) ^ d * (2 * m : ℂ) ^ d := by
    rw [← mul_pow, show Complex.I * (2 * Complex.I * m) = (-1) * (2 * m) by
      linear_combination (2 * (m : ℂ)) * Complex.I_mul_I, mul_pow]
  have hone : Complex.I ^ d * (if d = 0 then (1 : ℂ) else 0) * (d ! : ℂ) =
      (if d = 0 then 1 else 0) := by
    split_ifs with h₀ <;> simp [h₀]
  change Complex.I ^ d * (Complex.I * ((iteratedDeriv d Real.cot x : ℝ) : ℂ)) = _ at he'
  rw [← mul_assoc, ← pow_succ] at he'
  change Complex.I ^ (d + 1) * ((iteratedDeriv d Real.cot x : ℝ) : ℂ) = _
  unfold normalizedKernel
  rw [regularKernel_eq (by exact_mod_cast hm) (root_ne_one hk), coeff_succ_X_mul,
    pow_succ (-1 : ℂ), pow_succ (2 * m : ℂ)]
  have hdiv : (2 * m : ℂ) * (coeff d (kernel (root m k) (1 / m)) / m) =
      2 * coeff d (kernel (root m k) (1 / m)) := by field_simp
  linear_combination he' + hone -
    (2 * (d ! : ℂ) * coeff d (kernel (root m k) (1 / m))) * hI +
    ((-1 : ℂ) ^ d * (2 * m : ℂ) ^ d * (d ! : ℂ)) * hdiv

private lemma coprime_angle {m k : ℕ} (hm : 2 ≤ m)
    (hk : k ∈ (Icc 1 m).filter (fun k ↦ Nat.Coprime k m)) : k ∈ Ico 1 m := by
  obtain ⟨hk, hc⟩ := mem_filter.mp hk
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  refine mem_Ico.mpr ⟨hk₁, lt_of_le_of_ne hk₂ ?_⟩
  rintro rfl
  have h := hc.gcd_eq_one
  rw [Nat.gcd_self] at h
  omega

open Classical in
private lemma character_sum {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n), starRingEnd ℂ (χ k) =
      (∑ k ∈ Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) * root χ.conductor k) *
        (if χ = 1 then (n.totient : ℂ) else 0) := by
  rw [sum_filter]
  have hz (k : ℕ) (hk : ¬ Nat.Coprime k n) : χ k = 0 := by
    simpa only [Int.cast_natCast] using
      (χ.apply_eq_zero_iff (k : ℤ)).mpr (mt Nat.isCoprime_iff_coprime.mp hk)
  simp_rw [show ∀ k : ℕ, (if Nat.Coprime k n then starRingEnd ℂ (χ k) else 0) =
      starRingEnd ℂ (χ k) from fun k ↦ by split_ifs with hk <;> simp [hz, hk]]
  rw [← map_sum, sum_Icc_zmod]
  split_ifs with h
  · have hf := χ.eq_one_iff_conductor_eq_one.mp h
    rw [show Icc 1 χ.conductor = {1} by rw [hf, Icc_self], sum_singleton, Nat.cast_one,
      map_one, map_one, one_mul, hf, show root 1 1 = 1 by simpa using root_mul_self 1 1 one_ne_zero,
      one_mul, h, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, map_natCast]
  · rw [MulChar.sum_eq_zero_of_ne_one h, map_zero, mul_zero]

private lemma derivative_sum {n : ℕ} (hn : 2 ≤ n) (χ : DirichletCharacter ℂ n)
    (d : ℕ) (hd : d = 0 → χ ≠ 1) :
    (∑ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
      starRingEnd ℂ (χ k) *
        (Complex.I ^ (d + 1) * ((iteratedDeriv d Real.cot (Real.pi * k / n) : ℝ) : ℂ))) =
      (-1 : ℂ) ^ (d + 1) * (∑ k ∈ Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          root χ.conductor k) *
        ((2 * n : ℂ) ^ (d + 1) / ((d + 1 : ℕ) * (χ.conductor : ℂ) ^ (d + 1))) *
        (∏ p ∈ n.primeFactors,
          (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ (d + 1))) *
        ((χ.conductor : ℂ) ^ d * ∑ k ∈ Icc 1 χ.conductor,
          (((Polynomial.bernoulli (d + 1)).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
            χ.primitiveCharacter k) := by
  have hn₀ : n ≠ 0 := by omega
  let : NeZero n := ⟨hn₀⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hsum : (if d = 0 then (1 : ℂ) else 0) *
      (∑ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n), starRingEnd ℂ (χ k)) = 0 := by
    by_cases h : d = 0
    · rw [character_sum, ite_eq_right (hd h), mul_zero, mul_zero]
    · rw [ite_eq_right h, zero_mul]
  have hfilter : (Icc 1 n).filter (fun k ↦ Nat.Coprime k n) =
      (Icc 1 n).filter (fun k ↦ ∀ p ∈ n.primeFactors, ¬ p ∣ k) := by
    ext k
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hn₀, and_congr_right_iff]
    intro _
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
    push Not
    tauto
  have hs : (∑ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
      starRingEnd ℂ (χ k) * normalizedKernel n k d) =
      siftedSum χ.primitiveCharacter n d n.primeFactors := by
    unfold siftedSum
    rw [← hfilter]
    refine sum_congr rfl fun k hk ↦ ?_
    congr 2
    simpa only [Int.cast_natCast] using
      (χ.primitiveCharacter_apply_of_isCoprime (mem_filter.mp hk).2.isCoprime).symm
  calc
    _ = ((-1 : ℂ) ^ (d + 1) * (2 * n : ℂ) ^ (d + 1) * (d ! : ℂ)) *
          siftedSum χ.primitiveCharacter n d n.primeFactors := by
      rw [← hs]
      calc
        _ = ∑ k ∈ (Icc 1 n).filter (fun k ↦ Nat.Coprime k n),
            starRingEnd ℂ (χ k) * ((if d = 0 then 1 else 0) +
              (-1) ^ (d + 1) * (2 * n : ℂ) ^ (d + 1) * (d ! : ℂ) * normalizedKernel n k d) :=
          sum_congr rfl fun k hk ↦ by rw [cot_deriv_kernel (coprime_angle hn hk) d]
        _ = _ := by
          simp_rw [mul_add, sum_add_distrib, mul_comm _ (ite _ (1 : ℂ) 0), ← mul_sum,
            mul_left_comm (starRingEnd ℂ _) _ (normalizedKernel _ _ _), ← mul_sum]
          rw [hsum, zero_add]
    _ = _ := by
      rw [sifted_kernel_sum _ d _ n hn₀ χ.conductor_dvd_level
        (fun _ ↦ (Nat.mem_primeFactors_of_ne_zero hn₀).mp), primitive_kernel_sum _
        χ.primitiveCharacter_isPrimitive, gaussSum_nat, Nat.factorial_succ, Nat.cast_mul,
        pow_succ (χ.conductor : ℂ)]
      have hf : (χ.conductor : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.conductor_ne_zero
      have hf' : (d ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
      field_simp [hf']

-- Keep only the coefficient indices of the same parity as the exponent. The constant
-- term in the zeroth derivative disappears because in that case the character is odd.
open Classical in
private lemma character_cot_power_sum {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ n) (hχ : χ (-1) = (-1) ^ r)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ j, P j ↔ j % 2 = r % 2) :
    ∑ k ∈ (Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      (∑ k ∈ Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) * root χ.conductor k) *
        ((((-1) ^ r + 1) / 2) * (if χ = 1 then (n.totient : ℂ) else 0) +
          (-1) ^ r * ∑ j ∈ (Icc 1 r).filter P,
            (cotangentPowerCoeff r j : ℂ) * (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
              (∏ p ∈ n.primeFactors,
                (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
              ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
                (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                  χ.primitiveCharacter k)) := by
  let : NeZero n := ⟨by omega⟩
  let K := (Icc 1 n).filter (fun k => Nat.Coprime k n)
  let J := (Icc 1 r).filter P
  let c : ℂ := ((-1) ^ r + 1) / 2
  calc
    _ = ∑ k ∈ K, starRingEnd ℂ (χ k) *
        (c + ∑ j ∈ J, (cotangentPowerCoeff r j : ℂ) *
          (Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ))) := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [I_mul_cot_pow_eq_sum_iteratedDeriv_cot r hr _
        (angle_sin_ne_zero (coprime_angle hn hk))]
      simp only [mul_assoc, c, J]
      congr 2
      symm
      refine sum_subset (filter_subset _ _) fun j hj hnot ↦ ?_
      have hpar : r % 2 ≠ j % 2 := fun he ↦ hnot (mem_filter.mpr ⟨hj, (hP j).mpr he.symm⟩)
      simp [cotangentPowerCoeff_eq_zero_of_mod_two_ne (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hpar]
    _ = c * (∑ k ∈ K, starRingEnd ℂ (χ k)) +
        ∑ j ∈ J, (cotangentPowerCoeff r j : ℂ) * ∑ k ∈ K, starRingEnd ℂ (χ k) *
          (Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) := by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
      rw [sum_comm (s := K) (t := J)]
      congr 1
      · exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      · exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ = _ := by
      rw [character_sum, mul_add (∑ k ∈ Icc 1 χ.conductor, _), mul_left_comm c]
      congr 1
      rw [← mul_assoc, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj₁, hj₂⟩ := mem_filter.mp hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hj₁).1)
      have hsign : (-1 : ℂ) ^ (d + 1) = (-1) ^ r := by
        rw [neg_one_pow_eq_pow_mod_two (d + 1), (hP _).mp hj₂, ← neg_one_pow_eq_pow_mod_two]
      have hd : d = 0 → χ ≠ 1 := by
        rintro rfl rfl
        rw [← hsign, MulChar.one_apply isUnit_neg_one] at hχ
        norm_num at hχ
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [derivative_sum hn χ d hd, hsign]
      ring

end Helpers

/-- **Girstmair's cotangent power sums, odd case.** Let $n \ge 2$, let $r$ be odd, and let $\chi$
be a complex Dirichlet character modulo $n$ with $\chi(-1) = -1$. Let $f$ be the conductor of
$\chi$, $\chi_f$ the primitive character modulo $f$ attached to $\chi$, and $c_{r,j}$
Girstmair's cotangent power coefficients. Write
$\tau(\overline{\chi_f}) = \sum_{k=1}^{f} \overline{\chi_f(k)} e^{2 \pi i k/f}$ for the Gauss sum
and $B_{j,\chi_f} = f^{j-1} \sum_{k=1}^{f} B_j(k/f) \chi_f(k)$, where $B_j$ is the $j$-th
Bernoulli polynomial. Then
$$\sum_{k} \overline{\chi(k)} \left(i \cot \frac{\pi k}{n}\right)^r = -\tau(\overline{\chi_f})
\sum_{j} \frac{c_{r,j} (2n)^j}{j f^j}
\prod_{p \mid n} \Bigl(1 - \frac{\overline{\chi_f(p)}}{p^j}\Bigr) B_{j,\chi_f},$$
where $k$ runs over $1 \le k \le n$ with $\gcd(k, n) = 1$, $j$ runs over the odd numbers with
$1 \le j \le r$, and $p$ runs over the primes dividing $n$.

The left side is $\tau(\overline{\chi_f})$ times the character coordinate
$y(\chi \mid i^r \cot^r(\pi/n))$ of the source, defined by Equation (3), since
$\sigma_k(i^r \cot^r(\pi/n)) = i^r \cot^r(\pi k/n)$ (Equation (4)).

Source: Kurt Girstmair, *Cotangent Power Sums and Character Coordinates*, INTEGERS 25 (2025),
Article A63, Theorem 1, first case (`integers-2025-A63-thm-1`). -/
public theorem sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd {n : ℕ} (hn : 2 ≤ n)
    {r : ℕ} (hr : Odd r) (χ : DirichletCharacter ℂ n) (hχ : χ (-1) = -1) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        -∑ j ∈ (Finset.Icc 1 r).filter Odd,
          (cotangentPowerCoeff r j : ℂ) * (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
            (∏ p ∈ n.primeFactors,
              (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
            ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
              (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                χ.primitiveCharacter k)
    := by
  have hr₁ : 1 ≤ r := by obtain ⟨t, ht⟩ := hr; omega
  simpa only [root, hr.neg_one_pow, neg_add_cancel, zero_div, zero_mul, zero_add, neg_one_mul]
    using character_cot_power_sum hn hr₁ χ (by rw [hr.neg_one_pow, hχ]) Odd
      (fun j ↦ by rw [Nat.odd_iff, Nat.odd_iff.mp hr])

open Classical in
/-- **Girstmair's cotangent power sums, even case.** Let $n \ge 2$, let $r \ge 2$ be even, and let
$\chi$ be a complex Dirichlet character modulo $n$ with $\chi(-1) = 1$. Let $f$ be the conductor
of $\chi$, $\chi_f$ the primitive character modulo $f$ attached to $\chi$, and $c_{r,j}$
Girstmair's cotangent power coefficients. Write
$\tau(\overline{\chi_f}) = \sum_{k=1}^{f} \overline{\chi_f(k)} e^{2 \pi i k/f}$ for the Gauss sum,
$B_{j,\chi_f} = f^{j-1} \sum_{k=1}^{f} B_j(k/f) \chi_f(k)$, where $B_j$ is the $j$-th Bernoulli
polynomial, and $\varepsilon_\chi = \varphi(n)$ if $\chi$ is the principal character modulo $n$
and $\varepsilon_\chi = 0$ otherwise. Then
$$\sum_{k} \overline{\chi(k)} \left(i \cot \frac{\pi k}{n}\right)^r = \tau(\overline{\chi_f}) \,
\Bigl(\varepsilon_\chi + \sum_{j} \frac{c_{r,j} (2n)^j}{j f^j}
\prod_{p \mid n} \Bigl(1 - \frac{\overline{\chi_f(p)}}{p^j}\Bigr) B_{j,\chi_f}\Bigr),$$
where $k$ runs over $1 \le k \le n$ with $\gcd(k, n) = 1$, $j$ runs over the even numbers with
$1 \le j \le r$, and $p$ runs over the primes dividing $n$.

The left side is $\tau(\overline{\chi_f})$ times the character coordinate
$y(\chi \mid i^r \cot^r(\pi/n))$ of the source (Equation (3)), and $\varepsilon_\chi$ is
$y(\chi \mid 1)$ (Equation (11)).

Source: Kurt Girstmair, *Cotangent Power Sums and Character Coordinates*, INTEGERS 25 (2025),
Article A63, Theorem 1, second case (`integers-2025-A63-thm-1`). -/
public theorem sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even {n : ℕ} (hn : 2 ≤ n)
    {r : ℕ} (hr0 : r ≠ 0) (hr : Even r) (χ : DirichletCharacter ℂ n) (hχ : χ (-1) = 1) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        ((if χ = 1 then (n.totient : ℂ) else 0) +
          ∑ j ∈ (Finset.Icc 1 r).filter Even,
            (cotangentPowerCoeff r j : ℂ) * (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
              (∏ p ∈ n.primeFactors,
                (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
              ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
                (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                  χ.primitiveCharacter k)) := by
  simpa only [root, hr.neg_one_pow, show ((1 : ℂ) + 1) / 2 = 1 by norm_num, one_mul]
    using character_cot_power_sum hn (Nat.pos_of_ne_zero hr0) χ (by rw [hr.neg_one_pow, hχ]) Even
      (fun j ↦ by rw [Nat.even_iff, Nat.even_iff.mp hr])

end

end MetaMathlibExt
