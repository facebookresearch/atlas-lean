/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Algebra.PowerSeries.CatalanTypeKernelDecomposition
public import MathlibExt.Algebra.PowerSeries.CatalanTypeMatrixDeterminant
public import MathlibExt.Algebra.PowerSeries.UnifiedCatalanTypePolynomials

import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermite-shifted unified Catalan-type polynomials as convolutions

Proves Theorem 2 of M. A. Pathan and T. Usman, *Unified Catalan-Type Polynomials with Matrix
Formulations and Applications*, INTEGERS 26 (2026), Article A105: the formal power series
$G_k(t) = e^{xt + yt^2} H_k(x + 2yt, y)$ satisfies $G_k'(t) = G_{k+1}(t)$ and
$[t^p] G_k(t) = H_{p+k}(x, y) / p!$, whence multiplying $G_k(t)$ by either trinomial negative
power series $(1 - mt + zt^m)^{-\lambda}$ or $(1 - mzt + t^m)^{-\lambda}$ yields the
stated Cauchy-product convolution formulas.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

private lemma kampeDeFerietHermite_two_eq_sum_ite {A : Type*} [Semiring A] [Algebra ℝ A]
    (n N : ℕ) (hN : n / 2 + 1 ≤ N) (x y : A) :
    kampeDeFerietHermite 2 n x y =
      ∑ r ∈ Finset.range N,
        if 2 * r ≤ n then
          ((n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 2 * r).factorial : ℝ))) •
            (y ^ r * x ^ (n - 2 * r))
        else 0 := by
  unfold kampeDeFerietHermite
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma kampeDeFerietHermite_two_one {A : Type*} [Semiring A] [Algebra ℝ A] (x y : A) :
    kampeDeFerietHermite 2 1 x y = x := by
  simp [kampeDeFerietHermite]

private lemma kampeDeFerietHermite_two_add_two {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (n : ℕ) (x y : A) :
    kampeDeFerietHermite 2 (n + 2) x y =
      x * kampeDeFerietHermite 2 (n + 1) x y +
        ((2 * (n + 1) : ℝ) • y) * kampeDeFerietHermite 2 n x y := by
  rw [kampeDeFerietHermite_two_eq_sum_ite (n + 2) (n + 3) (by omega),
    kampeDeFerietHermite_two_eq_sum_ite (n + 1) (n + 3) (by omega),
    kampeDeFerietHermite_two_eq_sum_ite n (n + 2) (by omega)]
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have h0 : (if 2 * 0 ≤ n + 2 then
      (((n + 2).factorial : ℝ) / (((0 : ℕ).factorial : ℝ) *
        ((n + 2 - 2 * 0).factorial : ℝ))) • (y ^ 0 * x ^ (n + 2 - 2 * 0))
      else (0 : A)) =
      x * (if 2 * 0 ≤ n + 1 then
        (((n + 1).factorial : ℝ) / (((0 : ℕ).factorial : ℝ) *
          ((n + 1 - 2 * 0).factorial : ℝ))) • (y ^ 0 * x ^ (n + 1 - 2 * 0))
        else (0 : A)) := by
    have hfac1 : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [div_self hfac1, div_self hfac2, pow_succ']
  rw [h0, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hle : 2 * (r + 1) ≤ n + 2
  · by_cases hlt : 2 * (r + 1) ≤ n + 1
    · have h2r : 2 * r ≤ n := by omega
      simp only [hle, hlt, h2r, ↓reduceIte]
      have hpow1 : x * (y ^ (r + 1) * x ^ (n + 1 - 2 * (r + 1))) =
          y ^ (r + 1) * x ^ (n + 2 - 2 * (r + 1)) := by
        have heq : n + 2 - 2 * (r + 1) = (n + 1 - 2 * (r + 1)) + 1 := by omega
        rw [heq, pow_succ']; ring
      have hpow2 : y * (y ^ r * x ^ (n - 2 * r)) =
          y ^ (r + 1) * x ^ (n + 2 - 2 * (r + 1)) := by
        have heq : n + 2 - 2 * (r + 1) = n - 2 * r := by omega
        rw [heq, pow_succ']; ring
      rw [Algebra.mul_smul_comm, hpow1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, hpow2, ← add_smul]
      congr 1
      have hsub1 : n + 2 - 2 * (r + 1) = (n + 1 - 2 * (r + 1)) + 1 := by omega
      have hsub2 : n - 2 * r = n + 2 - 2 * (r + 1) := by omega
      set d := n + 1 - 2 * (r + 1) with hd
      rw [hsub2, hsub1]
      have hfn2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfn1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfr1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfd1 : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn : (n : ℝ) = (d : ℝ) + 2 * (r : ℝ) + 1 := by
        have : n = d + 2 * r + 1 := by omega
        exact_mod_cast this
      have hpos1 : (0 : ℝ) < (r.factorial : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (d.factorial : ℝ) := by positivity
      have hpos3 : (0 : ℝ) < ((r : ℝ) + 1) := by positivity
      have hpos4 : (0 : ℝ) < ((d : ℝ) + 1) := by positivity
      rw [hfn2, hfn1, hfr1, hfd1]
      field_simp
      rw [hn]
      ring
    · have h2r : 2 * r = n := by omega
      have h2r_le : 2 * r ≤ n := by omega
      simp only [hle, hlt, h2r_le, ↓reduceIte, mul_zero, zero_add]
      have hpow : y * (y ^ r * x ^ (n - 2 * r)) =
          y ^ (r + 1) * x ^ (n + 2 - 2 * (r + 1)) := by
        have heq1 : n - 2 * r = 0 := by omega
        have heq2 : n + 2 - 2 * (r + 1) = 0 := by omega
        rw [heq1, heq2, pow_succ']; ring
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hpow]
      congr 1
      have heq1 : n - 2 * r = 0 := by omega
      have heq2 : n + 2 - 2 * (r + 1) = 0 := by omega
      rw [heq1, heq2]
      have hfn2 : ((n + 2).factorial : ℝ) =
          ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfr1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnr : (n : ℝ) + 2 = 2 * ((r : ℝ) + 1) := by
        have : n + 2 = 2 * (r + 1) := by omega
        exact_mod_cast this
      have hpos1 : (0 : ℝ) < (r.factorial : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((r : ℝ) + 1) := by positivity
      rw [hfn2, hfr1, hnr]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
      field_simp
  · have hlt : ¬ 2 * (r + 1) ≤ n + 1 := by omega
    have h2r : ¬ 2 * r ≤ n := by omega
    simp [hle, hlt, h2r]

private lemma derivative_kampeDeFerietHermite_two (k : ℕ) (x y : ℝ) :
    d⁄dX (kampeDeFerietHermite 2 (k + 1) (C x + C (2 * y) * X) (C y)) =
      ((2 * (k + 1) : ℝ) • C y) *
        kampeDeFerietHermite 2 k (C x + C (2 * y) * X) (C y) := by
  let u : PowerSeries ℝ := C x + C (2 * y) * X
  let v : PowerSeries ℝ := C y
  change d⁄dX (kampeDeFerietHermite 2 (k + 1) u v) =
    ((2 * (k + 1) : ℝ) • v) * kampeDeFerietHermite 2 k u v
  have hdu : d⁄dX u = (2 : ℝ) • v := by
    simp [u, v, Derivation.leibniz, derivative_C, derivative_X, Algebra.smul_def]
  have hdv : d⁄dX v = 0 := derivative_C
  rw [kampeDeFerietHermite_two_eq_sum_ite (k + 1) (k + 2) (by omega),
    kampeDeFerietHermite_two_eq_sum_ite k (k + 2) (by omega),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hdvpow : d⁄dX (v ^ r) = 0 := by
    change d⁄dX ((C y) ^ r) = 0
    rw [← map_pow]
    exact derivative_C
  by_cases h2r : 2 * r ≤ k
  · have h2r1 : 2 * r ≤ k + 1 := by omega
    simp only [h2r, h2r1, ↓reduceIte]
    have hsub : k + 1 - 2 * r = (k - 2 * r) + 1 := by omega
    rw [d⁄dX.map_smul, Derivation.leibniz, hdvpow, smul_zero, add_zero, smul_eq_mul, hsub,
      derivative_pow, Nat.add_sub_cancel, hdu, smul_mul_assoc, mul_smul_comm,
      Algebra.mul_smul_comm, smul_smul, Algebra.mul_smul_comm, smul_smul]
    have hpow : v ^ r * (((k - 2 * r + 1 : ℕ) : PowerSeries ℝ) *
        u ^ (k - 2 * r) * v) =
        (((k - 2 * r + 1 : ℕ) : ℝ)) • (v * (v ^ r * u ^ (k - 2 * r))) := by
      rw [Algebra.smul_def]
      simp only [PowerSeries.algebraMap_eq, map_natCast]
      ring
    rw [hpow, smul_smul]
    congr 1
    set d := k - 2 * r with hd
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfd1 : ((d + 1).factorial : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos1 : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (d.factorial : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < ((d : ℝ) + 1) := by positivity
    rw [hfk1, hfd1]
    push_cast
    field_simp
  · by_cases h2r1 : 2 * r ≤ k + 1
    · have heq : k + 1 - 2 * r = 0 := by omega
      simp only [h2r, h2r1, ↓reduceIte, heq, pow_zero, mul_one, mul_zero]
      rw [d⁄dX.map_smul, hdvpow, smul_zero]
    · simp [h2r, h2r1]

private lemma derivative_exp_quad (x y : ℝ) :
    d⁄dX (((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ)) =
      (C x + C (2 * y) * X) *
        ((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) := by
  have hsub : HasSubst (C x * X + C y * X ^ 2 : PowerSeries ℝ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [derivative_subst hsub, derivative_exp]
  have hd : d⁄dX (C x * X + C y * X ^ 2 : PowerSeries ℝ) = C x + C (2 * y) * X := by
    simp [Derivation.leibniz, derivative_C, derivative_X, map_mul, map_ofNat]
    ring
  rw [hd, mul_comm]

private lemma derivative_hermiteShift (k : ℕ) (x y : ℝ) :
    d⁄dX ((((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) *
        kampeDeFerietHermite 2 k (C x + C (2 * y) * X) (C y))) =
      ((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) *
        kampeDeFerietHermite 2 (k + 1) (C x + C (2 * y) * X) (C y) := by
  let E : PowerSeries ℝ := (exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ)
  let u : PowerSeries ℝ := C x + C (2 * y) * X
  let v : PowerSeries ℝ := C y
  change d⁄dX (E * kampeDeFerietHermite 2 k u v) = E * kampeDeFerietHermite 2 (k + 1) u v
  cases k with
  | zero =>
      rw [kampeDeFerietHermite_zero, kampeDeFerietHermite_two_one, mul_one, derivative_exp_quad,
        mul_comm]
  | succ m =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_exp_quad,
        derivative_kampeDeFerietHermite_two, kampeDeFerietHermite_two_add_two]
      ring

private lemma coeff_exp_quad (p : ℕ) (x y : ℝ) :
    coeff p ((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) =
      kampeDeFerietHermite 2 p x y / (p.factorial : ℝ) := by
  let E : PowerSeries ℝ := (exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ)
  change coeff p E = kampeDeFerietHermite 2 p x y / (p.factorial : ℝ)
  have hE0 : coeff 0 E = 1 := by
    have hsub0 : constantCoeff (C x * X + C y * X ^ 2 : PowerSeries ℝ) = 0 := by simp
    have hsub : HasSubst (C x * X + C y * X ^ 2 : PowerSeries ℝ) :=
      HasSubst.of_constantCoeff_zero' hsub0
    have hone : subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) (1 : PowerSeries ℝ) = 1 := by
      rw [← coe_substAlgHom hsub, map_one]
    have hexp0 : constantCoeff (exp ℝ - 1) = 0 := by simp
    have hzero :
        constantCoeff ((exp ℝ - 1).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ)) = 0 :=
      constantCoeff_subst_eq_zero hsub0 (exp ℝ - 1) hexp0
    have heq : exp ℝ = 1 + (exp ℝ - 1) := by ring
    rw [coeff_zero_eq_constantCoeff]
    dsimp only [E]
    rw [heq, subst_add hsub, map_add, hone, hzero, add_zero, map_one]
  have hrec : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * coeff (q + 1) E =
      x * coeff q E + (if q = 0 then 0 else 2 * y * coeff (q - 1) E) := fun q => by
    have h := congr_arg (coeff q) (derivative_exp_quad x y)
    rw [coeff_derivative, mul_comm, ← Nat.cast_add_one] at h
    rw [h, add_mul, map_add, coeff_C_mul]
    congr 1
    cases q with
    | zero => simp [mul_assoc, coeff_C_mul]
    | succ m =>
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        simp [E]
  induction p using Nat.strong_induction_on with
  | ind p ih =>
      match p with
      | 0 =>
          rw [hE0, kampeDeFerietHermite_zero]
          simp
      | 1 =>
          have h1 : coeff 1 E = x := by simpa [hE0] using hrec 0
          rw [h1, kampeDeFerietHermite_two_one]
          simp
      | m + 2 =>
          have hm1 := ih (m + 1) (by omega)
          have hm0 := ih m (by omega)
          have h2 := hrec (m + 1)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at h2
          rw [hm1, hm0] at h2
          rw [kampeDeFerietHermite_two_add_two]
          have hfm2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hfm1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hpos1 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
          have hpos2 : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
          have hpos3 : (0 : ℝ) < ((m : ℝ) + 2) := by positivity
          push_cast at h2
          rw [hfm2, hfm1]
          simp only [smul_eq_mul]
          have h2' : ((m : ℝ) + 2) * coeff (m + 2) E =
              x * (kampeDeFerietHermite 2 (m + 1) x y / (((m : ℝ) + 1) * (m.factorial : ℝ))) +
                2 * y * (kampeDeFerietHermite 2 m x y / (m.factorial : ℝ)) := by
            rw [hfm1] at h2
            linarith
          field_simp at h2' ⊢
          linarith

private lemma coeff_hermiteShift (k p : ℕ) (x y : ℝ) :
    coeff p (((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) *
        kampeDeFerietHermite 2 k (C x + C (2 * y) * X) (C y)) =
      kampeDeFerietHermite 2 (p + k) x y / (p.factorial : ℝ) := by
  induction k generalizing p with
  | zero =>
      simpa [kampeDeFerietHermite_zero] using coeff_exp_quad p x y
  | succ k ih =>
      rw [← derivative_hermiteShift, coeff_derivative, ih (p + 1)]
      have hfp : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpos1 : (0 : ℝ) < (p.factorial : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((p : ℝ) + 1) := by positivity
      have hidx : p + 1 + k = p + (k + 1) := by omega
      rw [hidx, hfp]
      field_simp

private lemma coeff_hermiteShift_mul (k n : ℕ) (x y : ℝ) (F : PowerSeries ℝ) :
    coeff n ((((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) : PowerSeries ℝ) *
        kampeDeFerietHermite 2 k (C x + C (2 * y) * X) (C y)) * F) =
      ∑ r ∈ Finset.range (n + 1),
        kampeDeFerietHermite 2 (n - r + k) x y / ((n - r).factorial : ℝ) * coeff r F := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : n - (n - r) = r := Nat.sub_sub_self hrle
  have hsub' : n + 1 - 1 - r = n - r := by omega
  rw [hsub', hsub, coeff_hermiteShift]

/-- **Hermite-shifted Catalan-type polynomials as convolutions.** Write $H_n(x, y) = H^2_n(x, y)$
for the Kampé de Fériet polynomials. For a natural number $m$ and real numbers $\lambda, z$,
write $(1 - m t + z t^m)^{-\lambda}$ and $(1 - m z t + t^m)^{-\lambda}$ for the negative real
powers of the trinomials $1 - m t + z t^m$ and $1 - m z t + t^m$ with exponent $\lambda$ as
power series in $t$ (for $m \ge 1$ these are their expansions in powers of $t$), and let
$P^\lambda_{r,m}(z)$ and $h^\lambda_{r,m}(z)$ be their coefficients of $t^r$. For all natural
numbers $k, m, n$ and real numbers $\lambda, x, y, z$, as formal power series in $t$ (with
$e^{xt + yt^2}$ the exponential series and $H_k(x + 2yt, y)$ evaluated in power series), the
coefficient of $t^n$ in $e^{xt + yt^2} H_k(x + 2yt, y) (1 - m t + z t^m)^{-\lambda}$ is
$\sum_{r=0}^{n} H_{n-r+k}(x, y) P^\lambda_{r,m}(z) / (n - r)!$, and the coefficient of $t^n$
in $e^{xt + yt^2} H_k(x + 2yt, y) (1 - m z t + t^m)^{-\lambda}$ is
$\sum_{r=0}^{n} H_{n-r+k}(x, y) h^\lambda_{r,m}(z) / (n - r)!$.

These coefficients are the paper's $H^{k;\lambda}_{n,m}(x, y, z)$ and
$h^{k;\lambda}_{n,m}(x, y, z)$ (Definition 3, Equations (8) and (9)).

Source: M. A. Pathan and T. Usman, *Unified Catalan-Type Polynomials with Matrix
Formulations and Applications*, INTEGERS 26 (2026), Article A105, Theorem 2
(`integers-2026-A105-thm-2`). -/
public theorem coeff_hermiteShift_mul_trinomialNegPowSeries (k m n : ℕ)
    (lam x y z : ℝ) :
    let G : PowerSeries ℝ := ((exp ℝ).subst (C x * X + C y * X ^ 2 : PowerSeries ℝ) :
        PowerSeries ℝ) * kampeDeFerietHermite 2 k (C x + C (2 * y) * X) (C y)
    coeff n (G * trinomialNegPowSeries lam 1 m z m) =
        ∑ r ∈ Finset.range (n + 1), kampeDeFerietHermite 2 (n - r + k) x y /
          ((n - r).factorial : ℝ) * coeff r (trinomialNegPowSeries lam 1 m z m) ∧
      coeff n (G * trinomialNegPowSeries lam 1 (m * z) 1 m) =
        ∑ r ∈ Finset.range (n + 1), kampeDeFerietHermite 2 (n - r + k) x y /
          ((n - r).factorial : ℝ) * coeff r (trinomialNegPowSeries lam 1 (m * z) 1 m) :=
  ⟨coeff_hermiteShift_mul k n x y _, coeff_hermiteShift_mul k n x y _⟩

end

end MetaMathlibExt
