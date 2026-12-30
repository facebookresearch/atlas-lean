/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import MathlibExt.NumberTheory.RFibonacciPolynomialSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A polynomial Pell lift of a nonzero integer -/

open Polynomial MetaMathlibExt

noncomputable section

namespace PellLift

variable {R : Type*} [CommRing R]

/-- **Quadratic quotient coordinates.** For a commutative ring $R$ and $d\in R$, the
$R$-algebra $R[r]/(r^2-d)$ is identified with the pairs $A+B\omega$ with $\omega^2=d$.
The class of $r$ corresponds to $\omega$. This equivalence is derived here. -/
@[expose] public def coordinates (d : R) :
    AdjoinRoot (X ^ 2 - C d) ≃ₐ[R] QuadraticAlgebra R d 0 := by
  let f : AdjoinRoot (X ^ 2 - C d) →ₐ[R] QuadraticAlgebra R d 0 :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) QuadraticAlgebra.omega (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, QuadraticAlgebra.omega_pow_two_eq_add,
        zero_smul, add_zero, Algebra.smul_def, mul_one]
      exact sub_self _)
  let g : QuadraticAlgebra R d 0 →ₐ[R] AdjoinRoot (X ^ 2 - C d) :=
    QuadraticAlgebra.lift ⟨AdjoinRoot.root _, by
      have h := AdjoinRoot.mk_self (f := X ^ 2 - C d)
      rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
      rw [zero_smul, add_zero, ← sq, Algebra.smul_def, mul_one]
      exact h⟩
  have hf : f (AdjoinRoot.root _) = QuadraticAlgebra.omega := AdjoinRoot.liftAlgHom_root ..
  have hg : g QuadraticAlgebra.omega = AdjoinRoot.root _ := by
    simp [g, QuadraticAlgebra.lift_apply_apply]
  exact AlgEquiv.ofAlgHom f g
    (QuadraticAlgebra.algHom_ext (by simp only [AlgHom.comp_apply, hg, hf, AlgHom.id_apply]))
    (AdjoinRoot.algHom_ext (by simp only [AlgHom.comp_apply, hf, hg, AlgHom.id_apply]))

/-- The class of $r$ in $R[r]/(r^2-d)$ maps to the generator with coordinates $(0,1)$. -/
public lemma to_root (d : R) :
    coordinates d (AdjoinRoot.root (X ^ 2 - C d)) = QuadraticAlgebra.omega := by
  simp [coordinates]

/-- The element with coordinates $(t,1)$ in the quadratic algebra with $\omega^2=t^2-1$. -/
@[expose] public def base (t : R) : QuadraticAlgebra R (t ^ 2 - 1) 0 := ⟨t, 1⟩

/-- In the quotient by $r^2-(t^2-1)$, the element $t+r$ has coordinates $(t,1)$. -/
public lemma coordinates_base (t : R) :
    coordinates (t ^ 2 - 1) (algebraMap R _ t + AdjoinRoot.root (X ^ 2 - C (t ^ 2 - 1))) =
      base t := by
  rw [map_add, AlgEquiv.commutes, to_root, base, QuadraticAlgebra.mk_eq_add_smul_omega, one_smul]

/-- **Second coordinate of a Pell power.** Over a commutative ring, the coefficient of
$\omega$ in $(t+\omega)^n$ with $\omega^2=t^2-1$ is the $n$th $1$-Fibonacci polynomial
at $(2t,-1)$, including $n=0$. This identification is derived here. -/
public theorem im_eq_rFibonacci (t : R) (n : ℕ) :
    (base t ^ n).im = rFibonacciPolynomial 1 (2 * t) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, QuadraticAlgebra.im_one, rFibonacciPolynomial_zero]
  | one =>
    rw [pow_one, rFibonacciPolynomial_succ_of_lt (r := 1) (n := 0) _ _ (by decide), pow_zero]
    rfl
  | more n ih ih' =>
    rw [rFibonacciPolynomial_succ_of_le (n := n + 1) _ _ (by omega), Nat.add_sub_cancel,
      ← ih, ← ih', pow_succ (base t) (n + 1), pow_succ (base t) n]
    simp [base]
    ring

private theorem congruences (t : R) (n : ℕ) :
    t - 1 ∣ (base t ^ n).re - 1 ∧ t - 1 ∣ (base t ^ n).im - (n : R) := by
  induction n with
  | zero => simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    rw [pow_succ (base t) n, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Nat.cast_succ]
    change t - 1 ∣ (base t ^ n).re * t + (t ^ 2 - 1) * (base t ^ n).im * 1 - 1 ∧
      t - 1 ∣ (base t ^ n).re * 1 + (base t ^ n).im * t + 0 * (base t ^ n).im * 1 - (n + 1 : R)
    refine ⟨⟨u * t + 1 + (t + 1) * (base t ^ n).im, ?_⟩, ⟨u + v * t + n, ?_⟩⟩
    · linear_combination t * hu
    · linear_combination hu + t * hv

/-- **An explicit polynomial Pell lift of a nonzero integer.** Let $F$ be a field of
characteristic zero, $T\in F[t]$ nonconstant and $N$ a nonzero integer. For $n=|N|$ and
$\varepsilon=\operatorname{sign}(N)=N/n$, the power $(T+r)^n$ in
$F[t,r]/(r^2-(T^2-1))$ has unique coordinates $A+rB$ given by the pair $(T,1)^n$.
Put $X=A$, $Y=\varepsilon B$, $V=N$ and $U=1/N$, viewing constants in $F[t]$.
Then $T-1$ divides $Y-N$. For the polynomial quotient $Z=(Y-N)/(T-1)$ one has
$X^2-(T^2-1)Y^2=1$, $Y-(T-1)Z=V$ and $VU=1$.

Source: A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and
W. Zhang, "Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of
(Non)Commutative Algebraic Geometry", Mathematics 8(10) (2020), article 1694,
doi:10.3390/math8101694, arXiv:2008.09788v2, Section 3.2.1, power expansion preceding equation
(3.26) and case (1) following Lemma 3.4, pp. 25–26 (not read; unverified). -/
public theorem lift {F : Type*} [Field F] [CharZero F] (T : F[X]) (ht : 0 < T.natDegree)
    (N : ℤ) (hne : N ≠ 0) :
    let n := N.natAbs
    let e := (N.sign : F[X])
    let p := base T ^ n
    let y := e * p.im
    coordinates (T ^ 2 - 1)
        ((algebraMap F[X] _ T + AdjoinRoot.root (X ^ 2 - C (T ^ 2 - 1))) ^ n) = p ∧
      T - 1 ∣ y - N ∧ p.re ^ 2 - (T ^ 2 - 1) * y ^ 2 = 1 ∧
      y - (T - 1) * ((y - N) / (T - 1)) = N ∧ (N : F[X]) * C ((N : F)⁻¹) = 1 := by
  intro n e p y
  have esq : e ^ 2 = 1 := by
    rcases hne.lt_or_gt with h | h
    · simp [e, Int.sign_eq_neg_one_of_neg h]
    · simp [e, Int.sign_eq_one_of_pos h]
  have en : e * (n : F[X]) = N := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : F[X])) (Int.sign_mul_natAbs N)
  have dv : T - 1 ∣ y - N := by
    have h := dvd_mul_of_dvd_right (congruences T n).2 e
    rw [mul_sub, en] at h
    exact h
  refine ⟨?_, dv, ?_, ?_, ?_⟩
  · rw [map_pow, coordinates_base]
  · have h0 : QuadraticAlgebra.norm (base T) = 1 := by
      simp [QuadraticAlgebra.norm_def, base]
      ring
    have h : QuadraticAlgebra.norm p = 1 := by
      rw [show p = base T ^ n from rfl, map_pow, h0, one_pow]
    rw [QuadraticAlgebra.norm_def] at h
    rw [show y = e * p.im from rfl, mul_pow, esq, one_mul]
    linear_combination h
  · have ht' : T - 1 ≠ 0 := sub_ne_zero.mpr fun he => by
      rw [he, natDegree_one] at ht
      exact (lt_irrefl _ ht)
    rw [EuclideanDomain.mul_div_cancel' ht' dv, sub_sub_cancel]
  · rw [← C_eq_intCast, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hne), map_one]

end PellLift
