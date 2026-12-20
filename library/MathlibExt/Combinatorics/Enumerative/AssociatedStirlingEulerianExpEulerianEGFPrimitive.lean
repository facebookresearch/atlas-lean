/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.GeneralizedEulerianGamma


/-!
# Primitive of the Eulerian generating function

A formal exponential is characterized by its derivative and constant coefficient.
The generalized Eulerian series gives the Eulerian differential identity at every rational x
other than 1 and -1. Since these are infinitely many points, the identity holds in ℚ[X], and
specializing X extends it to every commutative rational algebra, giving the exponential of
the normalized Eulerian primitive.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their q-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Corollary 13.
-/

namespace MetaMathlibExt

@[expose] public section

open PowerSeries

private theorem map_eulerian {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (f : R →ₐ[ℚ] S) (x : R) :
    map f.toRingHom (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) (f x) 1 := by
  ext n
  simp [coeff_permExcedanceCycleEGF, Algebra.smul_def]

private theorem map_derivative {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : PowerSeries R) :
    map f (derivative A) = derivative (map f A) := by
  ext n
  simp [coeff_derivative]

private theorem derivative_rescale_exp (x : ℚ) :
    derivative (rescale x (exp ℚ)) = C x * rescale x (exp ℚ) := by
  ext n
  have h := congrArg (coeff n) (derivative_exp ℚ)
  simp only [coeff_derivative] at h
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul, pow_succ]
  rw [mul_assoc, h]
  ring

private theorem eulerian_eq_generalized (x : ℚ) (hx : x ≠ 1) (hx' : x + 1 ≠ 0) :
    permExcedanceCycleEGF (fun _ _ => True) x 1 =
      generalizedEulerianSeries 1 (x + 1)⁻¹ x 1 := by
  ext n
  have h := generalizedEulerianP_eq_sum_perm 1 (x + 1)⁻¹ x 1 hx n
  have hw (w : Equiv.Perm (Fin n)) :
      (1 : ℚ) ^ cycleQuotientCount w * (x + 1)⁻¹ ^ Fintype.card (Function.fixedPoints w) *
        x ^ excedanceCount n w * 1 ^ excedanceCount n w⁻¹ *
        (x + 1) ^ Fintype.card (Function.fixedPoints w) = x ^ excedanceCount n w := by
    simp only [one_pow, one_mul, mul_one]
    calc
      _ = x ^ excedanceCount n w *
        ((x + 1)⁻¹ * (x + 1)) ^ Fintype.card (Function.fixedPoints w) := by
          rw [mul_pow]; ring
      _ = _ := by simp [hx']
  simp only [hw, generalizedEulerianP] at h
  rw [coeff_permExcedanceCycleEGF]
  simp only [Finset.filter_true, one_pow, mul_one]
  rw [← h, smul_eq_mul]
  field_simp

private theorem eulerian_derivative_rat (x : ℚ) (hx : x ≠ 1) (hx' : x + 1 ≠ 0) :
    derivative (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        (C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1)) := by
  rw [eulerian_eq_generalized x hx hx']
  let B := generalizedEulerianSeries 1 (x + 1)⁻¹ x 1
  let L := exp ℚ
  let H := rescale x (exp ℚ)
  let D := C x * L - H
  let K := C (x - 1) * L
  have hL0 : constantCoeff L = 1 := constantCoeff_exp
  have hH0 : constantCoeff H = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [H, coeff_rescale]
  have hD0 : constantCoeff D ≠ 0 := by
    simpa [D, hL0, hH0, sub_eq_zero] using hx
  have hDunit : IsUnit D := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hD0)
  have hBD : B * D = K := by
    dsimp only [B, generalizedEulerianSeries]
    simp only [map_one, one_mul]
    have hb : binomialSeries ℚ (1 : ℚ) = 1 + X := by
      simpa using (binomialSeries_nat (R := ℚ) (A := ℚ) 1)
    rw [hb]
    simp only [rescale_one, RingHom.id_apply]
    change subst (C (x - 1) * D⁻¹ - 1) (1 + X) *
      rescale ((x + 1) * 1 * (x + 1)⁻¹) L * D = K
    have hh : HasSubst (C (x - 1) * D⁻¹ - 1) := by
      apply HasSubst.of_constantCoeff_zero'
      simp [D, hL0, hH0, sub_ne_zero.mpr hx]
    have hscale : (x + 1) * 1 * (x + 1)⁻¹ = 1 := by field_simp
    have h1 : subst (C (x - 1) * D⁻¹ - 1) (1 : PowerSeries ℚ) = 1 := by
      rw [← coe_substAlgHom hh, map_one]
    have hX : subst (C (x - 1) * D⁻¹ - 1) (X : PowerSeries ℚ) =
        C (x - 1) * D⁻¹ - 1 := PowerSeries.subst_X hh
    simp only [hscale, rescale_one, RingHom.id_apply, subst_add hh, h1, hX]
    have hsum : 1 + (C (x - 1) * D⁻¹ - 1) = C (x - 1) * D⁻¹ := by ring
    rw [hsum]
    change (C (x - 1) * D⁻¹) * L * D = C (x - 1) * L
    calc
      _ = C (x - 1) * L * (D⁻¹ * D) := by ring
      _ = _ := by rw [PowerSeries.inv_mul_cancel D hD0, mul_one]
  have hK : derivative K = K := by simp [K, L, Derivation.leibniz, smul_eq_mul, derivative_exp]
  have hD : derivative D = C x * L - C x * H := by
    simp [D, L, H, Derivation.leibniz, smul_eq_mul, derivative_exp, derivative_rescale_exp]
  have hrel : derivative B * D + B * derivative D = B * D := by
    have h := congrArg derivative hBD
    rw [Derivation.leibniz, hK] at h
    change B * derivative D + D * derivative B = K at h
    rw [← hBD] at h
    simpa only [mul_comm, add_comm] using h
  apply hDunit.mul_right_cancel
  rw [hD] at hrel
  change derivative B * D = (B * (C x * B - C (x - 1))) * D
  have hc : C (x - 1) = C x - 1 := by simp
  dsimp only [K] at hBD
  rw [hc] at hBD ⊢
  dsimp only [D] at hrel ⊢
  linear_combination hrel - C x * B * hBD

private theorem eulerian_derivative_polynomial :
    derivative (permExcedanceCycleEGF (fun _ _ => True) (Polynomial.X : Polynomial ℚ) 1) =
      permExcedanceCycleEGF (fun _ _ => True) (Polynomial.X : Polynomial ℚ) 1 *
        (C Polynomial.X * permExcedanceCycleEGF (fun _ _ => True) Polynomial.X 1 -
          C (Polynomial.X - 1)) := by
  let A := permExcedanceCycleEGF (fun _ _ => True) (Polynomial.X : Polynomial ℚ) 1
  let D := derivative A - A * (C Polynomial.X * A - C (Polynomial.X - 1))
  suffices h : D = 0 by exact sub_eq_zero.mp h
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.range fun k : ℕ => (k : ℚ) + 2).Infinite :=
    Set.infinite_range_of_injective fun a b h => Nat.cast_injective (add_right_cancel h)
  apply hinf.mono
  rintro _ ⟨k, rfl⟩
  have hx : (k : ℚ) + 2 ≠ 1 := by
    have hp : 0 < (k : ℚ) + 1 := by positivity
    intro h
    have he : (k : ℚ) + 1 = 0 := by linear_combination h
    exact ne_of_gt hp he
  have hx' : (k : ℚ) + 2 + 1 ≠ 0 := by positivity
  have h := eulerian_derivative_rat ((k : ℚ) + 2) hx hx'
  have hm := map_eulerian (Polynomial.aeval ((k : ℚ) + 2)) Polynomial.X
  simp only [Polynomial.aeval_X] at hm
  have heval : (Polynomial.aeval ((k : ℚ) + 2) : Polynomial ℚ →ₐ[ℚ] ℚ).toRingHom
      Polynomial.X = (k : ℚ) + 2 := Polynomial.aeval_X _
  have hmap : map (Polynomial.aeval ((k : ℚ) + 2)).toRingHom D = 0 := by
    simp only [D, A, map_sub, map_mul, map_derivative, map_C, hm,
      heval, map_sub, map_one, h, sub_self]
  have hc := congrArg (coeff n) hmap
  change (Polynomial.aeval ((k : ℚ) + 2)) (coeff n D) = 0 at hc
  change Polynomial.eval ((k : ℚ) + 2) (coeff n D) = 0
  simpa only [Polynomial.coe_aeval_eq_eval] using hc

private theorem eulerian_derivative {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    derivative (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        (C x * permExcedanceCycleEGF (fun _ _ => True) x 1 - C (x - 1)) := by
  have h := congrArg (map (Polynomial.aeval x).toRingHom) eulerian_derivative_polynomial
  have hm := map_eulerian (Polynomial.aeval x) Polynomial.X
  simp only [Polynomial.aeval_X] at hm
  have heval : (Polynomial.aeval x : Polynomial ℚ →ₐ[ℚ] R).toRingHom Polynomial.X = x :=
    Polynomial.aeval_X _
  simpa only [map_derivative, map_mul, map_sub, map_C, hm,
    heval, map_sub, map_one] using h

private theorem exp_subst_eq_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (F A : PowerSeries R) (hF0 : PowerSeries.constantCoeff F = 0)
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hA : PowerSeries.derivative A = A * PowerSeries.derivative F) :
    PowerSeries.subst F (PowerSeries.exp R) = A := by
  let := HasUniqueDiv.of_module_rat R
  let B := PowerSeries.subst F (PowerSeries.exp R)
  let E := PowerSeries.subst (-F) (PowerSeries.exp R)
  have hneg : PowerSeries.constantCoeff (-F) = 0 := by simp [hF0]
  have hB : PowerSeries.derivative B = B * PowerSeries.derivative F := by
    dsimp [B]
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0),
      PowerSeries.derivative_exp]
  have hE : PowerSeries.derivative E = - (E * PowerSeries.derivative F) := by
    dsimp [E]
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hneg),
      PowerSeries.derivative_exp, map_neg, mul_neg]
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp only [B]
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF0,
      PowerSeries.constantCoeff_exp, map_one]
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    dsimp only [E]
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hneg,
      PowerSeries.constantCoeff_exp, map_one]
  have hAE : A * E = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, hA, hE, PowerSeries.derivative_one]
      simp only [smul_eq_mul]
      ring
    · simp [hA0, hE0]
  have hBE : B * E = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, hB, hE, PowerSeries.derivative_one]
      simp only [smul_eq_mul]
      ring
    · simp [hB0, hE0]
  change B = A
  calc
    B = B * (A * E) := by rw [hAE, mul_one]
    _ = A * (B * E) := by ring
    _ = A := by rw [hBE, mul_one]

/-- **Primitive of the Eulerian generating function.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x \in R$, and work with formal power series in $u$ over $R$. For a
permutation $\sigma$ write $e(\sigma)$ for its number of excedances (points $i$ with
$\sigma(i) > i$), let $S_n$ be the set of permutations of $\{0, \dots, n-1\}$, and let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$. If $P(u)$ is a formal power
series in $u$ over $R$ with zero constant term whose derivative is $A(x,u)$, then
$\exp\bigl(x P(u) - (x-1)u\bigr) = A(x,u)$.

This is the paper's $P(x,u) = (\ln A(x,u) + u(x-1))/x$ with the division by $x$ cleared and the
logarithm exponentiated.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 13 (`jis-2025-25.5.7-cor-13`). -/
public theorem exp_eulerianEGF_primitive {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (P : PowerSeries R) (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : PowerSeries.derivative (R := R) P = permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.subst (PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1
    := by
  let A := permExcedanceCycleEGF (fun _ _ => True) x 1
  let F := PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X
  have hF0 : PowerSeries.constantCoeff F = 0 := by simp [F, hP0]
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_zero_permExcedanceCycleEGF_true x (1 : R)
  have hF : PowerSeries.derivative F = PowerSeries.C x * A - PowerSeries.C (x - 1) := by
    simp [F, Derivation.leibniz, hP, A, smul_eq_mul]
  exact exp_subst_eq_of_derivative F A hF0 hA0 (by
    rw [hF]
    exact eulerian_derivative x)

end

end MetaMathlibExt
