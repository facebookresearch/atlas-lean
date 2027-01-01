/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Inverse


/-!
# Hurwitz-normalized coefficients of the reciprocal of Sl

For `S` and `C` satisfying the theorem's hypotheses, the factorial-normalized coefficients of
`S ^ 2 * (1 + C + C ^ 2)⁻¹` lie in `ℤ[1/3]`. For even `n`, the symmetry of the differential
equations identifies the coefficient of `u^n` in this series with twice the coefficient of
`u^(n+1)` in `(Sl(u)/u)⁻¹`, which is `2 * D_n`. This module uses the identity at `n = 6m + 2`.

## Reference

Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 8
(`integers-2026-A112-lem-8`).
-/

namespace MetaMathlibExt

open PowerSeries Finset.HasAntidiagonal

private lemma reciprocal_sl_closure_third (x : ℚ)
    (hx : x ∈ Subring.closure ({(1 / 3 : ℚ)} : Set ℚ)) :
    ∃ (a : ℤ) (k : ℕ), x = a / 3 ^ k := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    refine ⟨1, 1, ?_⟩
    simpa using Set.mem_singleton_iff.mp hx
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, k, rfl⟩ := hx
    obtain ⟨b, l, rfl⟩ := hy
    refine ⟨a * 3 ^ l + b * 3 ^ k, k + l, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  | neg x _ hx =>
    obtain ⟨a, k, rfl⟩ := hx
    exact ⟨-a, k, by simp only [Int.cast_neg, neg_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, k, rfl⟩ := hx
    obtain ⟨b, l, rfl⟩ := hy
    refine ⟨a * b, k + l, ?_⟩
    simp [pow_add, div_mul_div_comm]

private lemma reciprocal_sl_regular_integrality (S C : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) (n : ℕ) :
    ∃ (a : ℤ) (k : ℕ), (n.factorial : ℚ) *
      coeff n (S ^ 2 * (1 + C + C ^ 2)⁻¹) = a / 3 ^ k := by
  let I := (1 + C + C ^ 2)⁻¹
  let A := Subring.closure ({S, C, I} : Set (PowerSeries ℚ))
  let B := Subring.closure ({(1 / 3 : ℚ)} : Set ℚ)
  have hSA : S ∈ A := Subring.subset_closure (by simp)
  have hCA : C ∈ A := Subring.subset_closure (by simp)
  have hIA : I ∈ A := Subring.subset_closure (by simp)
  have hDI : derivative I ∈ A := by
    dsimp only [I]
    rw [derivative_inv', map_add, map_add, derivative_one, derivative_pow, hC]
    simpa only [zero_add, Nat.reduceSub, pow_one] using
      A.mul_mem (A.neg_mem (A.pow_mem hIA 2))
        (A.add_mem (A.neg_mem (A.pow_mem hSA 2))
          (A.mul_mem (A.mul_mem (by simp) hCA)
            (A.neg_mem (A.pow_mem hSA 2))))
  have hD : Set.MapsTo (derivative (R := ℚ)) (A : Set _) A := by
    intro F hF
    change derivative F ∈ A
    induction hF using Subring.closure_induction with
    | mem F hF =>
      rcases Set.mem_insert_iff.mp hF with rfl | hF
      · exact hS ▸ A.pow_mem hCA 2
      rcases Set.mem_insert_iff.mp hF with rfl | hF
      · exact hC ▸ A.neg_mem (A.pow_mem hSA 2)
      simpa only [Set.mem_singleton_iff.mp hF] using hDI
    | zero => simp
    | one => simp
    | add F G _ _ ihF ihG => simpa only [map_add] using A.add_mem ihF ihG
    | neg F _ ihF => simpa only [map_neg] using A.neg_mem ihF
    | mul F G hF hG ihF ihG =>
      simpa only [Derivation.leibniz, smul_eq_mul] using
        A.add_mem (A.mul_mem hF ihG) (A.mul_mem hG ihF)
  have hI0 : constantCoeff I = 1 / 3 := by
    simp [I, constantCoeff_inv, map_add, map_pow, hC0]
    norm_num
  have hconst : A ≤ B.comap constantCoeff := by
    apply Subring.closure_le.mpr
    intro F hF
    change constantCoeff F ∈ B
    rcases Set.mem_insert_iff.mp hF with rfl | hF
    · rw [hS0]
      exact B.zero_mem
    rcases Set.mem_insert_iff.mp hF with rfl | hF
    · rw [hC0]
      exact B.one_mem
    rw [Set.mem_singleton_iff.mp hF, hI0]
    exact Subring.subset_closure (by simp)
  apply reciprocal_sl_closure_third
  have h := hconst (hD.iterate n (A.mul_mem (A.pow_mem hSA 2) hIA))
  simpa only [Subring.mem_comap, constantCoeff_iterate_derivative] using h

private lemma reciprocal_sl_derivative_rescale (F : PowerSeries ℚ) :
    derivative (rescale (-1 : ℚ) F) = -rescale (-1 : ℚ) (derivative F) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, map_neg, pow_succ]
  ring

private lemma reciprocal_sl_unique (S C U V : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = S ^ 2)
    (hU : derivative U = V ^ 2) (hV : derivative V = U ^ 2)
    (hS0 : constantCoeff S = constantCoeff U)
    (hC0 : constantCoeff C = constantCoeff V) : S = U ∧ C = V := by
  have hcoeff (n : ℕ) : coeff n S = coeff n U ∧ coeff n C = coeff n V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using And.intro hS0 hC0
      | succ n =>
        have hsq (F G : PowerSeries ℚ) (h : ∀ i ≤ n, coeff i F = coeff i G) :
            coeff n (F ^ 2) = coeff n (G ^ 2) := by
          rw [pow_two, pow_two, coeff_mul, coeff_mul]
          apply Finset.sum_congr rfl
          intro p hp
          rw [h _ (antidiagonal.fst_le hp), h _ (antidiagonal.snd_le hp)]
        constructor
        · apply mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0)
          rw [← coeff_derivative, ← coeff_derivative, hS, hU]
          exact hsq C V fun i hi => (ih i (by omega)).2
        · apply mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0)
          rw [← coeff_derivative, ← coeff_derivative, hC, hV]
          exact hsq S U fun i hi => (ih i (by omega)).1
  exact ⟨PowerSeries.ext fun n => (hcoeff n).1, PowerSeries.ext fun n => (hcoeff n).2⟩

private lemma reciprocal_sl_cube_add (S C : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) : C ^ 3 + S ^ 3 = 1 := by
  apply PowerSeries.derivative.ext
  · simp only [map_add, derivative_pow, hS, hC, derivative_one]
    ring
  · simp [map_add, map_pow, hS0, hC0]

private lemma reciprocal_sl_symmetry (S C : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) :
    rescale (-1 : ℚ) S = -(S * C⁻¹) := by
  have hcube := reciprocal_sl_cube_add S C hS hC hS0 hC0
  have hCC : C * C⁻¹ = 1 := PowerSeries.mul_inv_cancel C (by simp [hC0])
  have hDS : derivative (S * C⁻¹) = C⁻¹ ^ 2 := by
    rw [Derivation.leibniz, derivative_inv', hS, hC, smul_eq_mul]
    linear_combination C⁻¹ ^ 2 * hcube - C ^ 2 * C⁻¹ * hCC
  have hDC : derivative C⁻¹ = (S * C⁻¹) ^ 2 := by
    rw [derivative_inv', hC]
    ring
  have hN (F : PowerSeries ℚ) :
      constantCoeff (rescale (-1 : ℚ) F) = constantCoeff F := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  have hP : derivative (-rescale (-1 : ℚ) S) = (rescale (-1 : ℚ) C) ^ 2 := by
    simp [reciprocal_sl_derivative_rescale, hS, map_pow]
  have hQ : derivative (rescale (-1 : ℚ) C) = (-rescale (-1 : ℚ) S) ^ 2 := by
    simp [reciprocal_sl_derivative_rescale, hC, map_pow]
  have h := (reciprocal_sl_unique (S * C⁻¹) C⁻¹ (-rescale (-1 : ℚ) S)
    (rescale (-1 : ℚ) C) hDS hDC hP hQ
    (by simp [map_mul, hN, hS0]) (by simp [constantCoeff_inv, hN, hC0])).1
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma reciprocal_sl_even_coeff (S C : PowerSeries ℚ)
    (hS : derivative S = C ^ 2) (hC : derivative C = -(S ^ 2))
    (hS0 : constantCoeff S = 0) (hC0 : constantCoeff C = 1) (m : ℕ) :
    coeff (6 * m + 2) (S ^ 2 * (1 + C + C ^ 2)⁻¹) =
      2 * coeff (6 * m + 3) (PowerSeries.mk fun n => coeff (n + 1) S)⁻¹ := by
  let T := PowerSeries.mk fun n => coeff (n + 1) S
  let A := T⁻¹
  let R := S ^ 2 * (1 + C + C ^ 2)⁻¹
  have hST : S = X * T := by
    simpa [T, hS0] using eq_X_mul_shift_add_const S
  have hT0 : constantCoeff T = 1 := by
    have h := congrArg (coeff (R := ℚ) 0) hS
    simpa [T, coeff_derivative, coeff_zero_eq_constantCoeff_apply, hC0] using h
  have hTA : T * A = 1 := PowerSeries.mul_inv_cancel T (by simp [hT0])
  have hTC : rescale (-1 : ℚ) T * C = T := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
    have h := reciprocal_sl_symmetry S C hS hC hS0 hC0
    rw [hST, map_mul, rescale_neg_one_X] at h
    have hCC : C * C⁻¹ = 1 := PowerSeries.mul_inv_cancel C (by simp [hC0])
    linear_combination -C * h + X * T * hCC
  have hAB : rescale (-1 : ℚ) A = C * A := by
    have hN : rescale (-1 : ℚ) T ≠ 0 := by
      intro h
      have hc := congrArg (coeff (R := ℚ) 0) h
      simp [coeff_rescale, coeff_zero_eq_constantCoeff_apply, hT0] at hc
    apply mul_left_cancel₀ hN
    calc
      rescale (-1 : ℚ) T * rescale (-1 : ℚ) A = 1 := by
        simpa only [map_mul, map_one] using congrArg (rescale (-1 : ℚ)) hTA
      _ = rescale (-1 : ℚ) T * (C * A) := by rw [← mul_assoc, hTC, hTA]
  have hcube := reciprocal_sl_cube_add S C hS hC hS0 hC0
  have hHI : (1 + C + C ^ 2) * (1 + C + C ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by norm_num [map_add, map_pow, hC0])
  have hRT : X * R * T = 1 - C := by
    dsimp only [R]
    calc
      X * (S ^ 2 * (1 + C + C ^ 2)⁻¹) * T = S ^ 3 * (1 + C + C ^ 2)⁻¹ := by
        rw [hST]
        ring
      _ = 1 - C := by
        linear_combination (1 + C + C ^ 2)⁻¹ * hcube - (C - 1) * hHI
  have hR : X * R = A - rescale (-1 : ℚ) A := by
    rw [hAB]
    calc
      X * R = (X * R * T) * A := by rw [mul_assoc, hTA, mul_one]
      _ = (1 - C) * A := by rw [hRT]
      _ = A - C * A := by ring
  have h := congrArg (coeff (R := ℚ) (6 * m + 3)) hR
  have hsign : (-1 : ℚ) ^ (6 * m + 3) = -1 := by
    rw [show 6 * m + 3 = 2 * (3 * m + 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  simpa [R, A, T, map_sub, coeff_rescale, hsign,
    show 6 * m + 3 = (6 * m + 2) + 1 by omega, two_mul] using h


/-- **The Hurwitz-normalized coefficients of 1/Sl.** Let $\mathrm{Sl}, \mathrm{Cl}$ be formal power
series in $\mathbb{Q}[[u]]$ with $\mathrm{Sl}' = \mathrm{Cl}^2$, $\mathrm{Cl}' = -\mathrm{Sl}^2$,
$\mathrm{Sl}(0) = 0$ and $\mathrm{Cl}(0) = 1$. Write $\mathrm{Sl}(u) = u\,S_0(u)$ with
$S_0 \in \mathbb{Q}[[u]]$, and let $D_n$ be the coefficient of $u^{n+1}$ in $S_0^{-1}$, so that
$1/\mathrm{Sl}(u) = 1/u + \sum_{n \ge 0} D_n u^n$. Then for every $m \ge 0$ the number
$2\,(6m + 2)!\,D_{6m+2}$ lies in $\mathbb{Z}[1/3]$, that is, it equals $a/3^k$ for some
$a \in \mathbb{Z}$ and $k \ge 0$.

The four conditions determine $\mathrm{Sl}$ and $\mathrm{Cl}$ uniquely: they are the Taylor series
at $0$ of the Eisenstein elliptic functions of the source.

Source: Akihiro Goto, *Congruence Relations Connecting Tate-Shafarevich Groups with
Bernoulli-Hurwitz Numbers by Elliptic Gauss Sums in the Eisenstein Integers Case*, INTEGERS 26
(2026), Article A112, Lemma 8
(`integers-2026-A112-lem-8`). -/
public theorem two_mul_factorial_coeff_inv_sl_mem_int_inv_three (S C : PowerSeries ℚ)
    (hS : PowerSeries.derivative (R := ℚ) S = C ^ 2)
    (hC : PowerSeries.derivative (R := ℚ) C = -(S ^ 2))
    (hS0 : PowerSeries.constantCoeff S = 0) (hC0 : PowerSeries.constantCoeff C = 1) (m : ℕ) :
    ∃ (a : ℤ) (k : ℕ), 2 * ((6 * m + 2).factorial : ℚ) *
      PowerSeries.coeff (6 * m + 3) (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) S)⁻¹ =
        a / 3 ^ k
    := by
  obtain ⟨a, k, ha⟩ := reciprocal_sl_regular_integrality S C hS hC hS0 hC0 (6 * m + 2)
  refine ⟨a, k, ?_⟩
  rw [reciprocal_sl_even_coeff S C hS hC hS0 hC0 m] at ha
  calc
    2 * ((6 * m + 2).factorial : ℚ) *
        coeff (6 * m + 3) (PowerSeries.mk fun n => coeff (n + 1) S)⁻¹ =
        ((6 * m + 2).factorial : ℚ) *
          (2 * coeff (6 * m + 3) (PowerSeries.mk fun n => coeff (n + 1) S)⁻¹) := by ring
    _ = a / 3 ^ k := ha


end MetaMathlibExt
