/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.EvenOrthogonalWronskian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace EvenOrthogonalWronskianTest
open Polynomial Polynomial.OrthogonalWronskian MetaMathlibExt Matrix Finset Set
open scoped Polynomial Interval

-- Construct the monic Legendre family from the uniform weight rather than assuming its existence.

private lemma family (k : ℕ) : ∃! p : ℝ[X], p.IsMonicOfDegree k ∧ ∀ j < k,
    (∫ t in (-1: ℝ)..1, t ^ j * p.eval t) = 0 := by
  simpa using existsUnique_monic_orthogonal (a := -1) (b := 1) (w := fun _ ↦ 1) (by norm_num)
    continuousOn_const (fun _ _ ↦ zero_lt_one) k

private noncomputable def P (k : ℕ) : ℝ[X] := (family k).exists.choose

private lemma mon (k : ℕ) : (P k).IsMonicOfDegree k := (family k).exists.choose_spec.1

private lemma orth (k j : ℕ) (h : j < k) : (∫ t in (-1: ℝ)..1, t ^ j * (P k).eval t * 1) = 0 := by
  simpa [P] using (family k).exists.choose_spec.2 j h

private lemma fourth_moment (x : ℝ) : (∫ t in (-1: ℝ)..1,
  (t - x) ^ 4) = 2 * x ^ 4 + 4 * x ^ 2 + 2 / 5 := by
  have eq (t : ℝ) : (t - x) ^ 4 = t ^ 4 - (4 * x) * t ^ 3 + (6 * x ^ 2) * t ^ 2 -
    (4 * x ^ 3) * t + x ^ 4 := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub] <;> try (apply Continuous.intervalIntegrable; fun_prop)
  have lin : (∫ t in (-1: ℝ)..1, (4 * x ^ 3) * t) = 0 := by
    rw [intervalIntegral.integral_const_mul (4 * x ^ 3) (fun t : ℝ ↦ t), integral_id]; norm_num
  rw [lin]
  simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num; ring

-- Four successive polynomials, starting in degree one, with the 0!1!2!3! factor intact.
example (x : ℝ) : (polynomialWronskian (fun i : Fin 4 ↦ P (1 + i.val))).eval x =
    12 * (x ^ 4 + 2 * x ^ 2 + 1 / 5) := by
  have eq := wronskian_hankel_identity (a := -1) (b := 1) (w := fun _ ↦ 1) (by norm_num)
    continuousOn_const P mon orth 1 2 x
  norm_num [det_fin_one, momentHankel, Fin.prod_univ_succ, Nat.factorial, fourth_moment] at eq
  linear_combination eq / 2

-- A nonconstant positive weight, away from its support, still gives strict positivity.
example : let w : ℝ → ℝ := fun t ↦ 1 + t
    ∃ P : ℕ → ℝ[X], (∀ k, (P k).IsMonicOfDegree k) ∧
      (∀ k j, j < k → (∫ t in (0: ℝ)..1, t ^ j * (P k).eval t * w t) = 0) ∧
      0 < (polynomialWronskian (fun i : Fin 6 ↦ P (3 + i.val))).eval (-5) := by
  intro w
  have cw : ContinuousOn w (Icc 0 1) := (continuous_const.add continuous_id).continuousOn
  have pw (t) (ht : t ∈ Icc (0: ℝ) 1) : 0 < w t := by dsimp [w]; linarith [ht.1]
  have ex (k) := existsUnique_monic_orthogonal (a := 0) (b := 1) zero_lt_one cw pw k
  choose Q hQ using fun k ↦ (ex k).exists
  exact ⟨Q, fun k ↦ (hQ k).1, fun k ↦ (hQ k).2, even_wronskian_pos zero_lt_one cw pw Q
    (fun k ↦ (hQ k).1) (fun k ↦ (hQ k).2) 3 3 (-5)⟩

-- For n=0 the two moment determinants are empty, and only the factorial constant remains.
example (x : ℝ) : (polynomialWronskian (fun i : Fin 4 ↦ P i.val)).eval x = 12 := by
  have eq := wronskian_hankel_identity (a := -1) (b := 1) (w := fun _ ↦ 1) (by norm_num)
    continuousOn_const P mon orth 0 2 x
  norm_num [Fin.prod_univ_succ, Nat.factorial] at eq; exact eq

example (n : ℕ) (x : ℝ) : (polynomialWronskian (fun i : Fin 0 ↦ P (n + i.val))).eval x = 1 := by
  let M : Matrix (Fin 0) (Fin 0) ℝ[X] := Matrix.of fun i j ↦ derivativeFinsupp (P (n + i.val)) j.val
  change M.det.eval x = 1; rw [show M.det = 1 from Matrix.det_isEmpty]; simp

end EvenOrthogonalWronskianTest
