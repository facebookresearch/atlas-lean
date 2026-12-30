/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.KernelUCB

/-!
# Tests for kernel UCB

* One action played again and again, with $k(a, a) = c \ge 0$ and $\lambda > 0$: after $t$ plays the
  width is $\sigma_t^2(a) = c \lambda / (\lambda + t c)$.
* The kernel $1\{x = x'\}$ on finitely many arms, with $\lambda > 0$: after $t$ rounds the width of
  an arm $a$ played $n_t(a)$ times is $\lambda / (\lambda + n_t(a))$, the widths of the usual upper
  confidence bounds.
* Two arms of mean rewards `1` and `0`, one round in which the wrong arm is played, estimates `0`
  and radius `1`: all the hypotheses of the regret bound hold.
-/

open Finset Matrix Cslib.MachineLearning.GaussianProcessRegression
  Cslib.MachineLearning.Bandit.KernelUCB

attribute [local simp] InfiniteWord.initial

namespace CSLibExtTest.MachineLearning.Bandit.KernelUCB

-- The width from a solution `w` of `(K_t + λ I) w = k_t(y)`.
private lemma width_of_solve {X : Type*} {k : X → X → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : ℕ → X} {t : ℕ} (hK : (kernelMatrix k (points x t) (points x t)).PosSemidef) (y : X)
    (w : Fin t → ℝ)
    (hw : (kernelMatrix k (points x t) (points x t) + lam • (1 : Matrix (Fin t) (Fin t) ℝ)) *ᵥ w =
      fun j : Fin t => k (x j) y) :
    width k lam x t y = k y y - (fun j : Fin t => k (x j) y) ⬝ᵥ w := by
  have hu := isUnit_det_kernelMatrix_add k (points x t) hK hlam
  unfold width
  rw [← hw, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- **One action.** If $\lambda > 0$, the same action $a$ is played in every round and $k(a, a) = c
\ge 0$, then after $t$ rounds its width is $c \lambda / (\lambda + t c)$. -/
theorem one_action {X : Type*} {k : X → X → ℝ} {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (a : X) (hk : k a a = c) (t : ℕ) :
    width k lam (fun _ => a) t a = c * lam / (lam + t * c) := by
  have hK : (kernelMatrix k (points (fun _ => a) t) (points (fun _ => a) t)).PosSemidef := by
    have e : kernelMatrix k (points (fun _ => a) t) (points (fun _ => a) t) =
        (of fun (_ : Fin t) (_ : Unit) => √c) * (of fun (_ : Fin t) (_ : Unit) => √c)ᴴ := by
      ext i j
      simp [kernelMatrix, points, hk, Matrix.mul_apply, Real.mul_self_sqrt hc]
    rw [e]
    exact posSemidef_self_mul_conjTranspose _
  have hden : 0 < lam + t * c := by positivity
  rw [width_of_solve hlam hK a (fun _ => c / (lam + t * c))]
  · simp only [hk, dotProduct, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · ext i
    simp only [mulVec, dotProduct, Matrix.add_apply, kernelMatrix, points, InfiniteWord.initial,
      InfiniteWord.factor, of_apply, hk,
      Matrix.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    field_simp
    ring

/-- **The kernel of equality on finitely many arms.** For the kernel $k(a, b) = 1\{a = b\}$ on a
finite set of arms and $\lambda > 0$, after the actions $x_0, \dots, x_{t-1}$ the width of an arm
$a$ played $n = |\{j < t : x_j = a\}|$ times is $\lambda / (\lambda + n)$. -/
theorem indicator_kernel {A : Type*} [Fintype A] [DecidableEq A] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → A) (t : ℕ) (a : A) :
    width (fun b c => if b = c then 1 else 0) lam x t a =
      lam / (lam + (univ.filter fun j : Fin t => x j = a).card) := by
  set n := (univ.filter fun j : Fin t => x j = a).card with hn
  set k : A → A → ℝ := fun b c => if b = c then 1 else 0 with hk
  have hK : (kernelMatrix k (points x t) (points x t)).PosSemidef := by
    have e : kernelMatrix k (points x t) (points x t) =
        (of fun (j : Fin t) (b : A) => if x j = b then (1 : ℝ) else 0) *
          (of fun (j : Fin t) (b : A) => if x j = b then (1 : ℝ) else 0)ᴴ := by
      ext i j
      simp [kernelMatrix, points, hk, Matrix.mul_apply]
    rw [e]
    exact posSemidef_self_mul_conjTranspose _
  have hden : 0 < lam + n := by positivity
  rw [width_of_solve hlam hK a (fun j => if x j = a then 1 / (lam + n) else 0)]
  · have h1 : ∀ j : Fin t, (if x j = a then (if x j = a then 1 / (lam + n) else 0) else 0 : ℝ) =
        if x j = a then 1 / (lam + n) else 0 := fun j => by split_ifs <;> rfl
    simp only [hk, dotProduct, ↓reduceIte, mul_ite, mul_zero, ite_mul, one_mul, zero_mul, h1]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, ← hn, nsmul_eq_mul]
    field_simp
    ring
  · ext i
    simp only [mulVec, dotProduct, Matrix.add_apply, kernelMatrix, points, InfiniteWord.initial,
      InfiniteWord.factor, zero_add, of_apply, hk, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      add_mul]
    rw [sum_add_distrib]
    have h2 : ∑ j : Fin t, (lam * if i = j then (1 : ℝ) else 0) *
        (if x j = a then 1 / (lam + n) else 0) = lam * if x i = a then 1 / (lam + n) else 0 := by
      rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    rw [h2]
    by_cases hi : x i = a
    · have h1 : ∀ j : Fin t, ((if x i = x j then (1 : ℝ) else 0) *
          if x j = a then 1 / (lam + n) else 0) = if x j = a then 1 / (lam + n) else 0 :=
        fun j => by by_cases hj : x j = a <;> simp [hi, hj]
      rw [sum_congr rfl fun j _ => h1 j]
      simp only [hi, ↓reduceIte]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, ← hn, nsmul_eq_mul]
      field_simp
      ring
    · have h1 : ∀ j : Fin t, ((if x i = x j then (1 : ℝ) else 0) *
          if x j = a then 1 / (lam + n) else 0) = 0 :=
        fun j => by
          by_cases hj : x j = a
          · have : x i ≠ x j := by rw [hj]; exact hi
            simp [this]
          · simp [hj]
      rw [sum_congr rfl fun j _ => h1 j]
      simp only [hi, ↓reduceIte, sum_const_zero, mul_zero, add_zero]

-- Two arms with the kernel `1{x = x'}`, mean rewards `1` and `0`, estimates `0` and radius `1`:
-- in one round the wrong arm is played, with regret `1`; the regret bound holds with `λ = κ = 1`.
example : ∃ B : ℝ, B = 2 * 1 * √(((1 : ℕ) : ℝ) * (1 / Real.log (1 + 1 / 1)) *
      Real.log (1 + (1 : ℝ)⁻¹ • kernelMatrix (fun b c : Bool => if b = c then (1 : ℝ) else 0)
        (points (fun _ => false) 1) (points (fun _ => false) 1)).det) ∧ 1 ≤ B := by
  refine ⟨_, rfl, ?_⟩
  have hw : ∀ a : Bool, width (fun b c : Bool => if b = c then (1 : ℝ) else 0) 1 (fun _ => false)
      0 a = 1 := fun a => by simp [width]
  have h := kernel_ucb_regret (k := fun b c : Bool => if b = c then (1 : ℝ) else 0) (lam := 1)
    (κ := 1) one_pos (x := fun _ => false) (T := 1)
    (by
      have e : kernelMatrix (fun b c : Bool => if b = c then (1 : ℝ) else 0)
          (points (fun _ => false) 1) (points (fun _ => false) 1) = 1 := by
        ext i j
        simp [kernelMatrix, points, Matrix.one_apply, Subsingleton.elim i j]
      rw [e]
      exact PosSemidef.one)
    (fun t _ => by simp) (f := fun a => if a then 1 else 0) (μ := fun _ _ => 0) (b := fun _ => 1)
    (fun _ _ => le_rfl) zero_le_one (xs := true)
    (fun t ht => by obtain rfl : t = 0 := by omega
                    simp [hw])
    (fun t ht => by obtain rfl : t = 0 := by omega
                    simp [hw])
    (fun t ht => by obtain rfl : t = 0 := by omega
                    simp [hw])
  simpa using h

end CSLibExtTest.MachineLearning.Bandit.KernelUCB
