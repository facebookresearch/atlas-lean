/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SelfPredictiveSteps
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for discrete steps of self-predictive learning and a learned latent model

* The swap of two states with the weights $1/2$, one feature and $\Phi = (2, 1)^\top$: the latent
  model $P = 4/5$ solves the normal equations, the step $1/2$ gives $\|\Phi\|^2 = 661/125$, and the
  step $1/2$ with the latent model learned at the rate $1$ gives
  $\Phi^\top \Phi - P P^\top = 581/125$.
* The identity transition with the latent model $1$: the representation does not move, and its rank
  stays the same.
* A run with latent models that solve the normal equations from a representation of full rank keeps
  the full rank. This example assumes the run: the normal equations and the steps at every $t$.
* Two states with the weights $1/2$ and all transition entries $1/2$, $\Phi = (1, -1)^\top$: the
  flow with $P = 0$ satisfies the hypotheses of the learned flow and does not move, and only
  $P = 0$ solves the normal equations.
* The same example with the rate $1$: the functions $\varphi(t) = 1/(2\sqrt{2e^t - 1})$ and
  $p(t) = \sqrt{e^t/(2e^t - 1)}$ satisfy $\varphi' = -p^2 \varphi$ and $p' = -2\varphi^2 p$ at every
  $t \ge 0$, with $\varphi(0) = 1/2$ and $p(0) = 1$; hence $\varphi(t)^2 \le e^{-t}/4$ for $t \ge 0$
  and $\varphi(t) \to 0$.
-/

namespace Cslib.MachineLearning.SelfPredictiveSteps

open Matrix Filter Topology

-- The swap of two states.
private abbrev swap : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s r => if s = r then 0 else 1

-- The weights `1/2`.
private noncomputable abbrev half : Fin 2 → ℝ := fun _ => 1 / 2

-- The representation `(2, 1)ᵀ`.
private abbrev rep0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun s _ => ![2, 1] s

-- The latent model `4/5`.
private noncomputable abbrev lat0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 4 / 5

private lemma normal_lat0 :
    rep0ᵀ * diagonal half * rep0 * lat0 = rep0ᵀ * diagonal half * swap * rep0 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Function.swap]

example : ((rep0 + (1 / 2 : ℝ) • ((-2 : ℝ) • (diagonal half * (rep0 * lat0 - swap * rep0) *
    lat0ᵀ)))ᵀ * (rep0 + (1 / 2 : ℝ) • ((-2 : ℝ) • (diagonal half * (rep0 * lat0 - swap * rep0) *
    lat0ᵀ)))) 0 0 = 661 / 125 := by
  rw [step_gram half swap rep0 lat0 normal_lat0 (1 / 2)]
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Function.swap]

example : let R := diagonal half * (rep0 * lat0 - swap * rep0)
    ((rep0 - (2 * (1 / 2 : ℝ)) • (R * lat0ᵀ))ᵀ * (rep0 - (2 * (1 / 2 : ℝ)) • (R * lat0ᵀ)) -
      (1 : ℝ)⁻¹ • ((lat0 - (2 * (1 / 2 : ℝ) * 1) • (rep0ᵀ * R)) *
        (lat0 - (2 * (1 / 2 : ℝ) * 1) • (rep0ᵀ * R))ᵀ)) 0 0 = 581 / 125 := by
  intro R
  rw [learned_model_step half swap rep0 lat0 one_ne_zero (1 / 2)]
  norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, Function.swap]

-- With the identity transition and the latent model `1`, the representation does not move.
example (d : Fin 2 → ℝ) (Φ₀ : Matrix (Fin 2) (Fin 1) ℝ) (α : ℕ → ℝ) (t : ℕ) :
    (fun _ : ℕ => Φ₀) t = Φ₀ ∧ Φ₀.rank ≤ ((fun _ : ℕ => Φ₀) t).rank := by
  have h := runs_never_collapse d 1 (fun _ => Φ₀) (fun _ => 1) α (fun _ => by simp)
    (fun _ => by simp)
  exact ⟨rfl, h.2.2.2.1 t⟩

-- A run with latent models that solve the normal equations keeps the full rank.
example (d : Fin 2 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) (Φ : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
    (P : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (α : ℕ → ℝ)
    (hP : ∀ t, (Φ t)ᵀ * diagonal d * Φ t * P t = (Φ t)ᵀ * diagonal d * T * Φ t)
    (hΦ : ∀ t, Φ (t + 1) =
      Φ t + α t • ((-2 : ℝ) • (diagonal d * (Φ t * P t - T * Φ t) * (P t)ᵀ)))
    (h0 : (Φ 0).rank = 1) (t : ℕ) : (Φ t).rank = 1 := by
  have h := (runs_never_collapse d T Φ P α hP hΦ).2.2.2.1 t
  have h1 := (Φ t).rank_le_card_width
  simp only [Fintype.card_fin] at h1
  omega

-- The representation `(1, -1)ᵀ`.
private abbrev rep1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun s _ => (1 : ℝ) * ![1, -1] s

-- The flow with `P = 0` from `(1, -1)ᵀ` satisfies the hypotheses of the learned flow.
example (t : ℝ) (ht : 0 ≤ t) : rep1ᵀ * rep1 - (1 : ℝ)⁻¹ • ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ) =
    rep1ᵀ * rep1 - (1 : ℝ)⁻¹ • ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ) := by
  obtain ⟨hv, -, -, hzero⟩ := learned_model_can_collapse one_pos
  exact (learned_model_flow (fun _ : Fin 2 => (1 : ℝ) / 2)
    (Matrix.of fun _ _ => (1 : ℝ) / 2) one_pos (fun _ => rep1)
    (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun τ _ s i => by
      have e := congrFun (congrFun (hzero 1) s) i
      rw [e]
      exact hasDerivAt_const τ _)
    (fun τ _ i j => by
      have e := congrFun (congrFun (hv 1 0).2 i) j
      simp only [Matrix.of_apply, mul_zero] at e
      have e' : (0 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ => (0 : ℝ) := by
        ext a b
        simp
      rw [e', e]
      exact hasDerivAt_const τ _)).1 t ht

-- For the representation `(1, -1)ᵀ`, only `P = 0` solves the normal equations.
example (Q : Matrix (Fin 1) (Fin 1) ℝ) :
    (Matrix.of fun s (_ : Fin 1) => (1 : ℝ) * ![1, -1] s)ᵀ *
        diagonal (fun _ : Fin 2 => (1 : ℝ) / 2) *
        (Matrix.of fun s (_ : Fin 1) => (1 : ℝ) * ![1, -1] s) * Q =
      (Matrix.of fun s (_ : Fin 1) => (1 : ℝ) * ![1, -1] s)ᵀ *
        diagonal (fun _ : Fin 2 => (1 : ℝ) / 2) * (Matrix.of fun _ _ => (1 : ℝ) / 2) *
        (Matrix.of fun s (_ : Fin 1) => (1 : ℝ) * ![1, -1] s) ↔ Q = 0 :=
  (learned_model_can_collapse one_pos).2.2.1 1 one_ne_zero Q

-- The representation coefficient of the explicit collapsing flow.
private noncomputable def phiSol (t : ℝ) : ℝ := (2 * √(2 * Real.exp t - 1))⁻¹

-- The latent model of the explicit collapsing flow.
private noncomputable def pSol (t : ℝ) : ℝ := √(Real.exp t / (2 * Real.exp t - 1))

private lemma pos_aux {t : ℝ} (ht : 0 ≤ t) : 0 < 2 * Real.exp t - 1 := by
  have := Real.one_le_exp ht
  linarith

-- The algebra of the derivative of `φ`.
private lemma alg_phi {e s q : ℝ} (hs : 0 < s) (hq2 : q ^ 2 = e / s ^ 2) :
    -(2 * (2 * e / (2 * s))) / (2 * s) ^ 2 = -(q ^ 2 * (2 * s)⁻¹) := by
  rw [hq2]
  field_simp

-- The algebra of the derivative of `p`.
private lemma alg_p {e a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hq2 : q ^ 2 = e / a) :
    (e * a - e * (a + 1)) / a ^ 2 / (2 * q) = -2 * 1 * ((2 * √a)⁻¹) ^ 2 * q := by
  have he : e = q ^ 2 * a := by
    rw [hq2]
    field_simp
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  rw [he, inv_pow, mul_pow, hsa]
  field_simp
  ring

private lemma hasDerivAt_phiSol {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt phiSol (-(pSol t ^ 2 * phiSol t)) t := by
  have hq := pos_aux ht
  have h1 : HasDerivAt (fun y => 2 * Real.exp y - 1) (2 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul 2).sub_const 1
  have hs : 0 < √(2 * Real.exp t - 1) := Real.sqrt_pos.2 hq
  have h3 := ((h1.sqrt hq.ne').const_mul 2).inv (by positivity)
  have hp2 : pSol t ^ 2 = Real.exp t / √(2 * Real.exp t - 1) ^ 2 := by
    rw [Real.sq_sqrt hq.le, pSol, Real.sq_sqrt (div_nonneg (Real.exp_pos t).le hq.le)]
  refine h3.congr_deriv ?_
  rw [phiSol]
  exact alg_phi hs hp2

private lemma hasDerivAt_pSol {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt pSol (-2 * 1 * phiSol t ^ 2 * pSol t) t := by
  have hq := pos_aux ht
  have h1 : HasDerivAt (fun y => 2 * Real.exp y - 1) (2 * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul 2).sub_const 1
  have hpos : 0 < Real.exp t / (2 * Real.exp t - 1) := div_pos (Real.exp_pos t) hq
  have h5 := ((Real.hasDerivAt_exp t).div h1 hq.ne').sqrt hpos.ne'
  refine h5.congr_deriv ?_
  have e2 : 2 * Real.exp t = (2 * Real.exp t - 1) + 1 := by ring
  rw [e2, phiSol, pSol, ← e2]
  have key := alg_p (e := Real.exp t) hq (Real.sqrt_pos.2 hpos)
    (Real.sq_sqrt hpos.le)
  rw [show 2 * Real.exp t - 1 + 1 = 2 * Real.exp t by ring] at key
  exact key

-- The explicit flow collapses: `φ(t)² ≤ e^{-t}/4` for `t ≥ 0`, and `φ → 0`.
example : (∀ t, 0 ≤ t → HasDerivAt phiSol (-(pSol t ^ 2 * phiSol t)) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt pSol (-2 * 1 * phiSol t ^ 2 * pSol t) t) ∧
    phiSol 0 = 1 / 2 ∧ pSol 0 = 1 ∧
    (∀ t, 0 ≤ t → phiSol t ^ 2 ≤ Real.exp (-t) / 4) ∧ Tendsto phiSol atTop (𝓝 0) := by
  have h0 : phiSol 0 = 1 / 2 := by norm_num [phiSol]
  have h1 : pSol 0 = 1 := by norm_num [pSol]
  obtain ⟨-, hcol, -⟩ := learned_model_can_collapse one_pos
  obtain ⟨hb, hlim⟩ := hcol phiSol pSol (fun t ht => hasDerivAt_phiSol ht)
    (fun t ht => hasDerivAt_pSol ht) (by rw [h0, h1]; norm_num)
  refine ⟨fun t ht => hasDerivAt_phiSol ht, fun t ht => hasDerivAt_pSol ht, h0, h1,
    fun t ht => ?_, hlim⟩
  have h2 := hb t ht
  have e : phiSol 0 ^ 2 * Real.exp (-(2 * (pSol 0 ^ 2 - 2 * 1 * phiSol 0 ^ 2)) * t) =
      Real.exp (-t) / 4 := by
    rw [h0, h1, show -(2 * ((1 : ℝ) ^ 2 - 2 * 1 * (1 / 2) ^ 2)) * t = -t by ring]
    ring
  rw [e] at h2
  exact h2

end Cslib.MachineLearning.SelfPredictiveSteps
