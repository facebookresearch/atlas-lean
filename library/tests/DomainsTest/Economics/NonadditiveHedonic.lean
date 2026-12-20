/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NonadditiveHedonic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Tests for the worker side of a hedonic equilibrium

The properties of `workerSide` for any model, and a model with no observed characteristics
(`n = 0`): job attributes `Z = [-2, 2]`, unobserved terms `E = [-1, 1]` with the uniform density
`1/2`, the price function `P = 0` and the disutility `U(z, ε) = z²/2 - zε`, so that
`U_zε = -1`. The worker `ε` chooses `z = ε`, an interior optimum; the supply function is the
identity on `E`, `P_zz - U_zz = -1`, and its derivative is `U_zε / (P_zz - U_zz) = 1`.
-/

open MeasureTheory Set Domains.Economics.NonadditiveHedonic

namespace DomainsTest.Economics.NonadditiveHedonic

/-! ### Any model -/

section General

variable {n : ℕ} (W : WorkerModel n)

-- The supply function of the definition is the maximizer, and it is strictly increasing in `ε`.
example {x : Fin n → ℝ} (hx : x ∈ W.X) : StrictMonoOn ((workerSide W).1.1 x) W.E :=
  (workerSide W).2.2.2.1 x hx

-- The first-order condition.
example {x : Fin n → ℝ} {ε : ℝ} (hx : x ∈ W.X) (hε : ε ∈ W.E) :
    deriv W.P ((workerSide W).1.1 x ε) -
      deriv (fun z => W.U z x ε) ((workerSide W).1.1 x ε) = 0 :=
  (workerSide W).2.2.1 x hx ε hε

-- The data of the market: the price function and the image of the law of `(x, ε)`.
example : (workerSide W).1.2 =
    (W.P, W.workerLaw.map fun p => ((workerSide W).1.1 p.1 p.2, p.1)) :=
  Prod.ext (workerSide W).2.2.2.2.2.2.1 (workerSide W).2.2.2.2.2.2.2.2

end General

/-! ### A model with the identity as supply function -/

-- The disutility `z²/2 - zε` and its partial derivatives.
theorem hasDerivAt_U_z (z e : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ 2 / 2 - z * e) (z - e) z := by
  have h := ((hasDerivAt_pow 2 z).div_const 2).sub ((hasDerivAt_id z).mul_const e)
  have hf : (fun z : ℝ => z ^ 2 / 2 - z * e) = (fun x => x ^ 2 / 2) - fun y => id y * e := rfl
  rw [hf]
  convert h using 1
  push_cast
  ring

theorem deriv_U_z (z e : ℝ) : deriv (fun z : ℝ => z ^ 2 / 2 - z * e) z = z - e :=
  (hasDerivAt_U_z z e).deriv

theorem value_le (z e : ℝ) : 0 - (z ^ 2 / 2 - z * e) ≤ 0 - (e ^ 2 / 2 - e * e) := by
  nlinarith [sq_nonneg (z - e)]

theorem eq_of_value_le {z e : ℝ} (h : 0 - (e ^ 2 / 2 - e * e) ≤ 0 - (z ^ 2 / 2 - z * e)) :
    z = e := by
  nlinarith [sq_nonneg (z - e)]

noncomputable def model : WorkerModel 0 where
  Z := Icc (-2) 2
  X := univ
  E := Icc (-1) 1
  P := fun _ => 0
  U := fun z _ e => z ^ 2 / 2 - z * e
  fx := fun _ => 1
  fε := fun _ => 1 / 2
  isCompact_Z := isCompact_Icc
  isCompact_X := Set.subsingleton_of_subsingleton.isCompact
  isCompact_E := isCompact_Icc
  contDiffOn_P := contDiffOn_const
  contDiff_U := by fun_prop
  differentiableOn_fx := differentiableOn_const _
  differentiableOn_fε := differentiableOn_const _
  pos_fx := fun _ _ => one_pos
  pos_fε := fun _ _ => by norm_num
  integral_fx := by
    rw [setIntegral_const, Measure.real, volume_pi, Measure.pi_univ]
    simp
  integral_fε := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc]
    norm_num
  existsUnique_isMaxOn := fun _ _ e he =>
    ⟨e, ⟨⟨by linarith [he.1], by linarith [he.2]⟩, isMaxOn_iff.2 fun z _ => value_le z e⟩,
      fun z hz => eq_of_value_le (isMaxOn_iff.1 hz.2 e ⟨by linarith [he.1], by linarith [he.2]⟩)⟩
  mem_interior_of_isMaxOn := fun _ _ e he z _ hmax => by
    have hze : z = e :=
      eq_of_value_le (isMaxOn_iff.1 hmax e ⟨by linarith [he.1], by linarith [he.2]⟩)
    rw [interior_Icc, hze]
    exact ⟨by linarith [he.1], by linarith [he.2]⟩
  mixedDeriv_neg := fun z _ _ e => by
    simp only [deriv_U_z]
    rw [deriv_const_sub, deriv_id'']
    norm_num

-- The worker `ε` of `E` chooses `z = ε`.
theorem supply_eq {ε : ℝ} (hε : ε ∈ Icc (-1 : ℝ) 1) : model.supply (fun i => i.elim0) ε = ε :=
  (model.eq_supply (mem_univ _) hε ⟨by linarith [hε.1], by linarith [hε.2]⟩
    (isMaxOn_iff.2 fun z _ => value_le z ε)).symm

-- The derivative given by the definition at `ε = 0` is `(-1) / (0 - 1) = 1`.
example : HasDerivAt ((workerSide model).1.1 (fun i => i.elim0)) 1 0 := by
  have h0 : (0 : ℝ) ∈ interior model.E := by
    change (0 : ℝ) ∈ interior (Icc (-1) 1)
    rw [interior_Icc]
    norm_num
  have hs : (workerSide model).1.1 (fun i => i.elim0) 0 = 0 := supply_eq (by norm_num)
  have hzz : ∀ e : ℝ, (fun z => deriv (fun z' : ℝ => z' ^ 2 / 2 - z' * e) z) = fun z => z - e :=
    fun e => funext fun z => deriv_U_z z e
  have hze : ∀ s : ℝ, (fun e => deriv (fun z : ℝ => z ^ 2 / 2 - z * e) s) = fun e => s - e :=
    fun s => funext fun e => deriv_U_z s e
  have hD : deriv (deriv model.P) ((workerSide model).1.1 (fun i => i.elim0) 0) -
      deriv (fun z => deriv (fun z' => model.U z' (fun i => i.elim0) 0) z)
        ((workerSide model).1.1 (fun i => i.elim0) 0) = -1 := by
    change deriv (deriv fun _ : ℝ => (0 : ℝ)) _ -
      deriv (fun z => deriv (fun z' : ℝ => z' ^ 2 / 2 - z' * 0) z) _ = -1
    rw [hzz, deriv_sub_const, deriv_id'']
    simp
  have hB : deriv (fun e => deriv (fun z => model.U z (fun i => i.elim0) e)
      ((workerSide model).1.1 (fun i => i.elim0) 0)) 0 = -1 := by
    change deriv (fun e => deriv (fun z : ℝ => z ^ 2 / 2 - z * e) _) 0 = -1
    rw [hze, deriv_const_sub, deriv_id'']
  have h := ((workerSide model).2.2.2.2.2.1 _ (mem_univ _) 0 h0 (by rw [hD]; norm_num)).2.1
  rw [hB, hD] at h
  simpa using h

end DomainsTest.Economics.NonadditiveHedonic
