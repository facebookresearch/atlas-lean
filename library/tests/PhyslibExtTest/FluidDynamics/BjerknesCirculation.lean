/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.BjerknesCirculation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Circulation

noncomputable section
namespace BjerknesTest

local notation "e₀" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

-- On y > 0 take ρ = 1/y, p = −x and u = t y e₀, so the acceleration is y e₀.
private def coord (i : Fin 3) : S →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ V)

private def u (z : S) : V := (z.1 * coord 1 z) • e₀

private def ρ (z : S) : ℝ := (coord 1 z)⁻¹

private def p (z : S) : ℝ := -coord 0 z

private lemma momentum : law (univ ×ˢ {q : V | 0 < q 1}) u ρ p 0 := by
  intro z _ d
  have du : fderiv ℝ u z = _ :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fun_mul (coord 1).hasFDerivAt).smul_const e₀).fderiv
  have dp : fderiv ℝ p z = _ := (coord 0).hasFDerivAt.fun_neg.fderiv
  rw [du, dp]
  simp [ρ, u, coord, EuclideanSpace.proj, real_inner_smul_left, EuclideanSpace.inner_single_left]

-- Transport (min(2s, 1−s), Y(s), 0) by the accelerating shear. The two tangents at 1/3 differ.
private def Y (s : ℝ) : ℝ := 1 + s - s ^ 2

private def X (t s : ℝ) : V := (min (2 * s) (1 - s) + t ^ 2 / 2 * Y s) • e₀ + Y s • e₁

private def tangent (k t s : ℝ) : V := (k + t ^ 2 / 2 * (1 - 2 * s)) • e₀ + (1 - 2 * s) • e₁

private def rate (t s : ℝ) : V := (t * (1 - 2 * s)) • e₀

private lemma piece {a b k : ℝ} (hk : ∀ s ∈ uIcc a b,
    HasDerivWithinAt (fun r => min (2 * r) (1 - r)) k (uIcc a b) s) :
    Piece a b univ u X (tangent k) rate := by
  have dy (s : ℝ) : HasDerivAt Y (1 - 2 * s) s := by
    simpa using! ((hasDerivAt_id' s).const_add 1).sub (hasDerivAt_pow 2 s)
  have dt (t : ℝ) : HasDerivAt (fun r => r ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    norm_num
  have vel (t s : ℝ) : u (point X t s) = (t * Y s) • e₀ := by
    simp [u, coord, point, X, EuclideanSpace.proj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Function.uncurry X Y; fun_prop
  · unfold Function.uncurry tangent; fun_prop
  · unfold Function.uncurry rate; fun_prop
  · intro t _ s hs
    exact ((hk s hs |>.add ((dy s).hasDerivWithinAt.const_mul (t ^ 2 / 2))).smul_const e₀).add
      ((dy s).hasDerivWithinAt.smul_const e₁)
  · intro t _ s _
    rw [vel]
    exact ((((dt t).mul_const (Y s)).const_add (min (2 * s) (1 - s))).smul_const e₀).add_const _
  · intro t _ s _
    exact ((((dt t).mul_const (1 - 2 * s)).const_add k).smul_const e₀).add_const _
  · intro t _ s _
    simp_rw [vel]
    exact ((dy s).const_mul t).smul_const e₀ |>.hasDerivWithinAt

private def cut (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 1 / 3 else 1

private def slope (i : ℕ) : ℝ := if i = 0 then 2 else -1

-- The pressure contribution has a nonzero sign-sensitive value, even though u vanishes at t = 0.
example : HasDerivAt (line 2 cut (fun i => flux u X (tangent (slope i)))) (-1 / 27) 0 := by
  have op : IsOpen {q : V | 0 < q 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous
  have pieces (i : ℕ) (hi : i < 2) :
      Piece (cut i) (cut (i + 1)) univ u X (tangent (slope i)) rate := by
    apply piece
    intro s hs
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · apply (hasDerivAt_const_mul (x := s) (2 : ℝ)).hasDerivWithinAt.congr_of_mem _ hs
      intro r hr
      norm_num [cut, uIcc] at hr
      exact min_eq_left (by linarith [hr.2])
    · apply ((hasDerivAt_id' s).const_sub 1).hasDerivWithinAt.congr_of_mem _ hs
      intro r hr
      norm_num [cut, uIcc] at hr
      exact min_eq_right (by linarith [hr.1])
  have balance := result isOpen_univ ordConnected_univ op (u := u) (ρ := ρ) (p := p) (φ := 0)
    (by unfold u; fun_prop) ((coord 1).contDiff.contDiffOn.inv fun _ hz => ne_of_gt hz.2)
    (coord 0).contDiff.neg.contDiffOn contDiffOn_const (fun _ hz => inv_pos.mpr hz.2)
    momentum 2 cut rfl (by norm_num [cut]) (by
      intro i hi
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> norm_num [cut])
    (fun i => tangent (slope i)) (fun _ => rate) pieces (by
      intro i hi t _ s hs
      change 0 < X t s 1
      simp [X, Y]
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
        norm_num [cut, uIcc] at hs <;> nlinarith [hs.1, hs.2])
    (by intros; simp [X, Y]) 0 trivial
  have dp (z : S) : fderiv ℝ p z = _ := (coord 0).hasFDerivAt.fun_neg.fderiv
  have value (k s : ℝ) : work ρ p X (tangent k) 0 s = Y s * (-k) := by
    simp [work, ρ, dp, coord, EuclideanSpace.proj, point, X, tangent]
  let A (s : ℝ) := s + s ^ 2 / 2 - s ^ 3 / 3
  have dA (s : ℝ) : HasDerivAt A (Y s) s := by
    unfold A Y
    convert ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)).sub
      ((hasDerivAt_pow 3 s).div_const 3) using 1
    norm_num
  have integral (a b : ℝ) : (∫ s in a..b, Y s) = A b - A a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dA s)
      (Continuous.intervalIntegrable (by unfold Y; fun_prop) _ _)
  apply balance.congr_deriv
  simp only [line, Finset.sum_range_succ, Finset.sum_range_zero, value,
    intervalIntegral.integral_mul_const, integral]
  norm_num [cut, slope, A]

end BjerknesTest
