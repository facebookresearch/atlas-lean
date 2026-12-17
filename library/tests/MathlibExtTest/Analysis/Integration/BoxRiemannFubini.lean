/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BoxRiemannFubini

open BoxIntegral Set Function

private abbrev Line := Fin 1 → ℝ
private def intervalBox : Box (Fin 1) := ⟨fun _ => 0, fun _ => 2, fun _ => by norm_num⟩
private def unitBox : Box (Fin 1) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
private def mix (x y : Line) : ℝ := x 0 + 3 * y 0

private lemma mix_cont : ContinuousOn mix.uncurry (Box.Icc intervalBox ×ˢ Box.Icc unitBox) := by
  apply Continuous.continuousOn
  unfold mix uncurry
  fun_prop

-- The product retains its two different side lengths and its lower faces stay excluded.
example : (intervalBox.blockProd unitBox).upper (.inl 0) = 2 ∧
    (intervalBox.blockProd unitBox).upper (.inr 0) = 1 ∧
    (0 : Fin 1 ⊕ Fin 1 → ℝ) ∉ intervalBox.blockProd unitBox := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact (lt_irrefl (0 : ℝ)) (h (.inl 0)).1

-- Slice integrals of a nonconstant weight stay continuous up to the faces.
example : ContinuousOn (fun x => integral unitBox IntegrationParams.Riemann (mix x)
    BoxAdditiveMap.volume) (Box.Icc intervalBox) := continuousOn_riemann_box_integral mix_cont

-- The two orders of tagged Riemann integration agree for the mixed affine function.
example : integral intervalBox IntegrationParams.Riemann
      (fun x => integral unitBox IntegrationParams.Riemann (mix x) BoxAdditiveMap.volume)
      BoxAdditiveMap.volume =
    integral unitBox IntegrationParams.Riemann
      (fun y => integral intervalBox IntegrationParams.Riemann (fun x => mix x y)
        BoxAdditiveMap.volume) BoxAdditiveMap.volume := by
  obtain ⟨hx, hy⟩ := riemann_integral_blockProd_eq_iterated mix_cont
  exact hx.symm.trans hy
