/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.DirichletRealization
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Tests for the Dirichlet realization of a second-order expression

The parabola `x ↦ x (1 - x)` lies in the domain; the realization sends it to `-2` when
`L u = u''`, and to `1 - 2 x` when `L u = u'`, where the leading coefficient vanishes. The
constant function `1` is not in the domain.
-/

open Set MathlibExt.Analysis.ODE

namespace DirichletRealizationTest

/-- The parabola $x \mapsto x(1 - x)$ on the real line, with complex values. -/
noncomputable def parabola (x : ℝ) : ℂ := x * (1 - x)

/-- The parabola $x \mapsto x(1 - x)$ as a continuous function on $[0, 1]$. -/
noncomputable def parabolaOnI : C(Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x => parabola x, by unfold parabola; fun_prop⟩

lemma hasDerivAt_parabola (y : ℝ) : HasDerivAt parabola (1 - 2 * (y : ℂ)) y := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  unfold parabola
  convert hid.mul (hid.const_sub 1) using 1
  ring

lemma contDiff_parabola : ContDiff ℝ 2 parabola := by
  have hof : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact hof.mul (contDiff_const.sub hof)

lemma parabolaOnI_mem (a b c : C(Icc (0 : ℝ) 1, ℂ)) :
    parabolaOnI ∈ (dirichletRealization a b c).domain := by
  rw [mem_domain_dirichletRealization (v := parabola) fun _ => rfl]
  refine ⟨contDiff_parabola.contDiffOn, ?_, ?_⟩
  · simp [parabolaOnI, parabola]
  · simp [parabolaOnI, parabola]

/-- With $L u = u''$, the realization sends the parabola to the constant $-2$. -/
example (x : Icc (0 : ℝ) 1) :
    dirichletRealization 1 0 0 ⟨parabolaOnI, parabolaOnI_mem 1 0 0⟩ x = -2 := by
  rw [dirichletRealization_apply _ (v := parabola) fun _ => rfl]
  have hderiv : deriv parabola = fun y : ℝ => 1 - 2 * (y : ℂ) :=
    funext fun y => (hasDerivAt_parabola y).deriv
  have hline : HasDerivAt (fun y : ℝ => 1 - 2 * (y : ℂ)) (-2) x := by
    simpa using ((hasDerivAt_id (x : ℝ)).ofReal_comp.const_mul (2 : ℂ)).const_sub 1
  simp only [ContinuousMap.one_apply, ContinuousMap.zero_apply, one_mul, zero_mul, add_zero]
  rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      contDiff_parabola.contDiffAt x.2, iteratedDeriv_succ, iteratedDeriv_one, hderiv,
    hline.deriv]

/-- With $L u = u'$, a leading coefficient that vanishes everywhere, the realization sends the
parabola to $x \mapsto 1 - 2x$. -/
example (x : Icc (0 : ℝ) 1) :
    dirichletRealization 0 1 0 ⟨parabolaOnI, parabolaOnI_mem 0 1 0⟩ x = 1 - 2 * (x : ℂ) := by
  rw [dirichletRealization_apply _ (v := parabola) fun _ => rfl,
    (hasDerivAt_parabola x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x x.2)]
  simp

/-- For all coefficients $a, b, c$, the constant function $1$ is not in the domain. -/
example (a b c : C(Icc (0 : ℝ) 1, ℂ)) :
    (1 : C(Icc (0 : ℝ) 1, ℂ)) ∉ (dirichletRealization a b c).domain := by
  -- The constant `1` does not vanish at the endpoints.
  rw [mem_domain_dirichletRealization (v := fun _ => 1) fun _ => rfl]
  simp

end DirichletRealizationTest
