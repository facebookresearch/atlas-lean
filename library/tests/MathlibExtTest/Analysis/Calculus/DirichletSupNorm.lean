/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.DirichletSupNorm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Tests for the interval Dirichlet estimates -/

open MeasureTheory Set WantedExt.Analysis.Calculus.DirichletSupNormWanted

-- The same relative bound works for every complex amplitude. The first derivative
-- of this family need not vanish at either endpoint.
example (q : ℝ → ℂ) (δ : ℝ) (hδ : 0 < δ) :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    MemLp q 2 μ → ∃ b : ℝ, ∀ z : ℂ,
      let f (t : ℝ) := z * t * (1 - t)
      let f'' (_ : ℝ) := -2 * z
      (sSup ((fun t => ‖f t‖) '' Icc 0 1)) ^ 2 ≤
          1 / 2 * lpNorm f'' 2 μ ^ 2 + 1 / 2 * lpNorm f 2 μ ^ 2 ∧
        MemLp (q * f) 2 μ ∧ lpNorm (q * f) 2 μ ≤ δ * lpNorm f'' 2 μ + b * lpNorm f 2 μ := by
  intro μ hq
  obtain ⟨hsup, hmul⟩ := dirichlet_sup_norm_and_relative_bound_zero
  obtain ⟨hmem, hrel⟩ := hmul q hq
  obtain ⟨b, hb⟩ := hrel δ hδ
  refine ⟨b, ?_⟩
  intro z f f''
  let f' (t : ℝ) := z * (1 - 2 * t)
  have hx : ContDiffOn ℝ 1 (fun t : ℝ => (t : ℂ)) (uIcc 0 1) :=
    Complex.ofRealCLM.contDiff.contDiffOn
  have hf : AbsolutelyContinuousOnInterval f 0 1 :=
    ((contDiffOn_const.mul hx).mul (contDiffOn_const.sub hx)).absolutelyContinuousOnInterval
  have hf' : AbsolutelyContinuousOnInterval f' 0 1 :=
    (contDiffOn_const.mul (contDiffOn_const.sub
      (contDiffOn_const.mul hx))).absolutelyContinuousOnInterval
  have hd : ∀ᵐ t ∂μ, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t := by
    refine Filter.Eventually.of_forall fun t => ?_
    have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    constructor
    · convert! (ht.const_mul z).mul (ht.const_sub 1) using 1
      unfold f'
      ring
    · convert! ((ht.const_mul 2).const_sub 1).const_mul z using 1
      unfold f''
      ring
  have hf'' : MemLp f'' 2 μ := memLp_const _
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : f 1 = 0 := by simp [f]
  have h := And.intro hf (And.intro hf' (And.intro hd (And.intro hf'' (And.intro h₀ h₁))))
  refine ⟨?_, hmem f f' f'' h, ?_⟩
  · simpa only [mul_one] using hsup 1 zero_lt_one f f' f'' h
  · simpa only [lpNorm_neg] using hb f f' f'' h
