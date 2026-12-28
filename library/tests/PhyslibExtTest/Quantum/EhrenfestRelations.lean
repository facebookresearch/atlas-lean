/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Quantum.EhrenfestRelations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Ehrenfest relations

For mass two, Planck constant three, and the quadratic potential, the norm is constant and the
position integral satisfies the harmonic oscillator equation. Physical momentum is twice the
position derivative, including its vanishing imaginary part.
-/

namespace PhyslibExtTest.Quantum.EhrenfestRelations

open MeasureTheory Quantum.FiniteState

example (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (3 : ℂ) * (deriv ψ t) x =
        -((3 ^ 2 / (2 * 2) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (x ^ 2 : ℝ) * ψ t x) :
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((3 : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    (∀ t, N t = N 0) ∧ (∀ t, deriv (deriv X) t = -X t) ∧
      ∀ t, P t = ((2 * deriv X t : ℝ) : ℂ) := by
  have h := WantedExt.Physics.ehrenfest_relations 2 3 (by norm_num) (by norm_num)
    (fun x : ℝ => x ^ 2) (by fun_prop) ψ hψ hSchrodinger
  dsimp only at h ⊢
  let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
  let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
    ((3 : ℂ) * momentumOperator.op
      ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
  have hx (t : ℝ) : deriv X t = (P t).re / 2 := (h.2.2.2 t).2.2.2.1.deriv
  have hV : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  refine ⟨fun t => is_const_of_deriv_eq_zero h.1 (fun s => (h.2.2.2 s).2.2.1.deriv) t 0,
    fun t => ?_, fun t => ?_⟩
  · have hp := (h.2.2.2 t).2.2.2.2
    simp_rw [hV, mul_assoc] at hp
    rw [integral_const_mul] at hp
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp
    have hr' : HasDerivAt (fun s => (P s).re) (-2 * X t) t := by
      simpa [Complex.neg_re, Complex.reCLM_apply, Function.comp_def, X, P] using hr
    change deriv (deriv X) t = -X t
    rw [show deriv X = (fun s => (P s).re / 2) from funext hx]
    rw [(hr'.div_const 2).deriv]
    ring
  · change P t = ((2 * deriv X t : ℝ) : ℂ)
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      rw [hx]
      ring
    · simpa [P] using (h.2.2.2 t).1

end PhyslibExtTest.Quantum.EhrenfestRelations
