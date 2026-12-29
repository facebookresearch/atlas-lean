/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convolution
public import MathlibExt.Analysis.Complex.HartogsExtension

/-!
# The Cauchy–Green transform and the `∂̄`-equation in one variable

The *Cauchy–Green transform* of `g : ℂ → ℂ` is the convolution of `g` with the locally integrable
kernel `z ↦ (π z)⁻¹` (`Complex.cauchyGreenTransform`):
`T g (z) = π⁻¹ ∫ g(w) / (z - w) dw` (`Complex.cauchyGreenTransform_apply'`). Write
`barDeriv f = ∂f/∂z̄` for the Wirtinger derivative (ATLAS's
`MathlibExt.Analysis.Complex.HartogsWanted.barDeriv`), which is `½ (∂f/∂x + i ∂f/∂y)` where `f` is
real differentiable; the definition uses Mathlib's `fderiv`, which is `0` elsewhere. We prove:

* the *Cauchy–Pompeiu formula* for `C¹` compactly supported `g`:
  `g = T (∂g/∂z̄)` (`Complex.cauchyGreenTransform_barDeriv`), equivalently
  `∫ (∂h/∂z̄)(z) / z dz = -π h 0` (`Complex.integral_inv_mul_barDeriv`);
* if `g` is `Cⁿ` with compact support, for any `n` including `0`, then `T g` is `Cⁿ`
  (`Complex.contDiff_cauchyGreenTransform`);
* if `g` is real `C¹` with compact support, then the real derivative of `T g` is the transform of
  that of `g` (`Complex.fderiv_cauchyGreenTransform_apply`), `T g` solves the `∂̄`-equation
  `∂(T g)/∂z̄ = g` (`Complex.barDeriv_cauchyGreenTransform`), and `T g` is complex differentiable
  at every zero of `g`, hence holomorphic off the support of `g`
  (`Complex.differentiableAt_cauchyGreenTransform`,
  `Complex.differentiableOn_cauchyGreenTransform_compl_tsupport`);
* the `∂̄`-equation on a disc without support condition: if `a` is `Cⁿ` (`n ≥ 1`) on the disc
  `ball c S` and `R < S`, there is a `Cⁿ` function `u : ℂ → ℂ` with `∂u/∂z̄ = a` on `ball c R`
  (`Complex.exists_contDiff_barDeriv_eqOn_ball`).

The proof of Hartogs' extension theorem uses the same transform and Cauchy–Pompeiu formula
from `MathlibExt.Analysis.Complex.CauchyGreen.Basic`. In `HartogsExtension`, the theorem
`exists_differentiable_barDeriv_eq_of_hasCompactSupport` follows from
`Complex.barDeriv_cauchyGreenTransform` and `Complex.contDiff_cauchyGreenTransform`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Proposition
  1.3.7 (here in one variable).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland
  (1990), Theorems 1.2.1 and 1.2.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open MeasureTheory Set Filter Topology MathlibExt.Analysis.Complex.HartogsWanted

noncomputable section

namespace Complex

/-- If `g : ℂ → ℂ` is `C¹` with compact support, its Cauchy–Green transform is complex
differentiable at every `z` with `g z = 0`. -/
theorem differentiableAt_cauchyGreenTransform {g : ℂ → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) {z : ℂ} (hz : g z = 0) :
    DifferentiableAt ℂ (cauchyGreenTransform g) z :=
  differentiableAt_of_barDeriv_eq_zero
    ((contDiff_cauchyGreenTransform hgc hg).differentiable (by norm_num) z)
    (by rw [barDeriv_cauchyGreenTransform hgc hg, hz])

/-- If `g : ℂ → ℂ` is `C¹` with compact support, its Cauchy–Green transform is holomorphic on the
complement of the support of `g`. -/
theorem differentiableOn_cauchyGreenTransform_compl_tsupport {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    DifferentiableOn ℂ (cauchyGreenTransform g) (tsupport g)ᶜ := fun _ hz =>
  (differentiableAt_cauchyGreenTransform hgc hg (image_eq_zero_of_notMem_tsupport hz))
    |>.differentiableWithinAt

/-- **The `∂̄`-equation on a disc.** Let `n : ℕ∞` with `1 ≤ n`, `c : ℂ` and `R < S`. If
`a : ℂ → ℂ` is `Cⁿ` on the disc `ball c S`, there is a `Cⁿ` function `u : ℂ → ℂ` with
`∂u/∂z̄ = a` on `ball c R`. -/
theorem exists_contDiff_barDeriv_eqOn_ball {n : ℕ∞} (hn : 1 ≤ n) {a : ℂ → ℂ} {c : ℂ}
    {R S : ℝ} (hRS : R < S) (ha : ContDiffOn ℝ n a (Metric.ball c S)) :
    ∃ u : ℂ → ℂ, ContDiff ℝ n u ∧ ∀ z ∈ Metric.ball c R, barDeriv u z = a z := by
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨0, contDiff_const, fun z hz => ?_⟩
    rw [Metric.ball_eq_empty.mpr hR.le] at hz
    exact absurd hz (Set.notMem_empty z)
  -- A smooth cutoff equal to `1` on `ball c R` and supported in `ball c S`.
  set χ : ContDiffBump c := ⟨(2 * R + S) / 3, (R + 2 * S) / 3, by linarith, by linarith⟩
  set b : ℂ → ℂ := fun z => (χ z : ℂ) * a z
  have hχ : ContDiff ℝ n (fun z => (χ z : ℂ)) := ofRealCLM.contDiff.comp χ.contDiff
  have htsupp : tsupport (fun z => (χ z : ℂ)) ⊆ Metric.ball c S := by
    have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
      ext z
      simp
    rw [tsupport, hsupp, ← tsupport, χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by simp only [χ]; linarith)
  have hb : ContDiff ℝ n b := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball c S
    · exact hχ.contDiffAt.mul ((ha z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have hzt : z ∉ tsupport (fun z => (χ z : ℂ)) := fun h => hz (htsupp h)
      refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzt] with y hy
      simp [b, image_eq_zero_of_notMem_tsupport hy]
  have hbc : HasCompactSupport b := by
    refine HasCompactSupport.mono (f := fun z => (χ z : ℂ)) ?_ fun z hz => ?_
    · exact χ.hasCompactSupport.comp_left ofReal_zero
    · intro h
      exact hz (by simp [b, h])
  refine ⟨cauchyGreenTransform b, contDiff_cauchyGreenTransform hbc hb, fun z hz => ?_⟩
  rw [barDeriv_cauchyGreenTransform hbc (hb.of_le (by exact_mod_cast hn))]
  have h1 : χ z = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hz
    simp only [χ]
    linarith)
  simp [b, h1]

end Complex
