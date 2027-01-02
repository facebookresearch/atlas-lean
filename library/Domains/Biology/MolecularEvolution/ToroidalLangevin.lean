/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.MolecularEvolution.TorusWrapping
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Langevin coefficients and zero stationary flux

We use Lebesgue density in Euclidean charts. In Riemannian coordinates one must
change the density and retain the factor one half in the divergence term.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2,
Eqs. (3)–(6) and Proposition 1 (the printing of Eq. (5) is discussed below).
-/

@[expose] public section

open Matrix

namespace Domains.Biology.MolecularEvolution.ToroidalDiffusions

/-- The coordinate line through `x`, varying the `j`th angle by `t`.

Derived here to define one-coordinate derivatives in Euclidean charts.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (4). -/
noncomputable def axisLine {ι : Type*} [DecidableEq ι] (x : Point ι) (j : ι) (t : ℝ) : Point ι :=
  x + t • Pi.single j 1

/-- The partial derivative in coordinate `j` at the given position.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eqs. (4)–(5). -/
noncomputable def axisDeriv {ι : Type*} [DecidableEq ι] (j : ι) (f : Point ι → ℝ)
    (x : Point ι) : ℝ := deriv (fun t => f (axisLine x j t)) 0

/-- The instantaneous covariance `σ σᵀ` of the diffusion coefficient.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eqs. (3)–(4). -/
noncomputable def diffusionTensor {ι : Type*} [Fintype ι] (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  σ * σᵀ

/-- The Langevin drift for a positive Lebesgue density: one half of the
covariance times the score plus one half of its row divergence.

Derived here in Euclidean charts from the zero-current condition for Eq. (4).
This is the Lebesgue-density form, not the Riemannian expression printed in Eq. (5).

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eqs. (4)–(6). -/
noncomputable def langevinDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι) : Point ι :=
  fun i => (1 / 2 : ℝ) * ∑ j, (V x i j * axisDeriv j (Real.log ∘ f) x +
    axisDeriv j (fun y => V y i j) x)

/-- The same drift expressed by dividing half the row divergence of `V f` by `f`.

Derived here from the product rule in the stationary current of Eq. (4).

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eqs. (4)–(6). -/
noncomputable def divergenceDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι) : Point ι :=
  fun i => (1 / (2 * f x)) * ∑ j, axisDeriv j (fun y => V y i j * f y) x

private theorem partial_log {ι : Type*} [DecidableEq ι] {f : Point ι → ℝ} {x : Point ι} {j : ι}
    (hf : DifferentiableAt ℝ (fun t => f (axisLine x j t)) 0) (hp : 0 < f x) :
    axisDeriv j (Real.log ∘ f) x = axisDeriv j f x / f x := by
  have h0 : axisLine x j 0 = x := by simp [axisLine]
  have hlog := hf.hasDerivAt.log (by rw [h0]; exact hp.ne')
  simpa only [axisDeriv, Function.comp_apply, h0] using hlog.deriv

private theorem partial_mul {ι : Type*} [DecidableEq ι] {f g : Point ι → ℝ}
    {x : Point ι} {j : ι} (hf : DifferentiableAt ℝ (fun t => f (axisLine x j t)) 0)
    (hg : DifferentiableAt ℝ (fun t => g (axisLine x j t)) 0) :
    axisDeriv j (fun y => f y * g y) x = axisDeriv j f x * g x + f x * axisDeriv j g x := by
  have h0 : axisLine x j 0 = x := by simp [axisLine]
  have h := (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  have hfun : ((fun t => f (axisLine x j t)) * (fun t => g (axisLine x j t))) =
      (fun t => f (axisLine x j t) * g (axisLine x j t)) := funext fun _ => Pi.mul_apply _ _ _
  rw [hfun] at h
  simpa only [axisDeriv, h0] using h

/-- The score and product-divergence formulas for Langevin drift agree.

Derived here by the logarithmic derivative and the coordinate product rule.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eqs. (4)–(6). -/
theorem langevin_eq_divergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι) (hpos : 0 < f x)
    (hf : ∀ j, DifferentiableAt ℝ (fun t => f (axisLine x j t)) 0)
    (hV : ∀ i j, DifferentiableAt ℝ (fun t => V (axisLine x j t) i j) 0) :
    langevinDrift f V x = divergenceDrift f V x := by
  funext i
  simp only [langevinDrift, divergenceDrift, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [partial_log (hf j) hpos, partial_mul (hV i j) (hf j)]
  field_simp [hpos.ne']
  ring

/-- The stationary probability flux vanishes in every coordinate for the Langevin drift.

Derived here from the divergence form. Actual stationarity of the diffusion is a
process-level assertion, not just this pointwise identity.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (4)
and Proposition 1.
-/
theorem stationary_flux_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι) (hpos : 0 < f x)
    (hf : ∀ j, DifferentiableAt ℝ (fun t => f (axisLine x j t)) 0)
    (hV : ∀ i j, DifferentiableAt ℝ (fun t => V (axisLine x j t) i j) 0) (i : ι) :
    langevinDrift f V x i * f x - (1 / 2 : ℝ) *
      (∑ j, axisDeriv j (fun y => V y i j * f y) x) = 0 := by
  rw [langevin_eq_divergence f V x hpos hf hV, divergenceDrift]
  field_simp [hpos.ne']
  ring

/-- The Riemannian-coordinate expression with volume density `1/s` relative to
Lebesgue measure. The density relative to that volume is `f*s`; for a
nondegenerate diffusion metric, `s = sqrt (det V)`.

Derived here: the second term has a factor one half and the score differentiates
`log (f*s)`, unlike the printed Eq. (5).

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (5)
and the reference to Kent after Proposition 1.
-/
noncomputable def riemannianDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f s : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι) : Point ι :=
  fun i => (1 / 2 : ℝ) * ∑ j,
    (V x i j * axisDeriv j (fun y => Real.log (f y * s y)) x +
      s x * axisDeriv j (fun y => V y i j / s y) x)

/-- The corrected Riemannian and Lebesgue drift expressions agree. In particular
this applies to the determinant scale wherever the metric is nondegenerate
and the scale is differentiable.

Derived here: the derivative of the volume scale cancels between the two terms.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (5)
and the reference to Kent after Proposition 1.
-/
theorem riemannian_eq_langevin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f s : Point ι → ℝ) (V : Point ι → Matrix ι ι ℝ) (x : Point ι)
    (hfp : 0 < f x) (hsp : 0 < s x)
    (hf : ∀ j, DifferentiableAt ℝ (fun t => f (axisLine x j t)) 0)
    (hs : ∀ j, DifferentiableAt ℝ (fun t => s (axisLine x j t)) 0)
    (hV : ∀ i j, DifferentiableAt ℝ (fun t => V (axisLine x j t) i j) 0) :
    riemannianDrift f s V x = langevinDrift f V x := by
  funext i
  simp only [riemannianDrift, langevinDrift]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h0 : axisLine x j 0 = x := by simp [axisLine]
  have hg : DifferentiableAt ℝ (fun t => f (axisLine x j t) * s (axisLine x j t)) 0 :=
    (hf j).mul (hs j)
  have hq : axisDeriv j (fun y => V y i j / s y) x =
      (axisDeriv j (fun y => V y i j) x * s x - V x i j * axisDeriv j s x) / (s x) ^ 2 := by
    have hz : s (axisLine x j 0) ≠ 0 := by rw [h0]; exact hsp.ne'
    have h := ((hV i j).hasDerivAt.div (hs j).hasDerivAt hz).deriv
    have hfun : ((fun t => V (axisLine x j t) i j) / (fun t => s (axisLine x j t))) =
        (fun t => V (axisLine x j t) i j / s (axisLine x j t)) :=
      funext fun _ => Pi.div_apply _ _ _
    rw [hfun] at h
    simpa only [axisDeriv, h0] using h
  change V x i j * axisDeriv j (Real.log ∘ fun y => f y * s y) x + _ = _
  rw [partial_log hg (mul_pos hfp hsp), partial_mul (hf j) (hs j), hq, partial_log (hf j) hfp]
  field_simp [hfp.ne', hsp.ne']
  ring

/-- For constant covariance, the Langevin drift is one half the covariance
matrix applied to the score.

Derived here by eliminating the derivative of the constant covariance.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (6). -/
theorem langevin_constant {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (f : Point ι → ℝ) (x : Point ι) :
    langevinDrift f (fun _ => S) x =
      (1 / 2 : ℝ) • (S *ᵥ fun j => axisDeriv j (Real.log ∘ f) x) := by
  funext i
  simp [langevinDrift, axisDeriv, Matrix.mulVec, dotProduct]

end Domains.Biology.MolecularEvolution.ToroidalDiffusions
