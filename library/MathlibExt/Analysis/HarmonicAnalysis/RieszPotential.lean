/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Riesz potentials

The extended real codomain retains infinite values for nonnegative data while allowing
signed data to be integrated without taking absolute values.
-/

@[expose] public section

open MeasureTheory

namespace MathlibExt.Analysis.HarmonicAnalysis

variable {n : ℕ}

open Classical in
/-- **Euclidean Riesz potential.** For a natural number $n$, $0 < \alpha < n$ and
$f : \mathbb R^n \to \mathbb R$, put $g_x(y) = f(y) / \|x-y\|^{n-\alpha}$, with $g_x(x) = 0$.
The potential at $x$ is the Lebesgue integral of $g_x$, without a normalizing factor.
For $f$ nonnegative almost everywhere we use the lower integral of the positive part,
allowing $+\infty$ for measurable data. Otherwise we use the real integral, which returns
zero by convention if $g_x$ is not integrable.

Source: [J. Kinnunen, *Sobolev Spaces*
(§5.2, Remark 5.12, p. 127)][kinnunen2026sobolev] (not read; unverified). -/
noncomputable def rieszPotential (α : Set.Ioo (0 : ℝ) n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  let g := fun y ↦ f y / ‖x - y‖ ^ ((n : ℝ) - α.val)
  if 0 ≤ᵐ[volume] f then ↑(∫⁻ y, ENNReal.ofReal (g y)) else ↑(∫ y, g y)

variable {α : Set.Ioo (0 : ℝ) n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

lemma rieszPotential_of_ae_nonneg (hf : 0 ≤ᵐ[volume] f) :
    rieszPotential α f x = ↑(∫⁻ y, ENNReal.ofReal (f y / ‖x - y‖ ^ ((n : ℝ) - α.val))) := by
  simp only [rieszPotential, ite_eq_left hf]

lemma rieszPotential_of_integrable
    (h : Integrable fun y ↦ f y / ‖x - y‖ ^ ((n : ℝ) - α.val)) :
    rieszPotential α f x = ↑(∫ y, f y / ‖x - y‖ ^ ((n : ℝ) - α.val)) := by
  by_cases hf : 0 ≤ᵐ[volume] f
  · have hg : 0 ≤ᵐ[volume] fun y ↦ f y / ‖x - y‖ ^ ((n : ℝ) - α.val) :=
      hf.mono fun y hy ↦ div_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _)
    rw [rieszPotential_of_ae_nonneg hf, ← ofReal_integral_eq_lintegral_ofReal h hg,
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hg)]
  · simp only [rieszPotential, ite_eq_right hf]

end MathlibExt.Analysis.HarmonicAnalysis
