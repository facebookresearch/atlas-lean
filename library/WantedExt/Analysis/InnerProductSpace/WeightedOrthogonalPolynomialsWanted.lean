/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Completeness of orthogonal polynomials for exponentially decaying weights -/

public section

open InnerProductSpace
open scoped NNReal ENNReal

namespace MeasureTheory

/-- **Completeness of orthogonal polynomials on the real line.** Let $w : \mathbb R \to [0,\infty)$
be measurable with $\{x : w(x) > 0\}$ of positive Lebesgue measure. Suppose that for some $C,k>0$,
$w(x) \le C e^{-k|x|}$ for Lebesgue-almost every $x$. Then the monomials $x^n$, starting at
$n=0$, belong to complex $L^2(\mathbb R,w(x)\,dx)$. Applying Gram–Schmidt in order of increasing
degree and normalizing gives an orthonormal sequence whose complex span is dense in this space.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, 2014
(§10.3, Problems 10.4–10.5, pp. 264–265) (not read; unverified)][teschl2014mathematical]. -/
theorem_wanted gramSchmidtNormed_monomials_complete_of_exp_decay (w : ℝ → ℝ≥0)
    (hw : Measurable w) (hpos : 0 < volume {x | 0 < w x})
    (hdecay : ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ᵐ x ∂volume, (w x : ℝ) ≤ C * Real.exp (-k * |x|)) :
    let μ := volume.withDensity fun x => (w x : ℝ≥0∞)
    ∃ h : ∀ n : ℕ, MemLp (fun x : ℝ => (x : ℂ) ^ n) 2 μ,
      let p := gramSchmidtNormed ℂ (fun n => (h n).toLp _)
      Orthonormal ℂ p ∧ (Submodule.span ℂ (Set.range p)).topologicalClosure = ⊤

end MeasureTheory
