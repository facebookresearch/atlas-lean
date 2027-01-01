/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import MathlibExt.Analysis.Fourier.AngularWaveMultipliers

/-!
# Symmetric angular-frequency Fourier transform on L²

`AngularFourier.fourier_eq_integral` gives the angular kernel without a prefactor.
The target `AngularFourier.symmetricFourierL2` includes the symmetric normalization.
-/

open Filter MeasureTheory Topology

namespace AngularFourier

/-- **Angular-frequency Fourier transform in square mean.** For $n \ge 1$, construct the
transform on complex $L^2(\mathbb R^n)$ with Lebesgue measure. For each Schwartz function
$g$, the transform of its class is represented by the function
$\xi \mapsto (2\pi)^{-n/2}\int_{\mathbb R^n} g(x)e^{-i x\cdot\xi}\,dx$.
Whenever a sequence of Schwartz functions converges to $f$ in $L^2$, its transforms
converge to the transform of $f$ in $L^2$. The dimension bound specifies the requested
range and is not needed to write the formula.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators*, 2nd ed., AMS, 2014 (§7.1, p. 187, (7.3), and p. 190, the paragraph
preceding Theorem 7.5 and Theorem 7.5) (not read; unverified)][teschl2014mathematical]. -/
def_wanted symmetricFourierL2 (n : ℕ) (_hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin n)
    let H := Lp (α := E) ℂ 2
    { F : H → H //
      (∀ g : SchwartzMap E ℂ, F (g.toLp 2) =ᵐ[volume]
        fun ξ ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) • fourier g ξ) ∧
      ∀ (f : H) (g : ℕ → SchwartzMap E ℂ),
        Tendsto (fun m ↦ (g m).toLp 2) atTop (𝓝 f) →
          Tendsto (fun m ↦ F ((g m).toLp 2)) atTop (𝓝 (F f)) }

end AngularFourier
