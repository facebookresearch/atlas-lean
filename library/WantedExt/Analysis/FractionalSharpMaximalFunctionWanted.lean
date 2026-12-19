/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

@[expose] public section

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace WantedExt.Analysis.FractionalSharpMaximalFunctionWanted

/-- **Fractional sharp maximal function.** Let $f$ be real and locally Lebesgue integrable
on $\mathbb R^n$, let $\beta>0$, and let $0<R\le\infty$. For an open Euclidean ball $B$,
write $f_B=|B|^{-1}\int_B f(z)\,dz$. The fractional sharp maximal function with cutoff $R$
is the function $f^{\#}_{\beta,R}:\mathbb R^n\to[0,\infty]$ defined by

$$f^{\#}_{\beta,R}(x)=\sup_{0<r<R}\frac{1}{r^\beta |B(x,r)|}
\int_{B(x,r)}|f(z)-f_{B(x,r)}|\,dz.$$

Write $f^{\#}_\beta=f^{\#}_{\beta,\infty}$.

Source: Juha Kinnunen, *Sobolev Spaces*, §5.5, Definition 5.47, printed p. 148,
Department of Mathematics, Aalto University, 2026
(https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151). -/
def_wanted fractionalSharpMaximalFunction (n : ℕ) (f : Rn n → ℝ)
    (_hf : LocallyIntegrable f volume) (β : ℝ) (_hβ : 0 < β)
    (R : ℝ≥0∞) (_hR : 0 < R) :
    {g : Rn n → ℝ≥0∞ // ∀ x : Rn n,
      g x = ⨆ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal r < R),
        ENNReal.ofReal
          ((∫ z in Metric.ball x r,
              |f z - (volume.real (Metric.ball x r))⁻¹ *
                (∫ y in Metric.ball x r, f y)|) /
            (r ^ β * volume.real (Metric.ball x r)))}

end WantedExt.Analysis.FractionalSharpMaximalFunctionWanted
