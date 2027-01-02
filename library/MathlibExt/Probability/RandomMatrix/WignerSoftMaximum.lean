/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Analysis.WignerSemicircle
public import MathlibExt.Probability.Distributions.Semicircle

/-!
# Smoothed maximum of centered log-characteristic values

For a real symmetric `N × N` matrix `X`, the centered log-characteristic value at `z = E + ix`
is expressed through the Stieltjes transform of the empirical spectral measure of `X`, with the
imaginary part of `z` cut off at `N ^ 100` and the semicircle centering subtracted. Its smoothed
maximum over a finite set `J` of points at height `x` is a log-sum-exp with inverse temperature
`(log N) ^ 2` applied to the values divided by `log N`.

## Main definitions

* `MathlibExt.Probability.RandomMatrix.WignerSoftMaximum.centeredLogCharacteristic`: the value
  `α̃_z(X)`.
* `MathlibExt.Probability.RandomMatrix.WignerSoftMaximum.softMaximum`: the smoothed maximum
  `F_N(X)`.

## References

* P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic
  Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, §5.1.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomMatrix.WignerSoftMaximum

open MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem
  (empiricalSpectralMeasureHerm)

variable {N : ℕ} [NeZero N]

/-- **Centered log-characteristic value with a cutoff.** For a real symmetric $N\times N$
matrix $X$ with empirical spectral measure $\mu_X=N^{-1}\sum_j\delta_{\lambda_j(X)}$, write
$m_X(w)=\int(\lambda-w)^{-1}\,d\mu_X(\lambda)$ for its Stieltjes transform (Mathlib's
`resolventTransform`), and $\rho_{\mathrm{sc}}$ for the semicircle density. For a height $x$
and a point $z$ with real part $E$,
$$\widetilde\alpha_z(X)=N\log|-E-iN^{100}|-\operatorname{Im}\int_x^{N^{100}}Nm_X(E+i\eta)\,d\eta
-N\int_{\mathbb R}\log|(E+ix)-y|\,\rho_{\mathrm{sc}}(y)\,dy .$$ -/
noncomputable def centeredLogCharacteristic (x : ℝ) (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : X.IsSymm) (z : ℂ) : ℝ :=
  let E : ℝ := z.re
  let hW : (X.map Complex.ofReal).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr hX).map Complex.ofReal (fun r => by simp)
  let m : ℂ → ℂ := resolventTransform (empiricalSpectralMeasureHerm hW)
  N * Real.log ‖(-E : ℂ) - ((N : ℂ) ^ 100) * Complex.I‖ -
    (∫ η in x..((N : ℝ) ^ 100), (N : ℂ) * m (E + η * Complex.I)).im -
    N * ∫ y : ℝ, Real.log ‖((E : ℂ) + x * Complex.I) - y‖ * semicirclePDFReal y

/-- **Smoothed maximum of centered log-characteristic values.** Let $N\ge2$, let $X$ be a real
symmetric $N\times N$ matrix, fix $0<r<2$, $x\in[N^{-1},1]$, and a nonempty finite set
$J\subset\{E+ix:E\in\mathbb R,\ |E|<2-r\}$. With the centered log-characteristic values
$\widetilde\alpha_z(X)$ for $z\in J$, $\delta=(\log N)^2$ and $\nu=1/\log N$, the smoothed maximum
is
$$F_N(X)=\frac1\delta\log\sum_{z\in J}\exp(\delta\nu\widetilde\alpha_z(X)),$$
written with `Real.logSumExp` over the elements of $J$.
All logarithms are natural. The definition is given for every `N ≥ 1`, height and finite set;
the stated ranges of $N$, $x$ and $J$ are the domain of the source.

Source: P. Bourgade, P. Lopatto and O. Zeitouni, *Optimal Rigidity and Maximum of the
Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253,
https://doi.org/10.1007/s00039-025-00701-5, §5.1, (5.1)–(5.9); the log-sum-exp formula is (5.7)
with the parameter choices preceding (5.9). -/
noncomputable def softMaximum (x : ℝ) (J : Finset ℂ) (X : Matrix (Fin N) (Fin N) ℝ)
    (hX : X.IsSymm) : ℝ :=
  let δ : ℝ := Real.log N ^ 2
  let ν : ℝ := 1 / Real.log N
  (1 / δ) * Real.logSumExp (fun z : J => δ * ν * centeredLogCharacteristic x X hX z)

end MathlibExt.Probability.RandomMatrix.WignerSoftMaximum
