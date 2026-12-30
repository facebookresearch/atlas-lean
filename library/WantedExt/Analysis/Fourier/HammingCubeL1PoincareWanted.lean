/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp $L^1$ Poincaré constant conjecture on the Hamming cube

Records the conjectured sharp dimension-free $L^1$ Poincaré inequality on the Boolean cube
$\{-1, 1\}^n$ with constant $\sqrt{\pi / 2}$ (optimization constant `11a`, reusing
`BoolCube` and `BooleanCube.flipCoord`).
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.HammingCubeL1PoincareWanted

open BooleanCube
open scoped BigOperators

/-- **Discrete gradient norm on the Boolean cube.** For a real function $f$ on the $n$-dimensional
Boolean cube `BoolCube n` and a point $x$, `discreteGradNorm f x` is the Euclidean discrete
gradient $|\nabla f|(x) = \left(\sum_{j=0}^{n-1} ((f(x) - f(x^{\oplus j})) / 2)^2\right)^{1/2}$,
where $x^{\oplus j} =$ `BooleanCube.flipCoord x j`. -/
noncomputable def discreteGradNorm {n : ℕ} (f : BoolCube n → ℝ) (x : BoolCube n) : ℝ :=
  Real.sqrt (∑ j : Fin n, ((f x - f (flipCoord x j)) / 2) ^ 2)

/-- **Sharp $L^1$ Poincaré constant conjecture on the Hamming cube.** For every $n \in \mathbb{N}$
and every real function $f$ on `BoolCube n` equipped with the uniform average `Finset.expect`,
$$\mathbb{E}|f(x) - \mathbb{E}f| \le \sqrt{\frac{\pi}{2}}\, \mathbb{E}|\nabla f|(x).$$

Combined with the classical lower bound $C_{11a} \ge \sqrt{\pi / 2}$ (from Pisier's Gaussian
$L^1$ Poincaré inequality and the central limit theorem), this inequality is equivalent to
$C_{11a} = \sqrt{\pi / 2}$. As of 13 December 2026, *Optimization Constants in Mathematics*
(constant 11a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) records upper
bounds $\pi / 2$ (Ben Efraim and Lust-Piquard, 2008), $\pi / 2 - \delta$ (Ivanisvili, Li,
van Handel and Volberg, 2019), and $\pi / 2 - 0.00013$ (Ivanisvili and Stone, 2024), and notes an
unrefereed self-archived preprint with Lean files by T. S. Tomar (doi:10.5281/zenodo.23715900,
2026) claiming $C_{11a} = \sqrt{\pi / 2}$, pending peer review. This `theorem_wanted` target
neither proves nor assumes the statement.

Source: G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Lecture Notes in Math.
**1206** (1986); L. Ben Efraim and F. Lust-Piquard, *Poincaré type inequalities on the discrete
cube and in the CAR algebra*, Probab. Theory Related Fields **141**(3–4) (2008), 569–602;
P. Ivanisvili, D. Li, R. van Handel and A. Volberg, *Improving constant in end-point Poincaré
inequality on Hamming cube*, arXiv:1811.05584 (2019); P. Ivanisvili and Y. Stone, *Sharpening the
gap between $L^1$ and $L^2$ norms*, arXiv:2407.04835 (2024); T. S. Tomar, *The $L^1$ Poincaré
constant of the Hamming cube*, https://doi.org/10.5281/zenodo.23715900 (2026, unrefereed);
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 11a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/11a.md. -/
public theorem_wanted hammingCubeL1PoincareConjecture (n : ℕ) (f : BoolCube n → ℝ) :
    (Finset.univ.expect fun x : BoolCube n => |f x - Finset.univ.expect f|) ≤
      Real.sqrt (Real.pi / 2) * (Finset.univ.expect fun x : BoolCube n => discreteGradNorm f x)

end MathlibExt.Analysis.Fourier.HammingCubeL1PoincareWanted
