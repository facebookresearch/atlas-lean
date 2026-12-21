/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-!
# Relativistic kinetic energy forms of charged quantum particles

Fourier-multiplier kinetic energies for the relativistic stability-of-matter statements, in
Hartree atomic units with speed of light $c$. The Fourier transform on $\mathbb{R}^{3n}$ is
$\hat f(\xi) = \int e^{-2\pi i x \cdot \xi} f(x) \, dx$, so that $-\Delta_i$ acts as
multiplication by $4\pi^2 |\xi_i|^2$ and $\sqrt{-\Delta_i}$ as multiplication by
$2\pi |\xi_i|$. The kinetic energy of one particle with symbol $t$ is the quadratic form
$\int t(|\xi|) |\hat f(\xi)|^2 \, d\xi$.
-/

@[expose] public section

namespace Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- The Fourier transform $\hat f(\xi) = \int_{\mathbb{R}^{3n}} e^{-2\pi i x \cdot \xi} f(x) \,
dx$ of a complex function on $(\mathbb{R}^3)^n$, where $x \cdot \xi = \sum_{i=1}^{n}
\sum_{a=1}^{3} x_{i,a} \xi_{i,a}$; it is $0$ at $\xi$ when the integrand is not integrable.

Source: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles in
quantum mechanics, lecture notes, arXiv:1805.03063v1, §2.3, p. 9, with equation (2.7) relating
derivatives to multiplication; that source uses the factor $(2\pi)^{-n/2}$ and the phase
$e^{-i \xi \cdot x}$, and the transform here is $(2\pi)^{3n/2}$ times that one evaluated at
$2\pi\xi$. The value $0$ where the integrand is not integrable is a convention of this module. -/
noncomputable def fourierFn {n : ℕ} (f : ParticlePositions n → ℂ) (ξ : ParticlePositions n) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, ∑ a, x i a * ξ i a : ℝ) : ℂ)) * f x

/-- The kinetic energy form of $n$ particles with one-particle symbol $t$,

$$\sum_{\sigma} \int_{\mathbb{R}^{3n}} \Big(\sum_{i=1}^{n} t(|\xi_i|)\Big)
  |\hat\psi(\sigma, \xi)|^2 \, d\xi,$$

where $\hat\psi(\sigma, \cdot)$ is the Fourier transform of the spin component
$\psi(\sigma, \cdot)$; the integral is $0$ when the integrand is not integrable.

Sources: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles
in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.3, equations (3.23)–(3.24), p. 24, where
momentum acts on the Fourier transform as multiplication, and §2.4, equations (2.8)–(2.9), p. 9;
R. L. Frank, E. H. Lieb and R. Seiringer, Hardy-Lieb-Thirring inequalities for fractional
Schrödinger operators, J. Amer. Math. Soc. 21 (2008), 925–950, arXiv:math/0610593v2, §2.1, equation
(2.1), p. 4, for the kinetic energy $\int |\xi|^{2s} |\hat u(\xi)|^2 \, d\xi$ of $(-\Delta)^s$. Both
use the Fourier transform with the factor $(2\pi)^{-d/2}$ and the phase $e^{-i \xi \cdot x}$, for
which momentum is $\xi$ rather than $2\pi\xi$. -/
noncomputable def kineticFormFourier {n q : ℕ} (t : ℝ → ℝ) (φ : SpinWaveFn n q) : ℝ :=
  ∑ σ, ∫ ξ, (∑ i, t (euclidDist3 (ξ i) 0)) * ‖fourierFn (φ σ) ξ‖ ^ 2

/-- The symbol $k \mapsto 2\pi c k$ of the massless relativistic kinetic energy
$c\sqrt{-\Delta}$, as a function of $k = |\xi|$.

Sources: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles
in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.1, Remark 3.5, p. 17, the massless
kinetic energy $c|p|$; E. H. Lieb, Quantum mechanics, the stability of matter and quantum
electrodynamics, arXiv:math-ph/0401004v1, §3, pp. 9–10, the kinetic energy $|p| = \sqrt{-\Delta}$ in
units with $mc^2 = 1$. With the Fourier transform of this module, $p = 2\pi\xi$. -/
noncomputable def masslessSymbol (c : ℝ) (k : ℝ) : ℝ := c * (2 * Real.pi * k)

/-- The symbol $k \mapsto \sqrt{(2\pi c k)^2 + c^4} - c^2$ of the relativistic kinetic energy
$\sqrt{-c^2\Delta + c^4} - c^2$ of a particle of mass $1$, as a function of $k = |\xi|$.

Sources: D. Lundholm, Methods of modern mathematical physics: Uncertainty and exclusion principles
in quantum mechanics, lecture notes, arXiv:1805.03063v1, §3.1, Remark 3.5, p. 17, the kinetic energy
$\sqrt{m^2 c^4 + c^2 p^2} - mc^2$, here with $m = 1$; E. H. Lieb, Quantum mechanics, the stability
of matter and quantum electrodynamics, arXiv:math-ph/0401004v1, §1.4, p. 5, and §3, p. 9, the
kinetic energy $\sqrt{p^2 + 1}$ in units with $mc^2 = 1$. With the Fourier transform of this module,
$p = 2\pi\xi$. -/
noncomputable def massiveSymbol (c : ℝ) (k : ℝ) : ℝ :=
  Real.sqrt ((c * (2 * Real.pi * k)) ^ 2 + c ^ 4) - c ^ 2

/-- The relativistic energy form of $N$ electrons, of charge $-1$, in the field of $K$ clamped
nuclei of charges $Z_k$ at $R_k$: the kinetic energy form with one-particle symbol $t$ plus
$\sum_{\sigma} \int V_c(x) |\psi(\sigma, x)|^2 \, dx$, where $V_c$ is the full Coulomb energy

$$V_c(x) = \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|}
  - \sum_{i=1}^{N} \sum_{k=1}^{K} \frac{Z_k}{|x_i - R_k|}
  + \sum_{1 \le k < l \le K} \frac{Z_k Z_l}{|R_k - R_l|}.$$

Each integral is $0$ when its integrand is not integrable.

Sources: E. H. Lieb, Quantum mechanics, the stability of matter and quantum electrodynamics,
arXiv:math-ph/0401004v1, §3, p. 10, the Hamiltonian $\sum_i |p_i| + \alpha V_c$ in units with
$mc^2 = 1$, with $V_c$ from §2, equation (4), p. 6; D. Lundholm, Methods of modern mathematical
physics: Uncertainty and exclusion principles in quantum mechanics, lecture notes,
arXiv:1805.03063v1, §3.1, Remark 3.5, p. 17, for the massive kinetic energy. -/
noncomputable def relativisticForm {N q K : ℕ} (t : ℝ → ℝ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (φ : SpinWaveFn N q) : ℝ :=
  kineticFormFourier t φ + ∫ p, coulombPotential (fun _ => -1) Z R (nuclearRepulsion Z R) p.2 *
    ‖onConfig φ p‖ ^ 2 ∂configMeasure N q

end Domains.Chemistry.StabilityOfMatter
