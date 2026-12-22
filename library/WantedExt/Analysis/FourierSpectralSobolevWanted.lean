/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Analysis.Fourier.SpectralInterpolation

/-!
# Fourier spectral approximation in periodic Sobolev spaces

Periodic Sobolev seminorms and norms of real order defined through Fourier coefficients on the
circle of length $2\pi$, and the target statement bounding the errors of the truncated Fourier
projection and of equispaced trigonometric interpolation in these norms.

## References

* [C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*][canuto2006spectral]
-/

@[expose] public section

noncomputable section

namespace WantedExt.Analysis.FourierSpectralSobolev

open MeasureTheory Filter
open scoped ContDiff
open WantedExt.Analysis.SpectralInterpolationWanted (sampledFourierSum truncation)

/-- **Periodic Sobolev seminorm of real order.** For a real number $s$ and a function
$u : \mathbb{R}/2\pi\mathbb{Z} \to \mathbb{C}$ with Fourier coefficients
$\hat u_k = \frac{1}{2\pi}\int_0^{2\pi} u(x)\, e^{-ikx}\, dx$ (taken to be $0$ when the integrand
is not integrable), the seminorm is
$|u|_{H^s} = \bigl(2\pi \sum_{k \in \mathbb{Z}} |k|^{2s} |\hat u_k|^2\bigr)^{1/2}$, with the
convention $0^0 = 1$, so that the term $k = 0$ counts only when $s = 0$. The series is taken to
be $0$ when it is not summable. -/
def sobolevSeminorm (s : ℝ) (u : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  Real.sqrt (2 * Real.pi * ∑' k : ℤ, |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff u k‖ ^ 2)

/-- **Periodic Sobolev norm of real order.** For a real number $s$ and a function
$u : \mathbb{R}/2\pi\mathbb{Z} \to \mathbb{C}$ with Fourier coefficients $\hat u_k$, the norm is
$\|u\|_{H^s} = \bigl(2\pi \sum_{k \in \mathbb{Z}} (1 + k^2)^s |\hat u_k|^2\bigr)^{1/2}$. This
choice of weight is this definition's convention. The series is taken to be $0$ when it is not
summable. -/
def sobolevNorm (s : ℝ) (u : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  Real.sqrt (2 * Real.pi * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖fourierCoeff u k‖ ^ 2)

/-- **Membership in the periodic Sobolev space $H^s$.** A function
$u : \mathbb{R}/2\pi\mathbb{Z} \to \mathbb{C}$ lies in $H^s$ when it is square integrable and the
series $\sum_{k \in \mathbb{Z}} |k|^{2s} |\hat u_k|^2$ of its Fourier coefficients converges. -/
def MemSobolev (s : ℝ) (u : AddCircle (2 * Real.pi) → ℂ) : Prop :=
  MemLp u 2 ∧ Summable fun k : ℤ => |(k : ℝ)| ^ (2 * s) * ‖fourierCoeff u k‖ ^ 2

/-- **Fourier spectral projection and interpolation estimates in periodic Sobolev spaces.**
Let $N = 2M$ with $M \ge 1$. On $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, the truncated Fourier
projection is $P_N u = \sum_{k=-M}^{M-1} \hat u_k e^{ikx}$, and the trigonometric interpolant
$I_N u = \sum_{k=-M}^{M-1} \tilde u_k e^{ikx}$ uses the coefficients
$\tilde u_k = \frac1N \sum_{j=0}^{N-1} u(x_j) e^{-ikx_j}$ of the samples at $x_j = 2\pi j/N$.
The seminorm is $|u|_{H^s}^2 = 2\pi \sum_k |k|^{2s} |\hat u_k|^2$, the norm is
$\|u\|_{H^s}^2 = 2\pi \sum_k (1 + k^2)^s |\hat u_k|^2$ (this declaration's choice of norm), and
$u \in H^s$ means that $u$ is square integrable and the series defining $|u|_{H^s}$ converges. For
the interpolation clauses $u$ is continuous, so that its samples are defined.

1. For all real $0 \le \ell \le s$ and every $u \in H^s$,
   $|u - P_N u|_{H^\ell} \le (N/2)^{\ell - s} |u|_{H^s}$.
2. For every real $s > 1/2$ there is $C > 0$, depending only on $s$, such that for all real
   $0 \le \ell \le s$, all $N$ and every continuous $u \in H^s$,
   $\|u - I_N u\|_{H^\ell} \le C N^{\ell - s} |u|_{H^s}$.
3. If $u$ is infinitely differentiable, then for all real $\ell \ge 0$ and $m > 0$ there is $C$
   with $\|u - P_N u\|_{H^\ell} \le C N^{-m}$ and $\|u - I_N u\|_{H^\ell} \le C N^{-m}$ for all
   $N$.
4. Let $\alpha > 0$, and let $F$ be holomorphic on the strip $|\operatorname{Im} z| < \alpha$
   with $F(x) = u(x)$ for real $x$. If $F$ is bounded on the strip, there is $C$ with
   $\|u - I_N u\|_{L^2(\mathbb{T})} \le C e^{-\alpha N/2}$ for all $N$. Without boundedness, for
   every $\varepsilon > 0$ there is $C$ with
   $\|u - I_N u\|_{L^2(\mathbb{T})} \le C e^{-(\alpha - \varepsilon) N/2}$ for all $N$. Here
   $L^2(\mathbb{T})$ uses the measure of total mass $2\pi$.

Source: [C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods:
Fundamentals in Single Domains* (§5.1.2, p. 269, and §5.1.3, p. 272)][canuto2006spectral]
(not read; unverified). -/
theorem_wanted projection_and_interpolation_error_bounds :
    (∀ (N M : ℕ), N = 2 * M → 1 ≤ M → ∀ ℓ s : ℝ, 0 ≤ ℓ → ℓ ≤ s →
      ∀ u : AddCircle (2 * Real.pi) → ℂ, MemSobolev s u →
        sobolevSeminorm ℓ (fun x => u x - ∑ k ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            fourierCoeff u k • fourier k x) ≤
          ((N : ℝ) / 2) ^ (ℓ - s) * sobolevSeminorm s u) ∧
    (∀ s : ℝ, 1 / 2 < s → ∃ C > 0, ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ s →
      ∀ (N M : ℕ) [NeZero N], N = 2 * M → 1 ≤ M →
        ∀ u : C(AddCircle (2 * Real.pi), ℂ), MemSobolev s ⇑u →
          sobolevNorm ℓ (fun x => u x - sampledFourierSum N M u x) ≤
            C * (N : ℝ) ^ (ℓ - s) * sobolevSeminorm s ⇑u) ∧
    (∀ u : C(AddCircle (2 * Real.pi), ℂ),
      ContDiff ℝ ∞ (fun x : ℝ => u (x : AddCircle (2 * Real.pi))) →
      ∀ ℓ m : ℝ, 0 ≤ ℓ → 0 < m → ∃ C : ℝ,
        ∀ (N M : ℕ) [NeZero N], N = 2 * M → 1 ≤ M →
          sobolevNorm ℓ (fun x => u x - truncation M u x) ≤ C * (N : ℝ) ^ (-m) ∧
          sobolevNorm ℓ (fun x => u x - sampledFourierSum N M u x) ≤ C * (N : ℝ) ^ (-m)) ∧
    (∀ (u : C(AddCircle (2 * Real.pi), ℂ)) (α : ℝ) (F : ℂ → ℂ), 0 < α →
      DifferentiableOn ℂ F {z : ℂ | |z.im| < α} →
      (∀ x : ℝ, F x = u (x : AddCircle (2 * Real.pi))) →
      ((∃ B : ℝ, ∀ z : ℂ, |z.im| < α → ‖F z‖ ≤ B) →
        ∃ C : ℝ, ∀ (N M : ℕ) [NeZero N], N = 2 * M → 1 ≤ M →
          eLpNorm (fun x => u x - sampledFourierSum N M u x) 2 volume ≤
            ENNReal.ofReal (C * Real.exp (-(α * N / 2)))) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ (N M : ℕ) [NeZero N], N = 2 * M → 1 ≤ M →
          eLpNorm (fun x => u x - sampledFourierSum N M u x) 2 volume ≤
            ENNReal.ofReal (C * Real.exp (-((α - ε) * N / 2)))))

end WantedExt.Analysis.FourierSpectralSobolev
