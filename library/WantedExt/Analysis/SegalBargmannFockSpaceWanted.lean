/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import MathlibExt.Analysis.InnerProductSpace.FockSpace

/-!
# The phase-space Segal–Bargmann–Fock space

The phase-space convention uses the weight $e^{-\pi|z|^2}$ and the coefficient model has one
coordinate for each multi-index. The one-dimensional standard-weight model is
`MathlibExt.Analysis.InnerProductSpace.FockSpace`.
-/

namespace MathlibExt.Analysis.InnerProductSpace.FockSpace

open MeasureTheory
open scoped BigOperators ComplexConjugate lp

local notation "Points" d:max => Fin d → ℂ
local notation "Coeffs" d:max => ℓ²(Fin d → ℕ, ℂ)

/-- The Segal–Bargmann–Fock space in dimension $d \ge 1$, in orthonormal monomial coordinates.
The target is an injective continuous complex-linear realization $T$ of
$\ell^2(\mathbb{N}^d,\mathbb{C})$ into the space of complex functions on $\mathbb{C}^d$ with the
topology of pointwise convergence. Write $dz$ for Lebesgue measure and
$d\mu(z)=e^{-\pi\sum_j|z_j|^2}\,dz$. The image of $T$ consists of exactly the entire functions
square-integrable for $\mu$. With the inner product linear in its first argument,
$\langle Ta,Tb\rangle=\int (Ta)(z)\overline{(Tb)(z)}\,d\mu(z)$ equals the coefficient-space inner
product in the same convention. This transports the complete Hilbert space structure to the image.

The map $T$ sends the $\alpha$-th coordinate vector to
$z\mapsto\sqrt{\pi^{|\alpha|}/\alpha!}\prod_j z_j^{\alpha_j}$, where $|\alpha|=\sum_j\alpha_j$ and
$\alpha!=\prod_j\alpha_j!$. Evaluation at $w$ satisfies
$|(Ta)(w)|\le e^{\pi\sum_j|w_j|^2/2}\|a\|$. The representing vector $k_w$ maps to the kernel
$K_w(z)=\exp(\pi\sum_j z_j\overline{w_j})$, with $(Ta)(w)=\langle Ta,K_w\rangle$.
Equivalently, in the normalized monomial coordinates it is given by

$$
(k_w)_\alpha=\prod_j\frac{\overline{\sqrt{\pi}\,w_j}^{\,\alpha_j}}{\sqrt{\alpha_j!}}
=\frac{\pi^{|\alpha|/2}\,\overline{w}^{\,\alpha}}{\sqrt{\alpha!}},
\qquad \overline{w}^{\,\alpha}=\prod_j\overline{w_j}^{\,\alpha_j}.
$$

In the standard-weight model, a sequence $c\in\ell^2(\mathbb N,\mathbb C)$ stands for
$g(\zeta)=\sum_{n=0}^\infty c_n\zeta^n/\sqrt{n!}$. For Taylor coefficients
$b_n=c_n/\sqrt{n!}$ the squared norm is $\sum_{n=0}^\infty n!\,|b_n|^2$, and the kernel at
$\eta$ is $\zeta\mapsto e^{\zeta\overline{\eta}}$. When $d=1$, the unitary $U$ acts on
coefficient sequences: $Ua$ stands for $\zeta\mapsto(Ta)(\zeta/\sqrt{\pi})$. Equivalently,
$U$ sends each coordinate vector to the corresponding standard-weight coordinate vector.
The dimension bound is the source's convention, not needed to form the target type.

Source: [V. Bargmann, *On a Hilbert space of analytic functions and an associated integral
transform, Part I* (§1)][bargmann1961hilbert];
[G. B. Folland, *Harmonic Analysis in Phase Space* (§1.6)][folland1989phase];
[K. Gröchenig, *Foundations of Time-Frequency Analysis* (§3.4)][grochenig2001foundations]. -/
public def_wanted segalBargmannFockSpace (d : ℕ) (_hd : 1 ≤ d) :
    let μ : Measure (Points d) := volume.withDensity fun z =>
      ENNReal.ofReal (Real.exp (-Real.pi * ∑ j, ‖z j‖ ^ 2))
    { T : Coeffs d →L[ℂ] (Points d → ℂ) //
      Function.Injective T ∧
      Set.range T = {F | AnalyticOnNhd ℂ F Set.univ ∧ MemLp F 2 μ} ∧
      (∀ a b : Coeffs d, inner ℂ b a = ∫ z, T a z * conj (T b z) ∂μ) ∧
      (∀ (α : Fin d → ℕ) (z : Points d),
        T (lp.single 2 α 1) z =
          (Real.sqrt (Real.pi ^ (∑ j, α j) / ∏ j, (α j).factorial) : ℂ) *
            ∏ j, z j ^ α j) ∧
      (∀ (a : Coeffs d) (w : Points d),
        ‖T a w‖ ≤ Real.exp (Real.pi * (∑ j, ‖w j‖ ^ 2) / 2) * ‖a‖) ∧
      (∀ w : Points d, ∃ k : Coeffs d,
        (∀ α : Fin d → ℕ, k α = ∏ j, fockKernel ((Real.sqrt Real.pi : ℂ) * w j) (α j)) ∧
        (∀ z : Points d, T k z = Complex.exp ((Real.pi : ℂ) * ∑ j, z j * conj (w j))) ∧
        ∀ a : Coeffs d, T a w = inner ℂ k a) ∧
      (d = 1 → ∃ U : Coeffs d ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ),
        (∀ n : ℕ, U (lp.single 2 (fun _ => n) 1) = fockMonomial n) ∧
        ∀ (a : Coeffs d) (ζ : ℂ),
          fockEval ζ (U a) = T a (fun _ => ζ / (Real.sqrt Real.pi : ℂ))) }

end MathlibExt.Analysis.InnerProductSpace.FockSpace
