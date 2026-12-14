/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum

/-!
# Eigenvalues of a diffusive neural field with exponential kernels

For the diffusive neural field of `Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum`, Spek,
Kuznetsov and van Gils reduce the eigenvectors of the generator `A` of the linearized semigroup to
the nontrivial solutions in `D(B)` of the characteristic equation `Δ(λ) q = 0` (Theorem 28), and,
for exponential kernels, the eigenvalues to a determinant condition on two finite matrices
(Theorem 36).

## References

* [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
  (Theorems 28 and 36)][spek2020neural].
-/

@[expose] public section

open MeasureTheory Set Domains.Biology.Neuroscience.DelayedDiffusiveKernel
open Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum
open scoped Matrix

namespace WantedExt.Biology.Neuroscience.DelayedDiffusiveSpectrumWanted

/-- **Eigenvectors of the linearized neural field** (Spek, Kuznetsov and van Gils, Theorem 28). For
the diffusive neural field `K` and a firing law of slope `s` at zero, a history `ψ` is an
eigenvector of the generator `A` of the linearized semigroup for `z` if and only if
`ψ(θ)(x) = e^{z θ} q(x)` for a profile `q ∈ D(B)` (the restriction to `[-1, 1]` of a twice
continuously differentiable `q` with `q'(±1) = 0`) that is not identically zero on `[-1, 1]` and
solves the characteristic equation `Δ(z) q = 0` on `[-1, 1]`.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Theorem 28, p. 19, and Section 3, p. 24)][spek2020neural]. -/
public theorem_wanted isGeneratorEigenpair_iff (K : ExpKernelField) (s : ℝ) (z : ℂ)
    (ψ : History K.h ℂ) :
    IsGeneratorEigenpair K s z ψ ↔ ∃ q : ℝ → ℂ, ∃ hq : ContDiff ℝ 2 q,
      deriv q (-1) = 0 ∧ deriv q 1 = 0 ∧ (∃ x : Site, q x ≠ 0) ∧
      (∀ x : Site, characteristicResidual K s z q hq.continuous x = 0) ∧
      ∀ θ : Icc (-K.h) 0, ∀ x : Site, ψ (θ, x) = Complex.exp (z * (θ : ℝ)) * q x

/-- **The determinant condition for the eigenvalues of a diffusive neural field with exponential
kernels** (Spek, Kuznetsov and van Gils, Theorem 36). Let `K` have `n` exponential kernels and the
firing law slope `s ≠ 0` at zero. Let `z ∈ ℂ` be such that the characteristic polynomial `P_z` has
the `2(n + 1)` distinct roots `±ρ₁, …, ±ρ_{n+1}`, and `z ∉ L`, that is, no shifted decay `kⱼ(z)`
equals any `±ρₘ`. Then:

* `z` is an eigenvalue of the generator `A` of the linearized semigroup if and only if
  `det S_{z,even} · det S_{z,odd} = 0`;
* the eigenvectors for `z` are the histories `ψ(θ)(x) = e^{z θ} Σₘ (aₘ cosh(ρₘ x) + bₘ sinh(ρₘ x))`
  with `(a, b) ≠ 0`, `S_{z,even} a = 0` and `S_{z,odd} b = 0`.

The source states the eigenvectors for `det S_{z,even} = 0` and for `det S_{z,odd} = 0`
separately, as `e^{z θ} Σₘ aₘ cosh(ρₘ x)` and `e^{z θ} Σₘ bₘ sinh(ρₘ x)` with `a` and `b` in the
null spaces; the second clause states their sums, which its substitution (55)–(58) gives.

Source: [Spek, Kuznetsov and van Gils, *Neural field models with transmission delays and diffusion*
(Theorem 36 and (55)–(60), p. 28, with (50) and (52), p. 26)][spek2020neural]. -/
public theorem_wanted isGeneratorEigenpair_iff_boundaryMatrix (K : ExpKernelField) (s : ℝ)
    (hs : s ≠ 0) (z : ℂ) (ρ : Fin (K.n + 1) → ℂ)
    (hroot : ∀ m, characteristicPolynomial K s z (ρ m) = 0)
    (hdistinct : Function.Injective (Sum.elim ρ fun m => -ρ m))
    (hL : ∀ j m, kernelRate K j z ≠ ρ m ∧ kernelRate K j z ≠ -ρ m) :
    ((∃ ψ, IsGeneratorEigenpair K s z ψ) ↔
      (evenBoundaryMatrix K z ρ).det * (oddBoundaryMatrix K z ρ).det = 0) ∧
    ∀ ψ : History K.h ℂ, IsGeneratorEigenpair K s z ψ ↔
      ∃ a b : Fin (K.n + 1) → ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ evenBoundaryMatrix K z ρ *ᵥ a = 0 ∧
        oddBoundaryMatrix K z ρ *ᵥ b = 0 ∧ ∀ θ : Icc (-K.h) 0, ∀ x : Site,
          ψ (θ, x) = Complex.exp (z * (θ : ℝ)) * hyperbolicProfile ρ a b x

end WantedExt.Biology.Neuroscience.DelayedDiffusiveSpectrumWanted
