/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.QuantumMechanics.TightBindingImpurityChain
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Dispersion and bandwidth of the one-dimensional nearest-neighbour tight-binding chain

For lattice spacing `a > 0`, on-site energy `ε₀` and nearest-neighbour hopping `-t`, the dispersion
`E(k) = ε₀ - 2t cos(ka)` on `[-π/a, π/a]` has bandwidth `4|t|`. For `t > 0`, the discrete Fourier
transform diagonalizes the Hamiltonian on `ℓ²(ℤ)`.

## Main declarations

* `tightBindingDispersion`: the dispersion relation `E(k) = ε₀ - 2t cos(ka)`.
* `brillouinZoneMeasure`: the Fourier measure `(a/(2π)) dk` on `[-π/a, π/a]`.
* `tightBinding_dispersion_bandwidth`: Fourier diagonalization, spectrum, extrema and
  exact bandwidth, including the `t < 0` and `t = 0` cases.

## Sources

* N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976),
  Chapter 10, pp. 176–182.
* R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III
  (Basic Books, 2010), Section 13-2.
* S. H. Simon, *The Oxford Solid State Basics* (Oxford University Press, 2013), Chapter 11,
  Section 11.2, pp. 103–106.
-/

@[expose] public section

namespace WantedExt.Physics.TightBindingDispersion

open Domains.Physics.QuantumMechanics.TightBindingImpurityChain

/-- **Dispersion of the one-dimensional nearest-neighbour tight-binding chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10; Feynman, Leighton and Sands, *The Feynman Lectures
on Physics*, Vol. III, Section 13-2; Simon, *The Oxford Solid State Basics*, Chapter 11,
Section 11.2).

For real parameters $\varepsilon_0$, $t$, $a$ and wave number $k$, the dispersion is
$E(k) = \varepsilon_0 - 2t\cos(ka)$. For lattice spacing $a > 0$, the first Brillouin zone is
$[-\pi/a, \pi/a]$ and the hopping matrix element is $-t$. When also $t > 0$, this is the free
dispersion in
`Domains.Physics.QuantumMechanics.TightBindingImpurityChain.tightBinding_impurityChain`, with
$F = 0$, $A = t$, $E_0 = \varepsilon_0$ and $b = a$. -/
noncomputable def tightBindingDispersion (ε₀ t a k : ℝ) : ℝ :=
  ε₀ - 2 * t * Real.cos (k * a)

/-- **Fourier measure on the first Brillouin zone of the one-dimensional chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10).

For real lattice parameter $a$, `brillouinZoneMeasure` $a$ is Lebesgue measure on $\mathbb R$,
scaled by `ENNReal.ofReal` $(a/(2\pi))$ and restricted to $[-\pi/a, \pi/a]$. For $a > 0$ its density
on that interval is $a/(2\pi)$; for $a \le 0$ it is the zero measure. -/
noncomputable def brillouinZoneMeasure (a : ℝ) : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (a / (2 * Real.pi)) • MeasureTheory.volume).restrict
    (Set.Icc (-Real.pi / a) (Real.pi / a))

/-- **Dispersion and bandwidth of the one-dimensional nearest-neighbour tight-binding chain**
(For the plane-wave dispersion and band edges, see Feynman, Leighton and Sands, *The Feynman
Lectures on Physics*, Vol. III, §13-2, Eq. (13.13) and Fig. 13-3. For tight-binding background, see
Ashcroft and Mermin, *Solid State Physics*, Chapter 10, pp. 176–182, and Simon, *The Oxford Solid
State Basics*, Chapter 11, §11.2, pp. 103–106.)

Let `a > 0`, `ε₀ ∈ ℝ` and `t ∈ ℝ`, and let `H = tightBindingHamiltonian ε₀ t 0` be the
translation-invariant nearest-neighbour tight-binding Hamiltonian on `ℓ²(ℤ; ℂ)`.

1. For `t > 0`: every bounded operator `T` on `ℓ²(ℤ)` restricting `H` that is self-adjoint
   (such a `T` exists by `tightBinding_impurityChain`) is conjugated by the unitary discrete
   Fourier transform `F` from `ℓ²(ℤ)` onto `L²([-π/a, π/a], (a/(2π)) dk)` — pinned by
   `F δ_n = exp(-i k n a)` a.e. on lattice basis vectors `lp.single 2 n 1`, which fixes `F` by
   linearity and continuity — to the operator of multiplication by `E(k) = ε₀ - 2t cos(ka)`;
   the spectrum of `T` is purely continuous and equals the closed interval
   `[ε₀ - 2t, ε₀ + 2t]`.
2. For `t > 0`, over `k ∈ [-π/a, π/a]` the dispersion `E` is even, strictly increasing on
   `[0, π/a]` and strictly decreasing on `[-π/a, 0]`, attains its unique minimum
   `E_min = ε₀ - 2t` at the zone center `k = 0` and its maximum `E_max = ε₀ + 2t` at the zone
   boundaries `k = ±π/a`, and the exact bandwidth is `W = E_max - E_min = 4t`.
3. For `t < 0` the dispersion keeps the same formula with minimum `ε₀ - 2|t|` at `k = ±π/a`,
   maximum `ε₀ + 2|t|` at `k = 0`, and bandwidth `4|t|`; for `t = 0` the band collapses to the
   flat level `ε₀`.

The conjugation identity is stated as equality in `L²` with the multiplication action holding
almost everywhere, the `L²` reading of the pointwise identity
`(F H F⁻¹ ψ̂)(k) = E(k)ψ̂(k)`. The Fourier convention is `δ_n ↦ exp(-i k n a)`; since `E` is
even, the opposite sign gives the same conjugation. -/
theorem_wanted tightBinding_dispersion_bandwidth {ε₀ t a : ℝ} (ha : 0 < a) :
    (0 < t →
      (∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        (∀ x, ⇑(T x) = tightBindingHamiltonian ε₀ t 0 ⇑x) →
        IsSelfAdjoint T →
        (∃ F : lp (fun _ : ℤ => ℂ) 2 ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a),
          (∀ n : ℤ, ⇑(F (lp.single 2 n (1 : ℂ))) =ᵐ[brillouinZoneMeasure a] fun k =>
            Complex.exp (-(↑(k * n * a)) * Complex.I)) ∧
          ∃ M : MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a) →L[ℂ]
            MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a),
            (∀ y, ⇑(M y) =ᵐ[brillouinZoneMeasure a] fun k =>
              ↑(tightBindingDispersion ε₀ t a k) * ⇑y k) ∧
            ∀ x, F (T x) = M (F x)) ∧
        spectrum ℂ T = Complex.ofReal '' (Set.Icc (ε₀ - 2 * t) (ε₀ + 2 * t)) ∧
        ∀ μ : ℂ, ¬ Module.End.HasEigenvalue T.toLinearMap μ) ∧
      (∀ k : ℝ, tightBindingDispersion ε₀ t a (-k) = tightBindingDispersion ε₀ t a k) ∧
      StrictMonoOn (tightBindingDispersion ε₀ t a) (Set.Icc 0 (Real.pi / a)) ∧
      StrictAntiOn (tightBindingDispersion ε₀ t a) (Set.Icc (-Real.pi / a) 0) ∧
      tightBindingDispersion ε₀ t a 0 = ε₀ - 2 * t ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        ε₀ - 2 * t ≤ tightBindingDispersion ε₀ t a k) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ - 2 * t → k = 0) ∧
      tightBindingDispersion ε₀ t a (Real.pi / a) = ε₀ + 2 * t ∧
      tightBindingDispersion ε₀ t a (-Real.pi / a) = ε₀ + 2 * t ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k ≤ ε₀ + 2 * t) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ + 2 * t → k = Real.pi / a ∨ k = -Real.pi / a) ∧
      (ε₀ + 2 * t) - (ε₀ - 2 * t) = 4 * t) ∧
    (t < 0 →
      tightBindingDispersion ε₀ t a 0 = ε₀ + 2 * |t| ∧
      tightBindingDispersion ε₀ t a (Real.pi / a) = ε₀ - 2 * |t| ∧
      tightBindingDispersion ε₀ t a (-Real.pi / a) = ε₀ - 2 * |t| ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k ≤ ε₀ + 2 * |t|) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ + 2 * |t| → k = 0) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        ε₀ - 2 * |t| ≤ tightBindingDispersion ε₀ t a k) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ - 2 * |t| → k = Real.pi / a ∨ k = -Real.pi / a) ∧
      (ε₀ + 2 * |t|) - (ε₀ - 2 * |t|) = 4 * |t|) ∧
    (t = 0 → ∀ k : ℝ, tightBindingDispersion ε₀ t a k = ε₀)

end WantedExt.Physics.TightBindingDispersion
