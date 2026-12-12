/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Petters' Morse-theoretic image counting

A light path through `k` lens planes is a point `θ : Fin k → ℝ²`, one angular position per lens
plane.
-/

open Set Matrix Polynomial
open scoped ContDiff

namespace WantedExt.Physics.GravitationalLensing

@[expose] public section

/-- The Morse index of a nondegenerate critical point with real symmetric Hessian matrix `H`:
the number of negative eigenvalues, counted with multiplicity, i.e. the number of negative roots
of the characteristic polynomial of `H`. -/
noncomputable def glMorseIndex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) : ℕ :=
  Multiset.card (H.charpoly.roots.filter (fun x => x < 0))

/-- The coordinate vector `e_{(i,a)}` of `(ℝ²)^k`: the `a`-th basis vector of the `i`-th lens
plane. -/
noncomputable def glPlaneBasis {k : ℕ} (p : Fin k × Fin 2) : Fin k → EuclideanSpace ℝ (Fin 2) :=
  Pi.single p.1 (EuclideanSpace.single p.2 1)

/-- The Hessian matrix `∂²T / ∂θ_{(i,a)} ∂θ_{(j,b)}` of a function on `(ℝ²)^k`. -/
noncomputable def glMultiHessian {k : ℕ} (T : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (θ : Fin k → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.of fun p q => fderiv ℝ (fderiv ℝ T) θ (glPlaneBasis p) (glPlaneBasis q)

/-- The product `L = L₁ × ⋯ × L_k` of punctured lens planes `Lᵢ = ℝ² \ Pᵢ`. -/
def glPuncturedProduct {k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (Fin k → EuclideanSpace ℝ (Fin 2)) :=
  {θ | ∀ i, θ i ∉ P i}

/-- The single-plane time-delay function with point masses `m_j` at `ξ_j` and continuous matter
of potential `ψ_c`: `T_β(θ) = |θ - β|²/2 - ∑_j m_j ln|θ - ξ_j| - ψ_c(θ)`. -/
noncomputable def glPointMassTimeDelay {g : ℕ} (m : Fin g → ℝ)
    (ξ : Fin g → EuclideanSpace ℝ (Fin 2)) (ψc : EuclideanSpace ℝ (Fin 2) → ℝ)
    (β θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖θ - β‖ ^ 2 / 2 - ∑ j, m j * Real.log ‖θ - ξ j‖ - ψc θ

end

/-- **Petters' image-counting theorem.** Multiplane thin-lens approximation with `k ≥ 1` lens
planes, the `i`-th carrying `gᵢ = |Pᵢ|` point masses at the points of `Pᵢ` and smooth
continuous matter; light paths from a source `β` are the critical points of the time-delay
function `T_β` on `L = ∏ (ℝ² \ Pᵢ)` (`glPuncturedProduct`). Assume `T_β` is smooth on `L`, Morse
(`β` off the caustics: nondegenerate Hessian at every critical point), bounded below, proper
on `L` (its sublevel sets in `L` are compact, i.e. `T_β → +∞` at the punctures and at infinity),
and its critical values are bounded above (so its critical points lie in a compact subset of `L`).
With `N` the number of images and `M₋` the number of critical points of odd Morse index
(`glMorseIndex`): `N` is finite, `N = 2 M₋ + ∏ (1 - gᵢ)` and `N ≥ ∏ (1 + gᵢ)`.

For one lens plane with `T_β(θ) = |θ - β|²/2 - ∑ m_j ln|θ - ξ_j| - ψ_c(θ)`
(`glPointMassTimeDelay`), masses `m_j > 0` at distinct `ξ_j`, smooth `ψ_c` with
`∇ψ_c(θ) = a θ + O(1)`, `a < 1`, and `β` off the caustics, the hypotheses hold and
`N = 2 n_sad + 1 - g`, `N ≥ g + 1`, with `n_sad` the saddle images (`det Hess T_β < 0`).

Sources: A. O. Petters, "Morse theory and gravitational microlensing", J. Math. Phys. 33 (1992),
1915–1931; A. O. Petters, "Multiplane gravitational lensing. I. Morse theory and image
counting", J. Math. Phys. 36 (1995), 4263–4275; A. O. Petters, H. Levine, J. Wambsganss,
*Singularity Theory and Gravitational Lensing* (Birkhäuser, 2001), Part III,
doi:10.1007/978-1-4612-0145-8. -/
public theorem_wanted petters_imageCounting :
    (∀ (k : ℕ) (P : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
      (T : (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ), 1 ≤ k →
      ContDiffOn ℝ ∞ T (glPuncturedProduct P) →
      (∀ θ ∈ glPuncturedProduct P, fderiv ℝ T θ = 0 → (glMultiHessian T θ).det ≠ 0) →
      (∃ b : ℝ, ∀ θ ∈ glPuncturedProduct P, b ≤ T θ) →
      (∀ c : ℝ, IsCompact {θ ∈ glPuncturedProduct P | T θ ≤ c}) →
      (∃ c : ℝ, ∀ θ ∈ glPuncturedProduct P, fderiv ℝ T θ = 0 → T θ ≤ c) →
      let crit := {θ ∈ glPuncturedProduct P | fderiv ℝ T θ = 0}
      crit.Finite ∧
      (crit.ncard : ℤ) =
        2 * {θ ∈ crit | Odd (glMorseIndex (glMultiHessian T θ))}.ncard +
          ∏ i, (1 - ((P i).card : ℤ)) ∧
      ∏ i, (1 + (P i).card) ≤ crit.ncard) ∧
    ∀ (g : ℕ) (m : Fin g → ℝ) (ξ : Fin g → EuclideanSpace ℝ (Fin 2))
      (ψc : EuclideanSpace ℝ (Fin 2) → ℝ) (a : ℝ) (β : EuclideanSpace ℝ (Fin 2)),
      (∀ j, 0 < m j) → Function.Injective ξ → ContDiff ℝ ∞ ψc → a < 1 →
      (∃ B : ℝ, ∀ θ, ‖gradient ψc θ - a • θ‖ ≤ B) →
      let T := glPointMassTimeDelay m ξ ψc β
      let crit := {θ | (∀ j, θ ≠ ξ j) ∧ fderiv ℝ T θ = 0}
      let hess := fun θ : EuclideanSpace ℝ (Fin 2) =>
        Matrix.of fun i j : Fin 2 => fderiv ℝ (fderiv ℝ T) θ
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)
      (∀ θ ∈ crit, (hess θ).det ≠ 0) →
      crit.Finite ∧
      (crit.ncard : ℤ) = 2 * {θ ∈ crit | (hess θ).det < 0}.ncard + 1 - g ∧
      g + 1 ≤ crit.ncard

end WantedExt.Physics.GravitationalLensing
