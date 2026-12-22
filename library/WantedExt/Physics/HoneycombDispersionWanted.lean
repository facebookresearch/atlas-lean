/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PhyslibExt.Chemistry.HoneycombTightBinding
public import WantedExt.Physics.KagomeTightBindingWanted

/-!
# Honeycomb nearest-neighbour dispersion relation

The Bloch ansatz is a wave on cells, not an element of the infinite lattice's `ℓ²` space.
The two components of a cell carry the same spatial phase, with no shift for the B site.
-/

namespace WantedExt.Physics

open Complex
open scoped InnerProductSpace ComplexConjugate

/-- **Honeycomb nearest-neighbour dispersion relation.** Let `v₁, v₂` generate the honeycomb
Bravais lattice of bond length `a > 0`, and let `k₁, k₂` be their reciprocal basis with
`kᵢ · vⱼ = 2π δᵢⱼ`. Take `k` strictly closer to zero than to any nonzero reciprocal lattice
point. Use real hopping `t ≠ 0` with prefactor `+t` and A-to-B cell offsets `0, -v₁, -v₂`.
For example, the bonds at an A site in `honeycombSites` have these offsets when `v₁, v₂`
are the negatives of the generators displayed in `honeycombBravais`.

For real energy `E` and a nonzero constant complex amplitude `α` (A at index `0`, B at `1`),
the wave `α exp(-i E T) exp(i k · (n v₁ + m v₂))` solves `i ∂ψ/∂T = t ∑ ψ` over the three
neighbours at every cell and time if and only if `α` is an eigenvector of
`t !![0, conj q; q, 0]` for `E`, where `q = 1 + exp(i k · v₁) + exp(i k · v₂)`.
Such an amplitude exists if and only if `E` is one of `±|t| ‖q‖`.

The underscored hypotheses specify the physical lattice, zone and nonzero hopping, even
though substituting the wave into the cell equations does not require these restrictions.

Source: [C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, *Honeycomb Schrödinger operators
in the strong binding regime*
(arXiv:1610.04930v2, §1.2, Eqs. (1.1)–(1.4)) (not read; unverified)][fefferman2018honeycomb]. -/
public theorem_wanted honeycomb_nearestNeighbourDispersion {a : ℝ} (_ha : 0 < a)
    (v₁ v₂ k₁ k₂ k : EuclideanSpace ℝ (Fin 2))
    (_hΛ : (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) '' triangularLattice v₁ v₂ =
      honeycombBravais a)
    (_hdual : ⟪k₁, v₁⟫_ℝ = 2 * Real.pi ∧ ⟪k₁, v₂⟫_ℝ = 0 ∧
      ⟪k₂, v₁⟫_ℝ = 0 ∧ ⟪k₂, v₂⟫_ℝ = 2 * Real.pi)
    (_hk : ∀ G ∈ triangularLattice k₁ k₂, G ≠ 0 → dist k 0 < dist k G)
    (t : ℝ) (_ht : t ≠ 0) (E : ℝ) :
    let q := 1 + exp (I * ⟪k, v₁⟫_ℝ) + exp (I * ⟪k, v₂⟫_ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • !![0, conj q; q, 0]
    let ψ (α : Fin 2 → ℂ) (s : Fin 2) (n m : ℤ) (T : ℝ) :=
      α s * exp (-I * E * T) * exp (I * ⟪k, n • v₁ + m • v₂⟫_ℝ)
    let solves (α : Fin 2 → ℂ) : Prop := ∀ (n m : ℤ) (T : ℝ),
      HasDerivAt (ψ α 0 n m)
        (-I * t * (ψ α 1 n m T + ψ α 1 (n - 1) m T + ψ α 1 n (m - 1) T)) T ∧
      HasDerivAt (ψ α 1 n m)
        (-I * t * (ψ α 0 n m T + ψ α 0 (n + 1) m T + ψ α 0 n (m + 1) T)) T
    (∀ α : Fin 2 → ℂ, α ≠ 0 → (solves α ↔ Module.End.HasEigenvector C.toLin' (E : ℂ) α)) ∧
      ((∃ α : Fin 2 → ℂ, α ≠ 0 ∧ solves α) ↔ E ∈ ({-(|t| * ‖q‖), |t| * ‖q‖} : Set ℝ))

end WantedExt.Physics
