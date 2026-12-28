/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Physlib.Relativity.PauliMatrices.Basic

/-! # Energy spectrum of the free Dirac Hamiltonian -/

open Matrix

namespace WantedExt.Physics

/-- Let `c > 0`, `m ≥ 0` and `p ∈ ℝ³`. In the Dirac representation the two blocks of a
spinor are indexed by `Fin 2 ⊕ Fin 2`. The gamma matrices satisfy the Clifford relations
for signature `(+---)`, with Hermitian time component and skew-Hermitian spatial components.
The four matrices `β = γ⁰`, `αⱼ = β γʲ` are pairwise anticommuting Hermitian involutions.

On all of `ℂ⁴`, `H = c ∑ⱼ pⱼ αⱼ + mc² β` is Hermitian and traceless, with square `ε(p)² I`,
where `ε(p) = √(c² p·p + m² c⁴)`. This energy is positive exactly when `m > 0` or `p ≠ 0`.
Then the only eigenvalues are `E = ±ε(p)`, each of multiplicity two, with orthogonal
projection `P(E) = (I + H/E)/2` onto its eigenspace. At zero energy `H` vanishes and the
zero eigenspace has dimension four. The negative branch is unbounded below.

For `m > 0` the two branches have ranges `[mc², ∞)` and `(-∞, -mc²]`. With nonzero real
`ℏ` in the phase denominator and nonzero spinor `u`, the wave `exp(i(p·x - Et)/ℏ) u`
solves `iℏ ∂ₜψ = -iℏc ∑ⱼ αⱼ ∂ⱼψ + mc² βψ` exactly for `E = ±ε(p)` and `P(E) u = u`.

Source: ATLAS, *Energy spectrum of the free Dirac Hamiltonian*, theorem, parts 1–4,
in *Quantum theory and particle statistics*, *The Dirac electron*. -/
public theorem_wanted free_dirac_hamiltonian_energy_spectrum
    (c m : ℝ) (hc : 0 < c) (hm : 0 ≤ m) (p : Fin 3 → ℝ) :
    let σ (j : Fin 3) := PauliMatrix.pauliMatrix (Sum.inr j)
    let β : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 1 0 0 (-1)
    let spatial (j : Fin 3) := fromBlocks 0 (σ j) (-σ j) 0
    let γ := ![β, spatial 0, spatial 1, spatial 2]
    let η (μ ν : Fin 4) : ℂ := if μ = ν then (if μ = 0 then 1 else -1) else 0
    let α (j : Fin 3) := β * γ j.succ
    let A := ![β, α 0, α 1, α 2]
    let H := (c : ℂ) • (∑ j, (p j : ℂ) • α j) + ((m * c ^ 2 : ℝ) : ℂ) • β
    let ε (q : Fin 3 → ℝ) := Real.sqrt (c ^ 2 * (q ⬝ᵥ q) + m ^ 2 * c ^ 4)
    let P (E : ℝ) := (2 : ℂ)⁻¹ • (1 + (E : ℂ)⁻¹ • H)
    (∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * η μ ν) • 1) ∧
    (γ 0).IsHermitian ∧ (∀ j : Fin 3, (γ j.succ)ᴴ = -γ j.succ) ∧
    (∀ μ, (A μ).IsHermitian ∧ A μ ^ 2 = 1) ∧
    (∀ μ ν, μ ≠ ν → A μ * A ν = -(A ν * A μ)) ∧
    H.IsHermitian ∧ H.trace = 0 ∧ H ^ 2 = (ε p : ℂ) ^ 2 • 1 ∧
    (0 < ε p ↔ 0 < m ∨ p ≠ 0) ∧
    (0 < ε p →
      (∀ z : ℂ, Module.End.HasEigenvalue H.mulVecLin z ↔ z = ε p ∨ z = -(ε p : ℂ)) ∧
      ∀ E : ℝ, E = ε p ∨ E = -ε p →
        Module.finrank ℂ (Module.End.eigenspace H.mulVecLin (E : ℂ)) = 2 ∧
        IsStarProjection (P E) ∧
        LinearMap.range (P E).mulVecLin = Module.End.eigenspace H.mulVecLin (E : ℂ)) ∧
    (ε p = 0 → H = 0 ∧ Module.finrank ℂ (Module.End.eigenspace H.mulVecLin 0) = 4) ∧
    ¬ BddBelow (Set.range fun q => -ε q) ∧
    (0 < m →
      Set.range ε = Set.Ici (m * c ^ 2) ∧
      Set.range (fun q => -ε q) = Set.Iic (-(m * c ^ 2)) ∧
      ∀ ℏ E : ℝ, ℏ ≠ 0 → ∀ u : (Fin 2 ⊕ Fin 2) → ℂ, u ≠ 0 →
        let ψ (t : ℝ) (x : Fin 3 → ℝ) :=
          Complex.exp (Complex.I * (((p ⬝ᵥ x - E * t) / ℏ : ℝ) : ℂ)) • u
        (∀ (t : ℝ) (x : Fin 3 → ℝ),
          let dx (j : Fin 3) := deriv (fun s => ψ t (Function.update x j s)) (x j)
          (Complex.I * ℏ) • deriv (fun s => ψ s x) t =
            (-Complex.I * ℏ * c) • (∑ j, α j *ᵥ dx j) +
              ((m * c ^ 2 : ℝ) : ℂ) • (β *ᵥ ψ t x)) ↔
        (E = ε p ∨ E = -ε p) ∧ P E *ᵥ u = u)

end WantedExt.Physics
