/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Interval.Set.Defs

/-!
# Friedrichs symmetric hyperbolic first-order systems

A first-order linear system is symmetric hyperbolic in the sense of Friedrichs when every
spatial flux matrix is symmetric; with a non-identity time coefficient `A⁰`, `A⁰` is
symmetric too and uniformly positive definite.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted

/-- **Friedrichs symmetric hyperbolic first-order systems.** Let `n ≥ 1`, `m ≥ 1` and `T > 0`.
For spatial flux matrices `A¹, …, Aⁿ` and a time coefficient `A⁰` on `ℝⁿ × [0, T]`, this
bundles the two symmetric-hyperbolicity predicates: `P.1` says the system
`∂ₜu + ∑ j, Aʲ ∂_{xⱼ}u + Bu = f` is symmetric hyperbolic, and `P.2` says the generalized
system `A⁰ ∂ₜu + ∑ j, Aʲ ∂_{xⱼ}u + Bu = f` is. `P.1` holds exactly when all `Aʲ` are symmetric
everywhere on the strip. `P.2` holds exactly when `P.1` holds, `A⁰` is symmetric there, and one
`θ > 0` satisfies `A⁰ ≥ θI` throughout. The lower-order coefficient `B` and the
source `f` are unconstrained by symmetric hyperbolicity, so they are not binders. Symmetry
is `Matrix.IsSymm` (`Mᵀ = M`), and `A⁰ ≥ θI` is `(A⁰ - θ • 1).PosSemidef`, the Loewner
order (`Matrix.le_iff`).

Sources: K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*,
_Comm. Pure Appl. Math._ 7 (1954), 345–392, Section 1, pp. 345–349,
https://doi.org/10.1002/cpa.3160070206; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, Section 7.3.2, pp. 422–423, https://doi.org/10.1090/gsm/019. -/
public def_wanted symmetricHyperbolic (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (T : ℝ)
    (hT : 0 < T)
    (A : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (A₀ : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin m) (Fin m) ℝ) :
    { P : Prop × Prop //
      (P.1 ↔ ∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
        t ∈ Set.Icc 0 T → (A j x t).IsSymm) ∧
      (P.2 ↔
        (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, t ∈ Set.Icc 0 T → (A₀ x t).IsSymm) ∧
        (∀ j : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          t ∈ Set.Icc 0 T → (A j x t).IsSymm) ∧
        ∃ θ : ℝ, 0 < θ ∧ ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          t ∈ Set.Icc 0 T → (A₀ x t - θ • 1).PosSemidef) }

end MathlibExt.Analysis.PDE.FriedrichsSymmetricHyperbolicWanted
