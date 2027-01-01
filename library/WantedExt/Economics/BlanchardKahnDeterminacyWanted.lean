/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Macro.LinearRationalExpectationsSystem
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# The Blanchard–Kahn determinacy theorem

For a linear rational expectations system whose coefficient matrix is block-diagonalized over
the complex numbers into a block with all eigenvalues inside the unit circle and a block with
all eigenvalues outside it, the number `m` of unstable eigenvalues, compared with the number
`n₂` of non-predetermined variables, decides whether non-explosive solutions exist and are
unique. This file states that trichotomy as a wanted statement about the predicates of
`WantedExt.Economics.LinearRationalExpectationsSystemWanted.linearRationalExpectationsSystem`.

## Main statements

* `blanchard_kahn_determinacy`: determinacy for `m = n₂` with an invertible block `C₂₂`, with
  the forward-looking formula for the jump variables; infinitely many non-explosive solutions
  for `m < n₂` with `C₂₂` of full row rank; and, for `m > n₂`, non-explosive solutions only for
  deterministic initial states in a proper affine subspace.

## References

* [O. J. Blanchard and C. M. Kahn, *The Solution of Linear Difference Models under Rational
  Expectations* (Proposition 1, pp. 1307–1309)][blanchard1980solution] (not read; unverified).
* [R. Kollmann and S. Zeugner, *Blanchard and Kahn's (1980) Solution for a Linear Rational
  Expectations Model with One State Variable and One Jump Variable: The Correct Formula*
  (Appendix, p. 51)][kollmann2018blanchard]: the determinacy case and its solution formula.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory

namespace WantedExt.Economics.BlanchardKahnDeterminacyWanted

open WantedExt.Economics.LinearRationalExpectationsSystemWanted

-- The Borel σ-algebra on Euclidean space, as in the system's own file.
@[nolint docBlame defsWithUnderscore]
local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel _

/-- **Blanchard–Kahn determinacy theorem.** Take a linear rational expectations system, as
`linearRationalExpectationsSystem` specifies it, on a filtered probability space: dimensions
with `1 ≤ n₁ + n₂`, real matrices `A` and `B`, and an adapted shock process `z` in `ℝᵏ` that is
integrable with integrable norm at every time and has `Eₜ[‖zₜ₊ⱼ‖] ≤ M` almost surely for all
`t, j` and one deterministic `M ≥ 0`, where `Eₜ` is the conditional expectation given the
time-`t` σ-algebra. In items 1 and 2 the initial state `x₀` is any integrable, time-zero
measurable random vector; in item 3 it is a deterministic vector. Assume that `A` is nonsingular.

Let `C`, with rows split into `p` and `m` and columns into the `n₁` state and `n₂` jump
coordinates, be an invertible complex matrix (with two-sided inverse `D`) such that
`C A C⁻¹ = diag(J₁, J₂)`, where every eigenvalue of the `p × p` block `J₁` has modulus `< 1` and
every eigenvalue of the `m × m` block `J₂` has modulus `> 1`. The change of basis to a Jordan
normal form with its stable eigenvalues first is one such `C`; any such `C` forces `A` to have
no eigenvalue on the unit circle. Write `C₂₁` and `C₂₂` for the blocks of `C` in its last `m`
rows, and `B̃₂` for the last `m` rows of `C B`.

1. If `m = n₂` and `C₂₂` is invertible, with inverse `C₂₂⁻¹`, then the system has a
   non-explosive solution `(X, P)` whose jump coordinates are almost surely, at every time `t`,
   `Pₜ = -C₂₂⁻¹ C₂₁ Xₜ - C₂₂⁻¹ ∑_{j ≥ 0} J₂^{-(j+1)} B̃₂ Eₜ[zₜ₊ⱼ]`, with the series convergent;
   every non-explosive solution agrees with it almost surely at every time.
2. If `m < n₂` and `C₂₂` has rank `m`, then the system has infinitely many non-explosive
   solutions: a sequence of them, no two of which agree almost surely at every time.
3. If `m > n₂`, then the deterministic initial states for which the system has a non-explosive
   solution all lie in one proper affine subspace of `ℝ^{n₁}`. In particular, for every
   admissible shock process, no non-explosive solution exists from a generic initial state.

Solutions are counted up to almost sure equality at every time. The degenerate cases are
included: `m = n₂ = 0` (no unstable eigenvalue and no jump variable, where `C₂₂` is empty and
item 1 asserts existence and uniqueness of a solution), `p = 0`, and `k = 0` (no shocks). Item 3
is vacuous unless `n₁ ≥ 1`, since `m ≤ n₁ + n₂`.

The hypothesis `_hA` that `A` is nonsingular is kept from the theorem as stated; the other
hypotheses allow the block `J₁` to have the eigenvalue `0`. Allowing any block-diagonalization
rather than only the Jordan normal form, reading uniqueness and multiplicity up to almost sure
equality, and reading genericity in item 3 as lying outside one proper affine subspace of
deterministic initial states, for every shock process, are this statement's conventions.

Sources:
- [O. J. Blanchard and C. M. Kahn, *The Solution of Linear Difference Models under Rational
  Expectations* (Proposition 1, pp. 1307–1309)][blanchard1980solution] (not read; unverified),
  for all three items.
- [R. Kollmann and S. Zeugner, *Blanchard and Kahn's (1980) Solution for a Linear Rational
  Expectations Model with One State Variable and One Jump Variable: The Correct Formula*
  (Appendix, p. 51)][kollmann2018blanchard], for item 1 and its formula for the jump variables,
  which it gives as Blanchard and Kahn's Proposition 1. -/
theorem_wanted blanchard_kahn_determinacy (Ω : Type*) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (n₁ n₂ k : ℕ) (hn : 1 ≤ n₁ + n₂)
    (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ)
    (B : Matrix (Fin (n₁ + n₂)) (Fin k) ℝ)
    (z : Process Ω k) (hz : Adapted ℱ z)
    (hz_integrable : ∀ t, Integrable (z t) μ)
    (hz_norm_integrable : ∀ t, Integrable (fun ω => ‖z t ω‖) μ)
    (hz_bound : ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ ω ∂μ, ∀ t j : ℕ, (μ[fun η => ‖z (t + j) η‖ | ℱ t]) ω ≤ M)
    (_hA : IsUnit A.det)
    (p m : ℕ) (C : Matrix (Fin p ⊕ Fin m) (Fin n₁ ⊕ Fin n₂) ℂ)
    (D : Matrix (Fin n₁ ⊕ Fin n₂) (Fin p ⊕ Fin m) ℂ) (hCD : C * D = 1) (hDC : D * C = 1)
    (J₁ : Matrix (Fin p) (Fin p) ℂ) (J₂ : Matrix (Fin m) (Fin m) ℂ)
    (hJ₁ : ∀ ν ∈ spectrum ℂ J₁, ‖ν‖ < 1) (hJ₂ : ∀ ν ∈ spectrum ℂ J₂, 1 < ‖ν‖)
    (hCA : C * (A.map (fun a : ℝ => (a : ℂ))).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks J₁ 0 0 J₂ * C) :
    let B₂ : Matrix (Fin m) (Fin k) ℂ :=
      (C * (B.map (fun b : ℝ => (b : ℂ))).submatrix finSumFinEquiv id).toRows₂
    -- Item 1: determinacy, with the forward-looking formula for the jump variables.
    (m = n₂ → ∀ E : Matrix (Fin n₂) (Fin m) ℂ, C.toBlocks₂₂ * E = 1 → E * C.toBlocks₂₂ = 1 →
      ∀ (x₀ : Ω → EuclideanSpace ℝ (Fin n₁)) (hx₀ : Measurable[ℱ 0] x₀)
        (hx₀_integrable : Integrable x₀ μ),
      ∃ (X : Process Ω n₁) (P : Process Ω n₂),
        (linearRationalExpectationsSystem Ω μ ℱ n₁ n₂ k hn A B z hz hz_integrable
          hz_norm_integrable hz_bound x₀ hx₀ hx₀_integrable).1.2 X P ∧
        (∀ᵐ ω ∂μ, ∀ t : ℕ, ∃ S : Fin m → ℂ,
          HasSum (fun j : ℕ => (J₂⁻¹ ^ (j + 1) * B₂).mulVec
            (fun i => (((μ[z (t + j) | ℱ t]) ω) i : ℂ))) S ∧
          (fun i => ((P t ω) i : ℂ)) =
            -((E * C.toBlocks₂₁).mulVec (fun i => ((X t ω) i : ℂ))) - E.mulVec S) ∧
        ∀ (X' : Process Ω n₁) (P' : Process Ω n₂),
          (linearRationalExpectationsSystem Ω μ ℱ n₁ n₂ k hn A B z hz hz_integrable
            hz_norm_integrable hz_bound x₀ hx₀ hx₀_integrable).1.2 X' P' →
          ∀ t : ℕ, X' t =ᵐ[μ] X t ∧ P' t =ᵐ[μ] P t) ∧
    -- Item 2: indeterminacy.
    (m < n₂ → C.toBlocks₂₂.rank = m →
      ∀ (x₀ : Ω → EuclideanSpace ℝ (Fin n₁)) (hx₀ : Measurable[ℱ 0] x₀)
        (hx₀_integrable : Integrable x₀ μ),
      ∃ sol : ℕ → Process Ω n₁ × Process Ω n₂,
        (∀ i, (linearRationalExpectationsSystem Ω μ ℱ n₁ n₂ k hn A B z hz hz_integrable
          hz_norm_integrable hz_bound x₀ hx₀ hx₀_integrable).1.2 (sol i).1 (sol i).2) ∧
        Pairwise fun i j => ¬ ∀ t : ℕ,
          (sol i).1 t =ᵐ[μ] (sol j).1 t ∧ (sol i).2 t =ᵐ[μ] (sol j).2 t) ∧
    -- Item 3: no non-explosive solution from a generic initial state.
    (n₂ < m → ∃ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n₁)), V ≠ ⊤ ∧
      ∀ v : EuclideanSpace ℝ (Fin n₁),
        (∃ (X : Process Ω n₁) (P : Process Ω n₂),
          (linearRationalExpectationsSystem Ω μ ℱ n₁ n₂ k hn A B z hz hz_integrable
            hz_norm_integrable hz_bound (fun _ => v) measurable_const
            (integrable_const v)).1.2 X P) → v ∈ V)

end WantedExt.Economics.BlanchardKahnDeterminacyWanted
