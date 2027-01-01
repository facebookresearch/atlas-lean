/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.FivePointLaplacian
public import MathlibExt.Analysis.Numerical.GalerkinCoarseGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral decomposition of the discrete Dirichlet Laplacian

This module defines the sampled sine modes and mesh norms used to state the spectral
decomposition of the one- and two-dimensional discrete Dirichlet Laplacians.

## References

* [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
  (Chapter 2, §§1 and 4)][arnold2018numericalpde]
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.Numerical.DiscreteDirichletLaplacian

open MathlibExt.Analysis.Numerical.FivePointLaplacian

/-- The mesh width `h = 1 / N` on the unit interval.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def meshWidth (N : ℕ) : ℝ := (N : ℝ)⁻¹

/-- The `m`-th sampled sine mode on the `N - 1` interior mesh points, with both the mode and
mesh indices represented zero-based: entry `k` is `sin ((m + 1) * π * (k + 1) / N)`.
The source indexes the modes from one; the zero-based indexing is derived here to use
`Fin (N - 1)`.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def sineMode (N : ℕ) (m : Fin (N - 1)) : Fin (N - 1) → ℝ :=
  fun k => Real.sin (((m.val + 1 : ℕ) : ℝ) * Real.pi *
    (((k.val + 1 : ℕ) : ℝ) * meshWidth N))

/-- The value `4 / h² * sin² ((m + 1) * π * h / 2)` at mesh width `h = 1 / N`, the source's
`λ_{m+1}` with zero-based `m`. The zero-based indexing is derived here to use `Fin (N - 1)`.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def eigenvalue (N : ℕ) (m : Fin (N - 1)) : ℝ :=
  4 / meshWidth N ^ 2 *
    Real.sin ((((m.val + 1 : ℕ) : ℝ) * Real.pi * meshWidth N) / 2) ^ 2

/-- The positive one-dimensional Dirichlet second difference `-D_h²`, represented by the
tridiagonal Dirichlet matrix on the `N - 1` interior values.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def negSecondDifference (N : ℕ) (v : Fin (N - 1) → ℝ) : Fin (N - 1) → ℝ :=
  (Matrix.dirichletMatrix1D (N - 1) (meshWidth N)).mulVec v

/-- The mesh-weighted inner product `h * ∑ₖ uₖ vₖ` on one-dimensional interior values.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def inner1D (N : ℕ) (u v : Fin (N - 1) → ℝ) : ℝ :=
  meshWidth N * ∑ k, u k * v k

/-- The mesh-weighted norm `sqrt (h * ∑ₖ vₖ²)` on one-dimensional interior values.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def norm1D (N : ℕ) (v : Fin (N - 1) → ℝ) : ℝ :=
  Real.sqrt (inner1D N v v)

/-- Extend interior data by zero to the noncorner boundary mesh.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 14)][arnold2018numericalpde]. -/
noncomputable def zeroBoundaryExtension (N : ℕ) (v : ↥(interiorMesh N) → ℝ) :
    ↥(closedMesh N) → ℝ :=
  fun p => if hp : p.val ∈ interiorMesh N then v ⟨p.val, hp⟩ else 0

/-- The positive five-point Dirichlet Laplacian `-Δ_h` on the zero-boundary extension of the
interior values.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §1)][arnold2018numericalpde]. -/
noncomputable def negLaplacian2D (N : ℕ) (v : ↥(interiorMesh N) → ℝ) :
    ↥(interiorMesh N) → ℝ :=
  fun p => -fivePointLaplacian N (zeroBoundaryExtension N v) p

/-- The product of the `m`-th and `n`-th sampled sine modes on the square interior mesh.
The source indexes the modes from one; the zero-based indexing is derived here to use
`Fin (N - 1)`.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 15)][arnold2018numericalpde]. -/
noncomputable def sineMode2D (N : ℕ) (m n : Fin (N - 1)) : ↥(interiorMesh N) → ℝ :=
  fun p =>
    Real.sin (((m.val + 1 : ℕ) : ℝ) * Real.pi * ((p.val.1 : ℝ) * meshWidth N)) *
    Real.sin (((n.val + 1 : ℕ) : ℝ) * Real.pi * ((p.val.2 : ℝ) * meshWidth N))

/-- The mesh-weighted norm `sqrt (h² * ∑ₚ vₚ²)` on the square interior mesh.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, p. 15)][arnold2018numericalpde]. -/
noncomputable def norm2D (N : ℕ) (v : ↥(interiorMesh N) → ℝ) : ℝ :=
  Real.sqrt (meshWidth N ^ 2 * ∑ p, v p ^ 2)

/-- **Spectral decomposition of the discrete Dirichlet Laplacian.** Let `N ≥ 2` and
`h = 1 / N`. The sampled sine vectors `φ_m(kh) = sin (m * π * k * h)`, represented with
zero-based indices by `sineMode`, are eigenvectors of the positive Dirichlet second difference
`-D_h²`. Their eigenvalues are
`λ_m = 4 / h² * sin² (m * π * h / 2)`, are strictly increasing with the mode, lie in
`[8, 4 / h²)`, and the modes form an orthogonal basis for the mesh-weighted inner product.
Each mode has squared mesh norm `1 / 2`, and every vector has a unique sine expansion.
Consequently `‖v‖_h ≤ ‖-D_h² v‖_h / 8`.

On the square mesh, products of two sine modes are eigenvectors of the positive five-point
Dirichlet Laplacian `-Δ_h`, with eigenvalue `λ_m + λ_n ≥ 16`. The operator is invertible and
its inverse has mesh-weighted operator norm at most `1 / 16`, expressed below by existence and
uniqueness for every right-hand side together with the corresponding norm bound.

The hypothesis `N ≥ 2` is retained from the stated problem. If `N ≤ 1`, both interiors are
empty; the clauses about modes are then vacuous, while expansion and solvability reduce to the
uniqueness of the empty function.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Chapter 2, §4, pp. 14–15, Theorems 2.8–2.9)][arnold2018numericalpde]. The displayed
one-dimensional eigenvalue formula and strict bounds occur immediately before Theorem 2.8.
The source does not state the squared norm `1 / 2`; it follows from the elementary finite sine
sum `∑ k = 1, …, N - 1, sin² (m * π * k / N) = N / 2`. -/
public theorem_wanted sineMode_spectral_decomposition (N : ℕ) (_hN : 2 ≤ N) :
    (∀ m, negSecondDifference N (sineMode N m) =
      fun k => eigenvalue N m * sineMode N m k) ∧
    StrictMono (eigenvalue N) ∧
    (∀ m, 8 ≤ eigenvalue N m ∧ eigenvalue N m < 4 / meshWidth N ^ 2) ∧
    (∀ m n, m ≠ n → inner1D N (sineMode N m) (sineMode N n) = 0) ∧
    (∀ m, inner1D N (sineMode N m) (sineMode N m) = 1 / 2) ∧
    (∀ v : Fin (N - 1) → ℝ, ∃! a : Fin (N - 1) → ℝ,
      v = fun k => ∑ m, a m * sineMode N m k) ∧
    (∀ v : Fin (N - 1) → ℝ,
      norm1D N v ≤ norm1D N (negSecondDifference N v) / 8) ∧
    (∀ m n, negLaplacian2D N (sineMode2D N m n) =
        (fun p => (eigenvalue N m + eigenvalue N n) * sineMode2D N m n p) ∧
      16 ≤ eigenvalue N m + eigenvalue N n) ∧
    (∀ f : ↥(interiorMesh N) → ℝ,
      (∃! v, negLaplacian2D N v = f) ∧
      ∀ v, negLaplacian2D N v = f → norm2D N v ≤ norm2D N f / 16)

end MathlibExt.Analysis.Numerical.DiscreteDirichletLaplacian
