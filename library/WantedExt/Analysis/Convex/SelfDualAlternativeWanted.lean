/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# A self-dual alternative and a coordinate bound

Vectors on a set of coordinates `S` are functions on its subtype, so restricting a vector
requires no choice of ordering on `S`. Orthogonality uses the real dot product.
-/

namespace MathlibExt.Analysis.Convex.LPDuality

open scoped Matrix

/-- Let `M` be a nonempty set of real vectors of dimension `n ≥ 1`. At each coordinate `i`,
exactly one of the orthogonal complement of `M` and the real span of `M` contains a
nonnegative vector positive at `i`.

Let `T ⊆ S` be coordinate sets with `T` nonempty. Suppose no nonnegative vector on `S`
orthogonal to every restriction of a member of `M` is positive anywhere in `T`. Then a single
natural number `L` bounds every coordinate in `T` of every nonzero nonnegative vector `v`
orthogonal to `M` by `L` times the largest coordinate of `v` outside `S`. This maximum is
zero when `S` contains all coordinates (`Real.sSup_empty`).

Source: [N. Galatos and G. St. John, *Most simple extensions of FLₑ are undecidable*
(§8.5, Theorem 8.11 and Corollary 8.12) (not read; unverified)][galatos2020simplev1];
[C. Perng, *On a class of theorems equivalent to Farkas's lemma*
(Theorem 27, p. 2180) (not read; unverified)][perng2017farkas]. -/
public theorem_wanted selfDualAlternative_and_coordinateBound {n : ℕ} (hn : 1 ≤ n)
    (M : Set (Fin n → ℝ)) (hM : M.Nonempty) :
    (∀ i : Fin n,
      (∃ v : Fin n → ℝ, 0 ≤ v ∧ 0 < v i ∧ ∀ m ∈ M, v ⬝ᵥ m = 0) ↔
        ¬ ∃ w ∈ Submodule.span ℝ M, 0 ≤ w ∧ 0 < w i) ∧
    (∀ S T : Finset (Fin n), T.Nonempty → T ⊆ S →
      (¬ ∃ u : S → ℝ, 0 ≤ u ∧ (∃ j : S, j.val ∈ T ∧ 0 < u j) ∧
        ∀ m ∈ M, u ⬝ᵥ (fun j : S => m j) = 0) →
      ∃ L : ℕ, ∀ v : Fin n → ℝ, 0 ≤ v → v ≠ 0 → (∀ m ∈ M, v ⬝ᵥ m = 0) →
        ∀ i ∈ T, v i ≤ (L : ℝ) * sSup (v '' {j | j ∉ S}))

end MathlibExt.Analysis.Convex.LPDuality
