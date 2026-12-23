/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

namespace MathlibExt.Complexity.SmallBias

open Finset
open scoped BigOperators

open Matrix Convexity
open scoped Matrix

/-- **Linear images of small-bias seeds.** Let $H$ be a binary $m$-by-$n$ matrix such that
no nonempty sum of at most $k$ columns vanishes. If every nonzero linear parity has absolute bias
at most $\varepsilon$ under a seed distribution on $m$ bits, then every parity on one through $k$
output bits of the row vector $y^\top H$ has bias at most $\varepsilon$ in absolute value. A
parity's bias here is the expected sign, positive for even parity and negative for odd parity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.1, Definition 6.11, p. 146; §6.3, Lemma 6.34, p. 155. -/
theorem smallBias_linear_image {m n k : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (μ : StdSimplex ℝ (Fin m → ZMod 2)) {ε : ℝ}
    (hH : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → (∑ j ∈ S, H.col j) ≠ 0)
    (hμ : ∀ a : Fin m → ZMod 2, a ≠ 0 →
      |∑ y, μ.weights y * (if y ⬝ᵥ a = 0 then (1 : ℝ) else -1)| ≤ ε)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hk : S.card ≤ k) :
    |∑ y, μ.weights y * (if (∑ j ∈ S, (y ᵥ* H) j) = 0 then (1 : ℝ) else -1)| ≤ ε := by
  have pull (y : Fin m → ZMod 2) : ∑ j ∈ S, (y ᵥ* H) j = y ⬝ᵥ ∑ j ∈ S, H.col j := by
    rw [dotProduct_sum]
    rfl
  simp_rw [pull]
  exact hμ _ (hH S hne hk)

end MathlibExt.Complexity.SmallBias
