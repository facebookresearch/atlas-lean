/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ManifoldLocal
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Data.ZMod.Basic

/-! # Tests of top-dimensional local homology -/

open AlgebraicTopology Metric

-- A point has rank-one local H₀ even with the zero ring as coefficients. In particular
-- the theorem must express freeness by a linear equivalence, not by a nonzero element.
example (R : Type) [CommRing R] [Subsingleton R] :
    let M := TopCat.of (EuclideanSpace ℝ (Fin 0))
    let H := (relativeSingularHomologyFunctor (ModuleCat.{0} R) (ModuleCat.of R R) 0).obj
      (TopPair.ofSubset (X := M) ({0}ᶜ : Set M))
    Subsingleton H := by
  intro M H
  obtain ⟨e⟩ := nonempty_manifoldLocalHomology_linearEquiv R M 0 0
  exact e.injective.subsingleton

-- On a sphere (not just an open Euclidean set), a local generator g over ℤ/4 gives
-- distinct multiples 0 and 2g although 2 • (2g) vanishes.
example (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let M := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    let H := (relativeSingularHomologyFunctor (ModuleCat.{0} (ZMod 4))
      (ModuleCat.of (ZMod 4) (ZMod 4)) n).obj (TopPair.ofSubset (X := M) ({x}ᶜ : Set M))
    ∃ g : H, Function.Bijective (fun r : ZMod 4 => r • g) ∧
      (2 : ZMod 4) • g ≠ 0 ∧ (2 : ZMod 4) • ((2 : ZMod 4) • g) = 0 := by
  intro M H
  obtain ⟨e⟩ := nonempty_manifoldLocalHomology_linearEquiv (ZMod 4) M n x
  refine ⟨e.symm 1, ?_, ?_, ?_⟩
  · simpa only [← map_smul, smul_eq_mul, mul_one] using e.symm.bijective
  · rw [← map_smul, smul_eq_mul, mul_one, EmbeddingLike.map_ne_zero_iff]
    decide
  · rw [smul_smul, show (2 : ZMod 4) * 2 = 0 by decide, zero_smul]
