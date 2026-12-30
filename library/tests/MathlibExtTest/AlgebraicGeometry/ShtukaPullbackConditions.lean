/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ShtukaPullbackConditions

/-!
# Tests of the pole modification after Frobenius pullback

Let `p` be prime, let `X` and `S` be schemes over `𝔽_p` with `X` separated, and let `A` be a
rank-`r` right shtuka on `X × S`. The tests check that `A.rotationJ` is a monomorphism and that
its cokernel is a line bundle pushed forward along the shifted pole graph.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry
open MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius
open WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius

variable {p : ℕ} [Fact p.Prime] {X S : PrimeFieldScheme p} [IsSeparated X.hom]
  {r : ℕ} (A : Shtuka p X S r)

example : Mono A.rotationJ := by
  have hm := (pullbackConditions p X S r A).mono
  exact @Shtuka.rotationJ_mono p _ X S r A hm

example : IsGraphLineBundle (cokernel A.rotationJ) (primeFieldFrobenius p S ≫ A.pole) := by
  rw [primeFieldFrobenius_naturality]
  exact A.rotationJ_cokernel (pullbackConditions p X S r A)
