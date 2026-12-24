/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProjectiveAdelicDeterminantAtFive

open MetaMathlibExt Filter Matrix
open scoped MatrixGroups

-- The integral subgroup at a prime is open for the topology instance.
example (v : Nat.Primes) : IsOpen (conradProjectiveIntegers v : Set PGL(2,ℚ_[v.val])) :=
  isOpen_conradProjectiveIntegers v

-- The identity is integral at every prime, so its open subgroup contains it.
example (v : Nat.Primes) : (1 : PGL(2,ℚ_[v.val])) ∈ conradProjectiveIntegers v :=
  (conradProjectiveIntegers v).one_mem

-- A rational matrix is integral at almost every prime.
example (g : PGL(2,ℚ)) : ∀ᶠ v : Nat.Primes in cofinite,
    ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g ∈ conradProjectiveIntegers v :=
  eventually_map_mem_conradProjectiveIntegers g

-- The diagonal embedding at a prime, and at the identity.
example (g : PGL(2,ℚ)) (v : Nat.Primes) :
    conradProjectiveDiagonal g v = ProjGenLinGroup.map (Rat.castHom ℚ_[v.val]) g :=
  conradProjectiveDiagonal_apply g v
example (v : Nat.Primes) : conradProjectiveDiagonal 1 v = 1 := by
  rw [conradProjectiveDiagonal_apply, map_one]

#print axioms MetaMathlibExt.projective_adelic_determinant_at_five
