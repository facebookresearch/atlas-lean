/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGCoinducedModule

/-!
# Tests for coinduced DG modules

The values of a coinduced module are Hom complexes. Homogeneous maps into it correspond to cochains
by evaluation at the identity, and closed maps correspond to cocycles.
-/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGCoinducedModule
open CochainComplex.HomComplex

universe u

namespace MathlibExtTest.CategoryTheory.DGCoinducedModule

variable {k : Type u} [CommRing k] {C : DGCat k} {c : C} {J : Cochains k} {M : RightModule k C}
  {r : ℤ}

example (x : Cᵒᵖ) : (coinduced c J).toEnrichedFunctor.obj x =
    dgHomComplex k (dgHomComplex k c x.unop) J := rfl

example (η : DGHom k r M (coinduced c J)) : ofCochain (evalAt η) = η :=
  ext_evalAt (evalAt_ofCochain _)

example (ψ : Cochain (M.toEnrichedFunctor.obj (op c)) J r) : evalAt (ofCochain ψ) = ψ := by simp

/-- A homogeneous map into a coinduced module is closed exactly when its evaluation is a
cocycle. -/
example (η : DGHom k r M (coinduced c J)) :
    dgDifferential k r η = 0 ↔ δ r (r + 1) (evalAt η) = 0 := by
  have h₀ : evalAt (0 : DGHom k (r + 1) M (coinduced c J)) = 0 := by
    have h := evalAt_sub (0 : DGHom k (r + 1) M (coinduced c J)) 0
    rwa [sub_self, sub_self] at h
  rw [← evalAt_dgDifferential, ← h₀]
  exact ⟨congrArg evalAt, ext_evalAt⟩

end MathlibExtTest.CategoryTheory.DGCoinducedModule
