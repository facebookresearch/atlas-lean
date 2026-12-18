/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupMap

/-!
# The embedding of algebraic closures behind `Field.absoluteGaloisGroup.map`

The embedding extends the given homomorphism, intertwines the Galois actions, and for an algebra
is a `K`-algebra homomorphism that commutes with the Galois actions as automorphisms over `K`.
-/

universe u

namespace MathlibExtTest.AbsoluteGaloisGroupMap

open Field.absoluteGaloisGroup

variable {K L : Type u} [Field K] [Field L]

example (f : K →+* L) (x : K) :
    algebraicClosureMap f (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (f x) :=
  algebraicClosureMap_algebraMap f x

example (f : K →+* L) (σ τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algebraicClosureMap f (Field.absoluteGaloisGroup.map f (σ * τ) • x) =
      σ • τ • algebraicClosureMap f x := by
  rw [algebraicClosureMap_map_smul, mul_smul]

example (f : K →+* L) : Function.Injective (algebraicClosureMap f) :=
  (algebraicClosureMap f).injective

variable [Algebra K L]

example (x : K) :
    algebraicClosureAlgHom K L (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure L) x :=
  (algebraicClosureAlgHom K L).commutes x

example (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algebraicClosureAlgHom K L (Field.absoluteGaloisGroup.map (algebraMap K L) σ • x) =
      σ • algebraicClosureAlgHom K L x := by
  simp only [algebraicClosureAlgHom_apply]
  exact algebraicClosureMap_map_smul (algebraMap K L) σ x

end MathlibExtTest.AbsoluteGaloisGroupMap
