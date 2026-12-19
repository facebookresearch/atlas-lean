/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology

/-! # The embedding of algebraic closures behind `Field.absoluteGaloisGroup.map`

For a ring homomorphism `f : K →+* L` of fields, Mathlib's
`Field.absoluteGaloisGroup.map f : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K`
restricts automorphisms of `AlgebraicClosure L` along an embedding
`AlgebraicClosure K → AlgebraicClosure L` extending `f`, chosen by `IsAlgClosed.lift`. This file
names that embedding, `Field.absoluteGaloisGroup.algebraicClosureMap f`, and records the two facts
that make it usable:

* `Field.absoluteGaloisGroup.algebraicClosureMap_algebraMap`: it extends `f`;
* `Field.absoluteGaloisGroup.algebraicClosureMap_map_smul`: it intertwines the action of
  `σ : Field.absoluteGaloisGroup L` on `AlgebraicClosure L` with the action of
  `Field.absoluteGaloisGroup.map f σ` on `AlgebraicClosure K`.

For a `K`-algebra `L`, `Field.absoluteGaloisGroup.algebraicClosureAlgHom K L` is the same embedding
for `f = algebraMap K L`, as a `K`-algebra homomorphism.
-/

@[expose] public section

namespace Field.absoluteGaloisGroup

variable {K L : Type*} [Field K] [Field L]

/-- The embedding `AlgebraicClosure K →+* AlgebraicClosure L` extending a ring homomorphism
`f : K →+* L` of fields that `Field.absoluteGaloisGroup.map f` uses: the `K`-algebra homomorphism
`IsAlgClosed.lift` for the `K`-algebra structure `f.toAlgebra` on `L`. -/
noncomputable def algebraicClosureMap (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

/-- The embedding `Field.absoluteGaloisGroup.algebraicClosureMap f` of algebraic closures extends
the ring homomorphism `f : K →+* L`. -/
theorem algebraicClosureMap_algebraMap (f : K →+* L) (x : K) :
    algebraicClosureMap f (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (f x) := by
  let : Algebra K L := f.toAlgebra
  have h := (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x
  rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)] at h
  exact h

/-- The embedding `Field.absoluteGaloisGroup.algebraicClosureMap f` of algebraic closures
intertwines the Galois actions: for `σ : Field.absoluteGaloisGroup L` and `x` in
`AlgebraicClosure K`, it sends `Field.absoluteGaloisGroup.map f σ • x` to `σ` applied to the image
of `x`. -/
theorem algebraicClosureMap_map_smul (f : K →+* L) (σ : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    algebraicClosureMap f (map f σ • x) = σ • algebraicClosureMap f x := by
  let : Algebra K L := f.toAlgebra
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toAlgebra
  exact (AlgEquiv.restrictScalars K σ).restrictNormal_commutes (AlgebraicClosure K) x

variable (K L) [Algebra K L]

/-- For a `K`-algebra `L`, the embedding `Field.absoluteGaloisGroup.algebraicClosureMap` for
`algebraMap K L`, as a `K`-algebra homomorphism `AlgebraicClosure K →ₐ[K] AlgebraicClosure L`, for
the `K`-algebra structure on `AlgebraicClosure L` through `L`. -/
noncomputable def algebraicClosureAlgHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L where
  toRingHom := algebraicClosureMap (algebraMap K L)
  commutes' x := by
    rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
    exact algebraicClosureMap_algebraMap (algebraMap K L) x

-- The `K`-algebra homomorphism is `algebraicClosureMap (algebraMap K L)`.
@[simp]
theorem algebraicClosureAlgHom_apply (x : AlgebraicClosure K) :
    algebraicClosureAlgHom K L x = algebraicClosureMap (algebraMap K L) x :=
  rfl

end Field.absoluteGaloisGroup
