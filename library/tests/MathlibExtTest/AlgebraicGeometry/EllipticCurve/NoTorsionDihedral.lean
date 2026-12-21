/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.NoTorsionDihedral

/-!
# Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.NoTorsionDihedral`
-/

set_option autoImplicit false

@[expose] public section

open WeierstrassCurve

#check @MetaMathlibExt.addOrderOf_ne_of_isMulCommutative_of_index_le_two
#check @MetaMathlibExt.addOrderOf_ne_of_finrank_eq_two

/-- With `p = 3`: over a finite Galois extension of `ℚ` with abelian Galois group (the subgroup
`⊤`, of index `1`), no point has order `3`. -/
example (W : Affine ℚ) [Fact (Nat.Prime 3)]
    (b : Module.Basis (Fin 2) (ZMod 3) (MetaMathlibExt.torsionPts W 3))
    (hb : ∀ g : GL (Fin 2) (ZMod 3), ∃ σ : Field.absoluteGaloisGroup ℚ,
      LinearMap.toMatrix b b (MetaMathlibExt.galRep W 3 σ).toLinearMap = g)
    (F : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [IsMulCommutative Gal(F/ℚ)] [DecidableEq F] (P : Affine.Point (W.baseChange F)) :
    addOrderOf P ≠ 3 :=
  MetaMathlibExt.addOrderOf_ne_of_isMulCommutative_of_index_le_two W (by decide) b hb F
    ⊤ (by simp) P

/-- With `p = 5`, over a quadratic field. -/
example (W : Affine ℚ) [Fact (Nat.Prime 5)]
    (b : Module.Basis (Fin 2) (ZMod 5) (MetaMathlibExt.torsionPts W 5))
    (hb : ∀ g : GL (Fin 2) (ZMod 5), ∃ σ : Field.absoluteGaloisGroup ℚ,
      LinearMap.toMatrix b b (MetaMathlibExt.galRep W 5 σ).toLinearMap = g)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hK : Module.finrank ℚ K = 2)
    [DecidableEq K] (P : Affine.Point (W.baseChange K)) :
    addOrderOf P ≠ 5 :=
  MetaMathlibExt.addOrderOf_ne_of_finrank_eq_two W (by decide) b hb K hK P
