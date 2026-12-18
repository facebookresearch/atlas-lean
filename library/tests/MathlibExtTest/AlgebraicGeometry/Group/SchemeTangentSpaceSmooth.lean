/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth

/-! Tests for `MathlibExt.AlgebraicGeometry.Group.SchemeTangentSpaceSmooth`. -/

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry

namespace SchemeTangentSpaceSmoothTest

#check @Scheme.rank_tangentSpace_of_smoothOfRelativeDimension

/-- The Lie algebra of a group scheme smooth of relative dimension `d` has dimension `d`. -/
example {k : Type} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (d : ℕ)
    [SmoothOfRelativeDimension d G.hom] :
    Module.rank k (GrpObj.lie G) = d :=
  Scheme.rank_tangentSpace_of_smoothOfRelativeDimension d η[G]

/-- The tangent space of a scheme smooth of relative dimension `d` is finite-dimensional. -/
example {k : Type} [Field k] (X : Over (Spec (.of k))) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Module.Finite k (Scheme.tangentSpace X p) :=
  Module.finite_of_rank_eq_nat (Scheme.rank_tangentSpace_of_smoothOfRelativeDimension d p)

section AffineLine

variable (k : Type) [Field k]

-- The affine line `𝔸¹_k = Spec k[t]` over `k`.
private noncomputable abbrev affineLine : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

-- The origin `t = 0` of the affine line, as a `k`-point.
private noncomputable def origin : 𝟙_ (Over (Spec (.of k))) ⟶ affineLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval fun _ => (0 : k)).toRingHom)) (by
    rw [Over.tensorUnit_hom]
    change _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp)

/-- The tangent space of the affine line over `k` at the origin has dimension `1`. -/
example : Module.rank k (Scheme.tangentSpace (affineLine k) (origin k)) = 1 := by
  have : SmoothOfRelativeDimension 1 (affineLine k).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.locally_of
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2
        (by simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Fin 1))))
  exact_mod_cast Scheme.rank_tangentSpace_of_smoothOfRelativeDimension 1 (origin k)

end AffineLine

end SchemeTangentSpaceSmoothTest
