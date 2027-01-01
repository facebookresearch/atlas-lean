/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions

/-!
# Morphisms of affine perfectoids are determined at points

Two morphisms between affine perfectoids which agree after restriction to every valued field pair
are equal.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite

open CategoryTheory MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- Two maps of affine perfectoids are equal if they agree on all valued field pairs over `T`. -/
public theorem hom_ext_of_points {T A : Affine p} (a b : T ⟶ A)
    (h : ∀ (M : Affine p) (m : Space p M), IsClosedPoint M m → ∀ u : M ⟶ T, u ≫ a = u ≫ b) :
    a = b := by
  apply RingMap.ext
  ext r
  rw [← sub_eq_zero]
  apply T.toHuberPair.eq_zero_of_forall_vle
  intro v
  obtain ⟨M, f, m, hm, rfl, -⟩ := exists_geometricPoint T v
  have e : f.hom (a.hom r) = f.hom (b.hom r) :=
    congrArg (fun k : M ⟶ A ↦ k.hom r) (h M m hm f)
  change m.1.relation.vle (f.hom (a.hom r - b.hom r)) (f.hom 0)
  rw [map_sub, e, sub_self, map_zero]
  exact (m.1.relation.vle_total 0 0).elim id id

end MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
