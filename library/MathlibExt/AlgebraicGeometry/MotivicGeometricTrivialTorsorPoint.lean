/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicGeometricClassifyingSpaces

/-!
# The trivial torsor point of the geometric classifying space

Let `k` be a field and `H` a finite group with specified constant-group geometry over `k`.
For a smooth product system `P` over `k` and a geometric approximation `G` of the classifying
space of `H`, the stage-one identity vector defines a `BasedApproximation P G`.

## References

- [V. Voevodsky, *Reduced power operations in motivic cohomology*
  (§6)][Voevodsky2001Reduced] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open FiniteTransferProductModels MotivicFinitePermutationModels MotivicGeometricClassifyingSpaces

/-- The actual regular identity vector represents the trivial torsor point. -/
def geometricTrivialTorsorPoint (k H : Type) [Field k] [Group H] [Fintype H]
    [Gconst : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (G : GeometricApproximation (k := k) (H := H)) : BasedApproximation P G := by
  classical
  let U := freeOpen (k := k) (H := H) 1
  have hr : Set.range (deltaVectorPoint (k := k) (H := H)) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    dsimp only [U, freeOpen]
    rw [TopologicalSpace.Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Function.comp_apply]
    intro h
    split_ifs with hh
    · exact Set.mem_univ _
    · refine TopologicalSpace.Opens.mem_iSup.mpr ⟨(1, 0), ?_⟩
      change deltaVectorRing (k := k) (MvPolynomial.X (1, (0 : Fin 1)) -
        MvPolynomial.X (h⁻¹ * 1, 0)) ∉ x.asIdeal
      simpa [deltaVectorRing, hh] using (x : PrimeSpectrum k).isPrime.one_notMem
  have hbase : deltaVectorPoint (k := k) (H := H) ≫ regularBase 1 = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (deltaVectorRing (k := k) (H := H)).toRingHom) ≫
      Spec.algebraMap k (regularRing k H 1) = 𝟙 _
    rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact (deltaVectorRing (k := k) (H := H)).commutes a
  let v := IsOpenImmersion.lift U.ι deltaVectorPoint hr
  have hv : v ≫ U.ι = deltaVectorPoint := IsOpenImmersion.lift_fac ..
  let u : P.unit.scheme ⟶ freeSpace (k := k) (H := H) 1 :=
    Over.homMk (P.unitIso.hom ≫ v) (by
      change (P.unitIso.hom ≫ v) ≫ U.ι ≫ regularBase 1 = _
      rw [Category.assoc, ← Category.assoc v, hv, hbase, Category.comp_id, P.unit_base])
  refine ⟨u ≫ (G.step 1).totalIso.inv, ?_⟩
  calc
    _ = ((u ≫ (G.step 1).totalIso.inv) ≫ (G.step 1).totalIso.hom).left ≫ U.ι :=
      (Category.assoc ..).symm
    _ = u.left ≫ U.ι := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = P.unitIso.hom ≫ deltaVectorPoint := (Category.assoc ..).trans (P.unitIso.hom ≫= hv)

end WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted
