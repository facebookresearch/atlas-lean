/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedScalarDeterminantComparison
import MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
import MathlibExtTest.AlgebraicGeometry.ProjectiveDeterminantModules

/-!
For `ℤ` concentrated in degree zero and the ring map `ℤ → ℚ`, the test takes `T : TermSources g C D`
as input; it does not construct `T`. It checks that the determinant comparison sends the native
adjunction-unit image of `ι(1) ⊗ 3` to the tensor prescribed by `T` and that this image is nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
open MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
open MathlibExt.AlgebraicGeometry.BoundedDeterminantBaseChange
open MathlibExt.AlgebraicGeometry.DeterminantZeroUnits
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
open scoped TensorProduct

private abbrev Z := CommRingCat.of ℤ
private abbrev Q := CommRingCat.of ℚ
private abbrev g : Z ⟶ Q := CommRingCat.ofHom (Int.castRingHom ℚ)

private def stalk (i : ℤ) : ModuleCat ℤ :=
  if i = 0 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ (Fin 0 → ℤ)

private theorem stalk_ind {P : ModuleCat ℤ → Prop} (a : P (ModuleCat.of ℤ ℤ))
    (b : P (ModuleCat.of ℤ (Fin 0 → ℤ))) (i : ℤ) : P (stalk i) := by
  unfold stalk
  split <;> assumption

private def C : Complex Z where
  cochain := { X := stalk, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl,
               d_comp_d' := fun _ _ _ _ _ ↦ zero_comp }
  bounded := by
    refine ⟨0, 0, fun i hi ↦ ?_⟩
    change IsZero (stalk i)
    have hi' : i ≠ 0 := by omega
    simp only [stalk, hi', ↓reduceIte]
    exact ModuleCat.isZero_of_subsingleton _
  finite i := stalk_ind (P := fun M ↦ Module.Finite ℤ M) inferInstance inferInstance i
  projective i := stalk_ind (P := fun M ↦ Module.Projective ℤ M) inferInstance inferInstance i

private abbrev D := scalarPresentation g C

private theorem degrees_eq : degrees Z C = [0] := by
  apply List.SortedLT.eq_of_mem_iff (support_finite Z C).toFinset.sortedLT_sort
    (List.pairwise_singleton _ _).sortedLT
  intro i
  simp only [Finset.mem_sort, Set.Finite.mem_toFinset, support, Set.mem_ofPred_eq,
    List.mem_singleton]
  change ¬ IsZero (stalk i) ↔ i = 0
  by_cases h : i = 0
  · subst i
    exact iff_of_true (fun hz ↦
      one_ne_zero ((ModuleCat.subsingleton_of_isZero hz).elim (1 : ℤ) 0)) rfl
  · simp [stalk, h, ModuleCat.isZero_of_subsingleton]

private def top : determinantModule ℤ ℤ :=
  ⟨ExteriorAlgebra.ι ℤ 1, ι_one_mem_determinantSubmodule (R := ℤ)⟩

private def factor : term Z C 0 ≅ ModuleCat.of ℤ (determinantModule ℤ ℤ) :=
  eqToIso (by simp only [term, Even.zero, ↓reduceIte]; rfl)

private def sourceChart : determinantObject Z C ≅ ModuleCat.of ℤ (term Z C 0 ⊗[ℤ] ℤ) :=
  eqToIso (congrArg (tensorTerms Z C) degrees_eq)

private def threeTop : determinantObject Z C :=
  sourceChart.inv (factor.inv top ⊗ₜ[ℤ] (3 : ℤ))

private def coefficient : determinantObject Z C →ₗ[ℤ] ℤ :=
  ExteriorAlgebra.ιInv.comp ((determinantSubmodule ℤ ℤ).subtype.comp
    (factor.hom.hom.comp ((TensorProduct.rid ℤ (term Z C 0)).toLinearMap.comp sourceChart.hom.hom)))

private theorem coefficient_threeTop : coefficient threeTop = 3 := by
  change ExteriorAlgebra.ιInv (factor.hom ((TensorProduct.rid ℤ (term Z C 0))
    (sourceChart.hom (sourceChart.inv _)))).val = 3
  rw [Iso.inv_hom_id_apply sourceChart (factor.inv top ⊗ₜ[ℤ] (3 : ℤ)), TensorProduct.rid_tmul]
  change ExteriorAlgebra.ιInv (factor.hom.hom ((3 : ℤ) • factor.inv top)).val = 3
  rw [map_smul, Iso.inv_hom_id_apply factor top]
  change ExteriorAlgebra.ιInv ((3 : ℤ) • ExteriorAlgebra.ι ℤ (1 : ℤ)) = 3
  rw [map_smul, ExteriorAlgebra.ι_leftInverse, smul_eq_mul, mul_one]

private abbrev adj := ModuleCat.extendRestrictScalarsAdj.{0} g.hom

private theorem unit_ne_zero : adj.unit.app (determinantObject Z C) threeTop ≠ 0 := by
  let M := determinantObject Z C
  let N := ModuleCat.of ℚ ℚ
  let f := (ModuleCat.semilinearMapAddEquiv g.hom M N) ((unitMap g).comp coefficient)
  let k := (adj.homEquiv M N).symm f
  have hk : k (adj.unit.app M threeTop) = g.hom (coefficient threeTop) :=
    congrArg (fun p : M ⟶ (ModuleCat.restrictScalars g.hom).obj N ↦ p threeTop)
      ((adj.homEquiv M N).apply_symm_apply f)
  intro hz
  have h : (0 : ℚ) = g.hom (coefficient threeTop) :=
    k.hom.map_zero.symm.trans ((congrArg k hz).symm.trans hk)
  rw [coefficient_threeTop] at h
  exact (by decide : (0 : ℚ) ≠ 3) h

private def targetChart : tensorTerms Q D.target [0] ≅ determinantObject Q D.target :=
  (eqToIso (congrArg (tensorTerms Q D.target) degrees_eq)).symm ≪≫
    removeZeroTerms Q D.target (degrees Z C) ≪≫
    eqToIso (congrArg (tensorTerms Q D.target) D.support)

private theorem tensorMap_cast (T : TermSources g C D) {is js : List ℤ} (h : is = js)
    (x : tensorTerms Z C js) :
    tensorMap g C D T is ((eqToIso (congrArg (tensorTerms Z C) h)).inv x) =
      (eqToIso (congrArg (tensorTerms Q D.target) h)).inv (tensorMap g C D T js x) := by
  cases h
  rfl

-- The comparison acts on the pure tensor `ι(1) ⊗ 3` by the prescribed even factor map and sends
-- the integer `3` in the unit factor to the rational `3`. The tested image is not zero.
example (T : TermSources g C D) :
    let c := (scalarComparison g C D T).comparison
    let y := c.hom (adj.unit.app (determinantObject Z C) threeTop)
    y = targetChart.hom (termMap g C D T 0 (factor.inv top) ⊗ₜ[ℚ] (3 : ℚ)) ∧ y ≠ 0 := by
  dsimp only
  constructor
  · rw [(scalarComparison g C D T).normalized]
    exact congrArg (fun z ↦ (eqToIso (congrArg (tensorTerms Q D.target) D.support)).hom
      ((removeZeroTerms Q D.target (degrees Z C)).hom z))
      (tensorMap_cast T degrees_eq (factor.inv top ⊗ₜ[ℤ] (3 : ℤ)))
  · exact ((scalarComparison g C D T).comparison.toLinearEquiv.map_ne_zero_iff).mpr unit_ne_zero
