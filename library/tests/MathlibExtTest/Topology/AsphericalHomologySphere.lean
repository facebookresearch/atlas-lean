/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.AsphericalHomologySphere
import MathlibExt.AlgebraicTopology.SingularHomology.RingCoefficientExcision
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import MathlibExt.Topology.Homotopy.CubeBoundarySphere
import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Tests for `MathlibExt.Topology.AsphericalHomologySphere`

The round 4-sphere is an integer homology 4-sphere but not aspherical, because its fourth homotopy
group is nontrivial. So the homology condition does not imply asphericity, and the manifold is not
homeomorphic to the 4-sphere. It is not contractible either, since its fourth homology group is
infinite cyclic.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Topology ContinuousMap
open Metric (sphere)
open scoped unitInterval Topology.Homotopy

namespace MathlibExtTest.Topology.AsphericalHomologySphere

open MathlibExt.Topology.AsphericalHomologySphereWanted.Topology

/-- The unit sphere in `ℝ⁵`. -/
abbrev S4 : Type := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

private theorem rank_gt : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- The round 4-sphere as a closed 4-manifold. -/
def roundSphere : Closed4Manifold :=
  have : ConnectedSpace S4 :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere rank_gt 0 zero_le_one)
  have : Nonempty S4 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  ⟨S4⟩

/-- `H₄(S⁴; ℤ)` is infinite cyclic. -/
theorem fourth_homology_sphere : Nonempty (intHomology 4 (TopCat.of S4) ≅ ModuleCat.of ℤ ℤ) := by
  let e : TopCat.of S4 ≅ TopCat.sphere.{0} 4 := TopCat.isoOfHomeo Homeomorph.ulift.symm
  exact ⟨((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (ModuleCat.of ℤ ℤ)).mapIso e ≪≫
    ((reducedSingularHomologyFunctorIso (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 4
      (by norm_num)).app _).symm ≪≫ reducedSphereHomologyIso.{0} (ModuleCat.of ℤ ℤ) 4⟩

private theorem not_isZero_int : ¬ Limits.IsZero (ModuleCat.of ℤ ℤ) := fun h ↦ by
  have := ModuleCat.subsingleton_of_isZero h
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- A space with the fourth homology of the 4-sphere is not contractible. -/
theorem not_contractible {X : Type} [TopologicalSpace X]
    (e : intHomology 4 (TopCat.of X) ≅ intHomology 4 (TopCat.of S4)) : ¬ ContractibleSpace X := by
  intro h
  obtain ⟨f⟩ := fourth_homology_sphere
  exact not_isZero_int ((isZero_singularHomology_of_contractible (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) 4 (by norm_num) X).of_iso (e ≪≫ f).symm)

/-- The fourth homotopy group of the 4-sphere is nontrivial: otherwise the quotient map of the
4-cube onto the 4-sphere would contract, relative to the boundary, and so would the identity. -/
theorem nontrivial_pi_four_sphere (s : S4) : ¬ Subsingleton (HomotopyGroup (Fin 4) S4 s) := by
  intro hs
  obtain ⟨q, hq, hb, hk⟩ := Cube.exists_boundaryQuotientMap_sphere (n := 4) s
  let g : Ω^ (Fin 4) S4 s := ⟨q, fun u hu ↦ (hb u).mpr hu⟩
  obtain ⟨H⟩ : GenLoop.Homotopic g GenLoop.const :=
    Quotient.exact (hs.elim (⟦g⟧ : HomotopyGroup (Fin 4) S4 s) ⟦GenLoop.const⟧)
  let Q : C(I × (I^ Fin 4), I × S4) := (ContinuousMap.id I).prodMap q
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous
    (Function.surjective_id.prodMap hq.surjective)
  have hf : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, u⟩ ⟨t', v⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    rcases (hk u v).mp (congrArg Prod.snd h) with rfl | ⟨hu, hv⟩
    · rfl
    · exact ((H.eq_fst t hu).trans ((hb u).mpr hu)).trans
        ((H.eq_fst t hv).trans ((hb v).mpr hv)).symm
  let K : C(I × S4, S4) := hQ.lift H.toContinuousMap hf
  have hK (t : I) (u : I^ Fin 4) : K (t, q u) = H (t, u) :=
    DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hf) (t, u)
  have null : (ContinuousMap.id S4).Nullhomotopic := by
    refine ⟨s, ⟨⟨K, fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
    · obtain ⟨u, rfl⟩ := hq.surjective x
      exact (hK 0 u).trans (H.apply_zero u)
    · obtain ⟨u, rfl⟩ := hq.surjective x
      exact (hK 1 u).trans (H.apply_one u)
  have := (contractible_iff_id_nullhomotopic S4).mpr null
  exact not_contractible (Iso.refl _) this

/-- The round sphere satisfies the homological condition. -/
theorem roundSphere_isIntegerHomologySphere : roundSphere.IsIntegerHomologySphere :=
  fun _ ↦ ⟨Iso.refl _⟩

/-- The round sphere is not aspherical. -/
theorem not_isAspherical_roundSphere : ¬ roundSphere.IsAspherical := fun h ↦
  have s : S4 := roundSphere.nonempty.some
  nontrivial_pi_four_sphere s (h 4 (by norm_num) s)

/-- The theorem gives a closed 4-manifold with the integral homology of the 4-sphere which is
neither homeomorphic to the 4-sphere nor contractible. -/
theorem exists_homology_sphere_not_sphere : ∃ M : Closed4Manifold, M.IsIntegerHomologySphere ∧
    IsEmpty (M.carrier ≃ₜ S4) ∧ ¬ ContractibleSpace M.carrier := by
  obtain ⟨M, hA, hH⟩ := aspherical_integer_homology_four_sphere
  refine ⟨M, hH, ⟨fun e ↦ ?_⟩, not_contractible (hH 4).some⟩
  obtain ⟨x⟩ := M.nonempty
  exact nontrivial_pi_four_sphere (e x)
    ((e.subsingleton_homotopyGroup_iff (Fin 4) x).mp (hA 4 (by norm_num) x))

/-- Asphericity and homology in one degree: the fourth homotopy group is trivial while the fourth
homology group is infinite cyclic. -/
theorem exists_trivial_pi_four_and_homology : ∃ M : Closed4Manifold,
    (∀ x : M.carrier, Subsingleton (HomotopyGroup (Fin 4) M.carrier x)) ∧
      Nonempty (intHomology 4 (TopCat.of M.carrier) ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨M, hA, hH⟩ := aspherical_integer_homology_four_sphere
  exact ⟨M, hA 4 (by norm_num), ⟨(hH 4).some ≪≫ fourth_homology_sphere.some⟩⟩

end MathlibExtTest.Topology.AsphericalHomologySphere
