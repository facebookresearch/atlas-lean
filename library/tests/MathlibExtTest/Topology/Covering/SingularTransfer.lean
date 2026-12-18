/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.SingularTransfer
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Category.Grp.Abelian

open CategoryTheory Limits Set Function AlgebraicTopology
open IsCoveringMap.Transfer MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels

-- The transfer on integral homology places d times every base class in the image of projection.
example {E X : TopCat.{0}} (p : E ⟶ X) (hp : IsCoveringMap p) (hf : ∀ x : X, Finite (p ⁻¹' {x}))
    {d : ℕ} (hd : ∀ x : X, Nat.card (p ⁻¹' {x}) = d) (q : ℕ)
    (a : (((singularHomologyFunctor AddCommGrpCat q).obj (AddCommGrpCat.of ℤ)).obj X)) :
    ∃ b, (((singularHomologyFunctor AddCommGrpCat q).obj (AddCommGrpCat.of ℤ)).map p).hom b =
      d • a := by
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat (.down ℕ) q
  let R := AddCommGrpCat.of ℤ
  have hh := congrArg H.map (transfer_comp_projection p R hp hf hd)
  rw [H.map_comp, H.map_nsmul, H.map_id] at hh
  refine ⟨(H.map (chainTransfer p R hp hf)).hom a, ?_⟩
  exact congrArg (fun k ↦ (AddCommGrpCat.Hom.hom k) a) hh

-- Two discrete sheets interchanged by Z/2. Over F₃ any invariant class has a unique descent.
private abbrev G := Multiplicative (ZMod 2)
private abbrev E := TopCat.of G
private abbrev X := TopCat.of PUnit.{1}
private def proj : E ⟶ X := TopCat.ofHom (ContinuousMap.const G PUnit.unit)

private lemma cover : IsQuotientCoveringMap proj G where
  toIsQuotientMap := IsOpenMap.isQuotientMap (fun _ _ ↦ isOpen_discrete _)
    continuous_const (fun x ↦ ⟨1, Subsingleton.elim _ x⟩)
  continuous_const_smul _ := continuous_of_discreteTopology
  apply_eq_iff_mem_orbit := fun {a b} ↦ ⟨fun _ ↦ ⟨a * b⁻¹, inv_mul_cancel_right ..⟩,
    fun _ ↦ Subsingleton.elim ..⟩
  disjoint e := by
    refine ⟨{e}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
    rintro g ⟨v, ⟨w, hw, rfl⟩, hv⟩
    obtain rfl : w = e := hw
    exact mul_right_cancel (show g * w = 1 * w from hv.trans (one_mul w).symm)

-- Projecting and transferring in the two-sheet cover adds the identity and the sheet exchange.
example (R : AddCommGrpCat.{0}) :
    let swap := TopCat.ofHom (⟨fun e : E ↦ Multiplicative.ofAdd (1 : ZMod 2) • e,
      continuous_of_discreteTopology⟩ : C(E, E))
    SSet.chainComplexMap (TopCat.toSSet.map proj) R ≫
        chainTransfer proj R cover.isCoveringMap (fun _ ↦ inferInstance) =
      𝟙 _ + SSet.chainComplexMap (TopCat.toSSet.map swap) R := by
  dsimp only
  rw [projection_comp_transfer proj R (fun _ ↦ inferInstance) cover]
  let A (g : G) := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
    (⟨fun e : E ↦ g • e, continuous_of_discreteTopology⟩ : C(E, E)))) R
  change ∑ g : G, A g = _
  rw [← (Multiplicative.ofAdd : ZMod 2 ≃ G).sum_comp A]
  change ∑ i : Fin 2, A (Multiplicative.ofAdd i) = _
  rw [Fin.sum_univ_two]
  congr 1
  have hi : TopCat.ofHom (⟨fun e : E ↦ (1 : G) • e, continuous_of_discreteTopology⟩ : C(E, E)) =
      𝟙 E := by
    apply ConcreteCategory.hom_ext
    intro e
    exact one_smul G e
  dsimp only [A]
  erw [hi, TopCat.toSSet.map_id]
  exact ((SSet.chainComplexFunctor AddCommGrpCat).obj R).map_id _

example (q : ℕ) (y : (singularCochains (ZMod 3) E).homology q)
    (hy : ∀ g : G, (HomologicalComplex.homologyMap (singularCochainsMap (ZMod 3)
      (TopCat.ofHom (⟨fun e : E ↦ g • e, cover.continuous_const_smul g⟩ : C(E, E)))) q).hom y = y) :
    ∃! x, (HomologicalComplex.homologyMap (singularCochainsMap (ZMod 3) proj) q).hom x = y := by
  have hc : (Fintype.card G : ZMod 3) ≠ 0 := by decide
  obtain ⟨hinj, hrange⟩ := cohomologyPullback_injective_range (ZMod 3) q proj cover hc
  obtain ⟨x, hx⟩ := (hrange y).mpr hy
  exact ⟨x, hx, fun z hz ↦ hinj (hz.trans hx.symm)⟩
