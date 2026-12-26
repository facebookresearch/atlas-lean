/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Characteristic
public import MathlibExt.AlgebraicTopology.SimplicialSet.RealizationStdSimplex
public import MathlibExt.Topology.Constructions.MobiusFoldedTriangle
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Realizing the two Möbius triangles
-/

public noncomputable section
open CategoryTheory Limits SimplexCategory Convexity
open scoped Simplicial unitInterval
namespace MobiusSeam
open Geometry

private abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))
private def flat (p : D 2) : Tri :=
  ⟨(p.weights 2, p.weights 1 + p.weights 2), p.nonneg _, by
    change p.weights 2 ≤ p.weights 1 + p.weights 2; linarith [p.weights_nonneg 1], by
    change p.weights 1 + p.weights 2 ≤ 1
    have h := p.total_of_fintype; rw [Fin.sum_univ_three] at h; linarith [p.weights_nonneg 0]⟩

private def bary (z : Tri) : D 2 := by
  let w : Fin 3 → ℝ := ![1-z.val.2,z.val.2-z.val.1,z.val.1]
  refine ⟨Finsupp.equivFunOnFinite.symm w, ?_, ?_⟩
  · intro i; change 0 ≤ w i; fin_cases i <;> simp [w] <;> linarith [z.2.1,z.2.2.1,z.2.2.2]
  · rw [Finsupp.sum_fintype _ _ (by simp)]; change (∑ i, w i) = 1
    rw [Fin.sum_univ_three]; dsimp [w]; ring

def triangleIso : StdSimplex ℝ (Fin 3) ≃ₜ Tri := Continuous.homeoOfEquivCompactToT2
  (f := { toFun := flat, invFun := bary, left_inv := fun p => by
            ext i; have h := p.total_of_fintype; rw [Fin.sum_univ_three] at h
            change (![1 - (p.weights 1 + p.weights 2),p.weights 1 + p.weights 2 - p.weights 2,
              p.weights 2] : Fin 3 → ℝ) i = p.weights i
            fin_cases i <;> simp; linarith
          right_inv := fun z => by
            apply Subtype.ext; apply Prod.ext <;> dsimp [flat,bary]; ring })
  (show Continuous flat from by unfold flat; fun_prop)

private abbrev firstMap : TopCat.of I ⟶ TopCat.of Tri := TopCat.ofHom ⟨first,by fun_prop⟩
private abbrev lastMap : TopCat.of I ⟶ TopCat.of Tri := TopCat.ofHom ⟨last,by fun_prop⟩
private abbrev quotientMap : TopCat.of Tri ⟶ TopCat.of Folded :=
  TopCat.ofHom ⟨triPoint,continuous_quot_mk⟩
private abbrev foldCofork := Cofork.ofπ quotientMap
  (show firstMap ≫ quotientMap = lastMap ≫ quotientMap
  from TopCat.ext (fun t => fold_join t))

private def foldIsColimit : IsColimit foldCofork := Cofork.IsColimit.mk _ (fun c => TopCat.ofHom
  ⟨Quot.lift c.π (by rintro _ _ ⟨t,rfl,rfl⟩; exact ConcreteCategory.congr_hom c.condition t),
    continuous_quot_lift _ c.π.hom.continuous⟩) (fun _ => rfl) (fun c g hg => by
      apply TopCat.ext; rintro ⟨t⟩; exact ConcreteCategory.congr_hom hg t)

abbrev intervalChart : SSet.toTop.obj Δ[1] ≅ TopCat.of I :=
  SSet.stdSimplex.toTopIso ⦋1⦌ ≪≫ TopCat.isoOfHomeo StdSimplex.homeomorphI
abbrev triangleChart : SSet.toTop.obj Δ[2] ≅ TopCat.of Tri :=
  SSet.stdSimplex.toTopIso ⦋2⦌ ≪≫ TopCat.isoOfHomeo triangleIso

private lemma weightsFace (p : D 1) (j : Fin 3) (i : Fin 3) :
    (StdSimplex.map (δ j) p).weights i =
      (if j.succAbove 0 = i then p.weights 0 else 0) +
        (if j.succAbove 1 = i then p.weights 1 else 0) := by
  simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Fin.sum_univ_two, Finsupp.single_apply,
    SimplexCategory.δ_apply, eq_comm]

private lemma face_tri (p : D 1) :
    flat (StdSimplex.map (δ (2 : Fin 3)) p) = first (StdSimplex.homeomorphI p) ∧
    flat (StdSimplex.map (δ (0 : Fin 3)) p) = last (StdSimplex.homeomorphI p) ∧
    flat (StdSimplex.map (δ (1 : Fin 3)) p) = long (StdSimplex.homeomorphI p) := by
  have h := p.total_fin_two
  constructor <;> try constructor
  all_goals apply Subtype.ext; apply Prod.ext <;>
    simp only [flat,StdSimplex.homeomorphI_apply_coe,weightsFace] <;>
    norm_num [Fin.succAbove, h]

private lemma coord_face (j : Fin 3) (f : TopCat.of I ⟶ TopCat.of Tri)
    (hf : ∀ p : D 1, flat (StdSimplex.map (δ j) p) = f (StdSimplex.homeomorphI p)) :
    SSet.toTop.map (SSet.stdSimplex.δ j) ≫ triangleChart.hom = intervalChart.hom ≫ f := by
  change _ ≫ (SSet.stdSimplex.toTopIso ⦋2⦌).hom ≫ _ = _
  erw [SSet.stdSimplex.toTopIso_naturality_assoc (δ j)]; apply TopCat.ext; intro x; exact hf _

private lemma cf : SSet.toTop.map front ≫ triangleChart.hom = intervalChart.hom ≫ firstMap :=
  coord_face 2 firstMap (fun p => (face_tri p).1)
private lemma cb : SSet.toTop.map back ≫ triangleChart.hom = intervalChart.hom ≫ lastMap :=
  coord_face 0 lastMap (fun p => (face_tri p).2.1)

private abbrev realCofork : Cofork (SSet.toTop.map front) (SSet.toTop.map back) :=
  Cofork.ofπ (triangleChart.hom ≫ quotientMap) (by
    rw [← Category.assoc, ← Category.assoc, cf, cb, Category.assoc, Category.assoc,
      show firstMap ≫ quotientMap = lastMap ≫ quotientMap from foldCofork.condition])

private def realColimit : IsColimit realCofork :=
  (Cofork.isColimitEquivOfIsos realCofork foldCofork intervalChart triangleChart
    (Iso.refl _) cf.symm cb.symm (by
    change triangleChart.inv ≫ (triangleChart.hom ≫ quotientMap) ≫ 𝟙 _ = quotientMap
    rw [Category.comp_id, Iso.inv_hom_id_assoc])).symm foldIsColimit

private abbrev fromReal (b : Bool) :=
  isColimitCoforkMapOfIsColimit SSet.toTop (chart_fold b) (chartColimit b)

/-- **The realization of each band is the twisted square.** Realize the single-triangle
simplicial band with its initial and final edges identified. Its realization is homeomorphic
to the unit square modulo the identification of one side with the opposite side reflected.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the two Möbius bands.
The realization isomorphism from the simplicial coequalizer is derived here. -/
def realizedBand (b : Bool) : SSet.toTop.obj (K (oneBand b)) ≅ TopCat.of Strip :=
  (fromReal b).coconePointUniqueUpToIso realColimit ≪≫
    TopCat.isoOfHomeo (X := TopCat.of Folded) (Y := TopCat.of Strip) stripHomeo

lemma realized_chart (b : Bool) (p : SSet.toTop.obj Δ[2]) :
    (realizedBand b).hom (SSet.toTop.map (chart b) p) =
      stripHomeo (triPoint (triangleChart.hom p)) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom (fromReal b) realColimit
    WalkingParallelPair.one
  exact congrArg stripHomeo (ConcreteCategory.congr_hom h p)

/-- **The realized shared edge goes twice round the core circle.** Parametrize the middle
face of either characteristic triangle by the standard oriented interval. After realizing
its inclusion in the band and projecting the twisted square to its core circle, this path
is exactly the positive loop of winding two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for boundary winding. The
pointwise formula through the realization homeomorphism is derived here. -/
theorem realized_seam (b : Bool) (t : I) :
    phase ((realizedBand b).hom
      (SSet.toTop.map (SSet.stdSimplex.δ 1 ≫ chart b) (intervalChart.inv t))) =
      AddCircle.zsmulLoop 1 0 2 t := by
  let f : TopCat.of I ⟶ TopCat.of Tri := TopCat.ofHom ⟨long, by fun_prop⟩
  rw [SSet.toTop.map_comp, ConcreteCategory.comp_apply, realized_chart]
  rw [← ConcreteCategory.comp_apply,
    coord_face 1 f (fun p => (face_tri p).2.2)]
  simpa [f] using boundary_winding.1 t

/-- **Realization glues the two Möbius bands along the shared simplicial seam.** The
square of inclusions of the seam and the two bands remains a pushout after geometric
realization. Its fourth space is the realization of the two-triangle double.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for gluing along the
boundary circle. The pushout statement for this explicit realization is derived here. -/
theorem realized_pushout :
    IsPushout (SSet.toTop.map (incl noBand (Set.empty_subset (oneBand false))))
    (SSet.toTop.map (incl noBand (Set.empty_subset (oneBand true))))
    (SSet.toTop.map (incl (oneBand false) (Set.subset_univ _)))
    (SSet.toTop.map (incl (oneBand true) (Set.subset_univ _))) := seamPushout.map SSet.toTop

end MobiusSeam
