/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExactLimits
public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeCoproducts
public import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Singular cohomology of disjoint unions

Restriction along the summand inclusions gives the full product of cohomology groups, both
for spaces and for pairs. We use coproducts of integral chains and the exactness of arbitrary
products of abelian groups, not a finite biproduct or a finite-support condition.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 201–202 (induced maps and the product axiom). Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe u

namespace AlgebraicTopology

private abbrev relChains : TopPair.{u} ⥤ ChainComplex AddCommGrpCat.{u} ℕ :=
  relativeSingularChainFunctor _ singularIntegralCoefficients.{u}

private abbrev cohom (G : AddCommGrpCat.{u}) (n : ℕ) :=
  homCochainComplexFunctor AddCommGrpCat G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n

variable {J : Type u}

private def restrictionFan {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {X : J → C} (c : Cofan X) (hc : IsColimit c) (K : C ⥤ D) (F : Dᵒᵖ ⥤ E)
    [PreservesColimit (Discrete.functor X) K]
    [PreservesLimit (Discrete.functor fun j => op (K.obj (X j))) F] :
    IsLimit (Fan.mk (F.obj (op (K.obj c.pt))) fun j => F.map (K.map (c.inj j)).op) := by
  let s := Cofan.mk (K.obj c.pt) (fun j => K.map (c.inj j))
  let hs : IsColimit s := (Cofan.isColimitMapCoconeEquiv K X c) (isColimitOfPreserves K hc)
  exact (Fan.isLimitMapConeEquiv F _ s.op) (isLimitOfPreserves F (Cofan.IsColimit.op hs))

variable (G : AddCommGrpCat.{u})

/-- **Relative cochains on a disjoint union form a product.** For any family of topological
pairs $(X_j,A_j)$ and any abelian group $G$, restriction to the summands exhibits the cochain
complex of their disjoint union as the product of the complexes $C^*(X_j,A_j;G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 202 (disjoint unions of spaces and pairs). -/
def relativeCochainDisjointUnionIsProduct (P : J → TopPair.{u}) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let F := homCochainComplexFunctor AddCommGrpCat G
    IsLimit (Fan.mk (F.obj (op (K.obj (TopPair.sigma.{u, u} P)))) fun j =>
      F.map (K.map (TopPair.sigmaι.{u, u} P j)).op) := by
  intro K F
  let c := TopPair.sigmaCofan.{u, u} P
  let h := restrictionFan (X := P) c (TopPair.sigmaCofanIsColimit.{u, u} P) K F
  exact h

private def relLimit (P : J → TopPair.{u}) (n : ℕ) :
    IsLimit (Fan.mk ((cohom G n).obj (op (relChains.obj (TopPair.sigma.{u, u} P)))) fun j =>
      (cohom G n).map (relChains.map (TopPair.sigmaι.{u, u} P j)).op) := by
  let c := TopPair.sigmaCofan.{u, u} P
  let h := restrictionFan (X := P) c (TopPair.sigmaCofanIsColimit.{u, u} P) relChains.{u}
    (cohom G n)
  exact h

private def absLimit (X : J → TopCat.{u}) (n : ℕ) :
    IsLimit (Fan.mk ((cohom G n).obj (op (singularIntegralChainFunctor.obj (TopCat.of (Σ j, X j)))))
      fun j => (cohom G n).map (singularIntegralChainFunctor.map (TopCat.sigmaι X j)).op) :=
  restrictionFan (TopCat.sigmaCofan X) (TopCat.sigmaCofanIsColimit X) singularIntegralChainFunctor
    (cohom G n)

/-- **Relative singular cohomology of a disjoint union is a direct product.** For any family
of pairs $(X_j,A_j)$, abelian group $G$, and $n\ge0$, restricting to the components gives
$H^n(\bigsqcup_j X_j,\bigsqcup_j A_j;G)\cong\prod_j H^n(X_j,A_j;G)$. All families of
classes occur, with no finite-support condition on their components.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 202. -/
def relativeCohomologyDisjointUnionIso (P : J → TopPair.{u}) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let F := homCochainComplexFunctor _ G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
    F.obj (op (K.obj (TopPair.sigma.{u, u} P))) ≅
      AddCommGrpCat.of (∀ j, F.obj (op (K.obj (P j)))) :=
  (relLimit G P n).conePointUniqueUpToIso (AddCommGrpCat.HasLimit.productLimitCone _).isLimit

@[simp]
theorem relativeCohomologyDisjointUnionIso_apply (P : J → TopPair.{u}) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let F := homCochainComplexFunctor _ G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
    let H := K.op ⋙ F
    let e : H.obj (op (TopPair.sigma.{u, u} P)) ≅ AddCommGrpCat.of (∀ j, H.obj (op (P j))) :=
      relativeCohomologyDisjointUnionIso G P n
    ∀ (a : H.obj (op (TopPair.sigma.{u, u} P))) (j : J),
      e.hom a j = H.map (TopPair.sigmaι.{u, u} P j).op a := by
  intro K F H e a j
  let t := AddCommGrpCat.HasLimit.productLimitCone (fun i => F.obj (op (K.obj (P i))))
  have h := (relLimit G P n).conePointUniqueUpToIso_hom_comp t.isLimit ⟨j⟩
  exact ConcreteCategory.congr_hom h a

/-- **Singular cohomology of a disjoint union is a direct product.** For any family of spaces
$X_j$, abelian group $G$, and $n\ge0$, restriction along the inclusions of the summands gives
an isomorphism $H^n(\bigsqcup_jX_j;G)\cong\prod_j H^n(X_j;G)$ onto the full product.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 202. -/
def singularCohomologyDisjointUnionIso (X : J → TopCat.{u}) (n : ℕ) :
    let K := singularIntegralChainFunctor.{u}
    let F := homCochainComplexFunctor _ G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
    F.obj (op (K.obj (TopCat.of (Σ j, X j)))) ≅ AddCommGrpCat.of (∀ j, F.obj (op (K.obj (X j)))) :=
  (absLimit G X n).conePointUniqueUpToIso (AddCommGrpCat.HasLimit.productLimitCone _).isLimit

@[simp]
theorem singularCohomologyDisjointUnionIso_apply (X : J → TopCat.{u}) (n : ℕ) (a) (j : J) :
    (singularCohomologyDisjointUnionIso G X n).hom a j =
      homologyMap ((homCochainComplexFunctor _ G).map
        (singularIntegralChainFunctor.map (TopCat.sigmaι X j)).op) n a :=
  ConcreteCategory.congr_hom ((absLimit G X n).conePointUniqueUpToIso_hom_comp
    (AddCommGrpCat.HasLimit.productLimitCone _).isLimit ⟨j⟩) a

/-- **Pullback between disjoint unions acts on each component.** Let $r:I\to J$ and let
$f_i:P_i\to Q_{r(i)}$ be maps of topological pairs. Under the product description of relative
cohomology with abelian coefficients, the map of disjoint unions pulls a family $(a_j)$ back
to $(f_i^*a_{r(i)})$. The index map need not be injective or surjective.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 201–202, for pullbacks and the product decomposition. The explicit
reindexing formula is derived here. -/
theorem relativeCohomologyDisjointUnionIso_pullback {I : Type u} (P : I → TopPair.{u})
    (Q : J → TopPair.{u}) (r : I → J) (f : ∀ i, P i ⟶ Q (r i)) (n : ℕ) :
    let K := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    let H := K.op ⋙ homCochainComplexFunctor _ G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n
    let m : TopPair.sigma.{u, u} P ⟶ TopPair.sigma.{u, u} Q :=
      Cofan.IsColimit.desc (TopPair.sigmaCofanIsColimit.{u, u} P)
        (fun i => f i ≫ TopPair.sigmaι.{u, u} Q (r i))
    let eP : H.obj (op (TopPair.sigma.{u, u} P)) ≅ AddCommGrpCat.of (∀ i, H.obj (op (P i))) :=
      relativeCohomologyDisjointUnionIso G P n
    let eQ : H.obj (op (TopPair.sigma.{u, u} Q)) ≅ AddCommGrpCat.of (∀ j, H.obj (op (Q j))) :=
      relativeCohomologyDisjointUnionIso G Q n
    ∀ (a : H.obj (op (TopPair.sigma.{u, u} Q))) (i : I),
      eP.hom (H.map m.op a) i = H.map (f i).op (eQ.hom a (r i)) := by
  intro K H m eP eQ a i
  have w : TopPair.sigmaι.{u, u} P i ≫ m = f i ≫ TopPair.sigmaι.{u, u} Q (r i) :=
    Cofan.IsColimit.fac (TopPair.sigmaCofanIsColimit.{u, u} P) _ i
  have eqop : m.op ≫ (TopPair.sigmaι.{u, u} P i).op =
      (TopPair.sigmaι.{u, u} Q (r i)).op ≫ (f i).op := congrArg Quiver.Hom.op w
  have square := (H.map_comp m.op (TopPair.sigmaι.{u, u} P i).op).symm.trans
    ((congrArg H.map eqop).trans (H.map_comp (TopPair.sigmaι.{u, u} Q (r i)).op (f i).op))
  exact (relativeCohomologyDisjointUnionIso_apply G P n (H.map m.op a) i).trans
    ((ConcreteCategory.congr_hom square a).trans
      (congrArg (fun b => H.map (f i).op b)
        (relativeCohomologyDisjointUnionIso_apply G Q n a (r i)).symm))

end AlgebraicTopology
