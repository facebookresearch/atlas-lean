/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import MathlibExt.Algebra.Homology.FiniteStageSubgroups
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Realizing finitely generated subgroups of singular homology at one coefficient stage

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Exercises 17 and 18, p. 259 (direct limits, homology and finitely generated subgroups).
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace AlgebraicTopology

variable {J : Type u} [SmallCategory J] [IsFiltered J] (X : TopCat.{u})

private abbrev chainsAt := singularChainComplexFunctor.{u} AddCommGrpCat.{u} ⋙
  (evaluation _ _).obj X

omit [IsFiltered J] in
private theorem preserves_coefficient_chains : PreservesColimitsOfShape J (chainsAt X) := by
  apply preservesColimitsOfShape_of_eval
  intro i
  let S := (Functor.postcompose₂.obj (eval AddCommGrpCat.{u} (.down ℕ) i)).obj
    (singularChainComplexFunctor.{u} AddCommGrpCat.{u})
  have : S.IsLeftAdjoint :=
    (singularChainComplexFunctorAdjunction.{u} AddCommGrpCat.{u} i).isLeftAdjoint
  change PreservesColimitsOfShape J (S ⋙ (evaluation _ _).obj X)
  infer_instance

/-- **Realizing a finitely generated subgroup at one coefficient stage.**
Let $G$ be the filtered colimit of abelian coefficient groups $G_j$, and fix a space $X$ and
a degree $n\geq 0$. Each finitely generated subgroup $B\le H_n(X;G)$ has an injective lift to
$H_n(X;G_j)$ for some $j$. Composing this lift with change of coefficients along $G_j\to G$
recovers the inclusion of $B$, even if the coefficient transitions are not injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Exercises 17 and 18, p. 259, where commutation of homology with direct
limits and finite-stage realization of abelian subgroups are posed as exercises. This
application to change of coefficients in singular homology is derived here. -/
theorem exists_stage_coefficient_subgroup (F : J ⥤ AddCommGrpCat.{u}) {c : Cocone F}
    (hc : IsColimit c) (n : ℕ)
    (B : AddSubgroup (((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj c.pt).obj X))
    (hB : B.FG) :
    ∃ (j : J) (s : B →+ ((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj (F.obj j)).obj X),
      Function.Injective s ∧
        (((singularHomologyFunctor.{u} AddCommGrpCat.{u} n).map (c.ι.app j)).app X).hom.comp s =
          B.subtype := by
  have := preserves_coefficient_chains (J := J) X
  exact exists_stage_homology_subgroup (F ⋙ chainsAt X)
    (isColimitOfPreserves (chainsAt X) hc) n B hB

end AlgebraicTopology
