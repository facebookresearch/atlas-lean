/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerData
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import MathlibExt.CategoryTheory.NatIso

/-!
# Excision for singular homology with coefficients in a ring

Let $R$ be a commutative ring. A linear map $R \to M$ is determined by the image of $1$, so
the functor of linear maps out of $R$ is the underlying-set functor on $R$-modules. Hence the
regular module $R$ is a separator of the category of $R$-modules, and it is finitely
presentable: linear maps out of it commute with filtered colimits. Together with projectivity,
these are the hypotheses of the interiors-cover form of singular excision, so integer-graded
singular homology with coefficients in $R$ is excisive. This is the ring-coefficient
counterpart of excision for abelian-group coefficients.

## References

* [A. Hatcher, *Algebraic Topology* (§2.1, Theorem 2.20)][hatcher2022online]: excision.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

namespace ModuleCat

variable (R : Type u) [CommRing R]

-- Evaluation at `1` identifies linear maps out of `R` with elements of the target.
private noncomputable def coyonedaObjSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun T => (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf R ℤ T).toEquiv).toIso)
    (fun _ => rfl)

/-- **A commutative ring separates its modules.** For a commutative ring $R$, two linear maps
$f, g \colon M \to N$ of $R$-modules with $f \circ h = g \circ h$ for every linear map
$h \colon R \to M$ are equal: the regular module $R$ is a separator of the category of
$R$-modules. -/
theorem isSeparator_of_self : IsSeparator (ModuleCat.of R R) :=
  (isSeparator_iff_faithful_coyoneda_obj _).mpr
    (Functor.Faithful.of_iso (coyonedaObjSelfIsoForget R).symm)

/-- **A commutative ring is a finitely presentable module over itself.** For a commutative ring
$R$, linear maps out of the regular module $R$ commute with filtered colimits of $R$-modules. -/
noncomputable instance isFinitelyPresentable_of_self :
    IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun _ _ _ => preservesColimitsOfShape_of_natIso (coyonedaObjSelfIsoForget R).symm⟩

end ModuleCat

namespace AlgebraicTopology

variable (R : Type u) [CommRing R]

/-- **Singular homology with coefficients in a ring is excisive.** For a commutative ring $R$,
integer-graded singular homology with coefficients in $R$ satisfies excision: for subsets
$A, B$ of a space $X$ whose interiors cover $X$, the inclusion $(B, A \cap B) \to (X, A)$ induces
isomorphisms $H_k(B, A \cap B; R) \cong H_k(X, A; R)$ for every integer $k$. -/
noncomputable instance singularHomologyIntData_isExcisive_moduleCat :
    (singularHomologyIntData.{u} (ModuleCat.{u} R) (ModuleCat.of R R)).IsExcisive where
  isIso_map_excision := by
    intro z X A B h
    apply NatIso.isIso_map_int_of_nat
      (fun n => relativeSingularHomologyFunctor _ (ModuleCat.of R R) n)
      (relativeSingularHomologyIntFunctor _ (ModuleCat.of R R))
      (relativeSingularHomologyNatToIntIso _ (ModuleCat.of R R))
    · exact fun n => isIso_excisionHomologyMapULift (ModuleCat.of R R)
        (ModuleCat.isSeparator_of_self R) X A B (ModuleCat.of R R) h n
    · exact fun i hi =>
        isZero_relativeSingularHomologyIntFunctor_of_neg _ (ModuleCat.of R R) i hi _
    · exact fun i hi =>
        isZero_relativeSingularHomologyIntFunctor_of_neg _ (ModuleCat.of R R) i hi _

end AlgebraicTopology
