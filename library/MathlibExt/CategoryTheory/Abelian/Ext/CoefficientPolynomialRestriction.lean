/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientPolynomialTarget
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientRestriction
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientReindex

/-!
# Restriction and source reindexing of polynomial coefficient modules

Polynomial target actions commute with the original restriction-of-scalars
comparison and with source reindexing. These comparison maps retain each Ext
class; the source functor and the reindexing functor are arbitrary.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' vB u u' uA uB uR w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)

/-- **Polynomial actions commute with coefficient restriction.** For arbitrary $F$,
$\theta:A\to\operatorname{End}(F)$, a ring map $r:B\to A$, degree $n$,
$b\in\operatorname{End}(Y)$ and $p\in\mathbb Z[T]$, the original restriction
comparison intertwines the two polynomial operators on the same Ext class.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_restriction {B : Type uR} [Ring B]
    (r : B →+* A) (X : C) (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ) :
    (F.coefficientExtPolynomialRingHom (θ.comp r) X Y n b p).asHom ≫
        (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y =
      (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y ≫
        (ModuleCat.restrictScalars r.op).map
          (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientExtTargetRestrictionIso_hom_apply, coefficientExtPolynomialRingHom_apply]

/-- **Polynomial actions commute with source reindexing.** For arbitrary functors
$K:\mathcal B\to\mathcal C$ and $F:\mathcal C\to\mathcal D$, a coefficient map
$\theta$, degree $n$ and $p\in\mathbb Z[T]$, the original reindexing comparison
retains the polynomial target operator at $F(K(X))$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_reindex {B : Type uB} [Category.{vB} B]
    (K : B ⥤ C) (X : B) (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ) :
    ((K ⋙ F).coefficientExtPolynomialRingHom (F.coefficientExtReindexRing θ K)
        X Y n b p).asHom ≫ (F.coefficientExtTargetReindexIso θ K X n).hom.app Y =
      (F.coefficientExtTargetReindexIso θ K X n).hom.app Y ≫
        (F.coefficientExtPolynomialRingHom θ (K.obj X) Y n b p).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientExtTargetReindexIso_hom_apply, coefficientExtPolynomialRingHom_apply]

/-- **The inverse coefficient comparison retains the polynomial action.** For
arbitrary $F$, $\theta$, $r:B\to A$ and $p\in\mathbb Z[T]$, returning along the
original restriction isomorphism also intertwines $p(b)$ in degree $n$.

Source: derived here.
-/
theorem coefficientExtPolynomialRingHom_restriction_inv {B : Type uR} [Ring B]
    (r : B →+* A) (X : C) (Y : D) (n : ℕ) (b : End Y) (p : Polynomial ℤ) :
    (ModuleCat.restrictScalars r.op).map
        (F.coefficientExtPolynomialRingHom θ X Y n b p).asHom ≫
          (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y =
      (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y ≫
        (F.coefficientExtPolynomialRingHom (θ.comp r) X Y n b p).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ξ
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientExtTargetRestrictionIso_inv_apply, coefficientExtPolynomialRingHom_apply]

end CategoryTheory.Functor
