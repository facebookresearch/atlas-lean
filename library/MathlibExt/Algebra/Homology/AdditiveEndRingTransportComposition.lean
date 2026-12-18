/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.AdditiveEndRingAndIsoTransport
public import MathlibExt.Algebra.Homology.ProductActionExactScalarRestriction

/-!
# Actual end-ring coefficient transport retains native composition and scalar-chain coherence

The native functor-end map composes on original coefficients.
Native homCongr composes along actual isomorphisms, and the existing
scalar-restriction comparison retains each original two-step endomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE uR uS uT uM uN vV

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory MathlibExt.ProductActionScalar

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **Actual additive coefficient end-ring maps retain functor composition.**
All categories have their original independent object/morphism universes.
Functors and isomorphisms are actual displayed coefficient transports;
scalar restriction uses the existing native product-action comparison.

For actual additive \(F:C\to D\), \(G:D\to E\), original \(X\), and
\(f\in\mathrm{End}(X)\), the native map of \(F\gg G\) equals the two actual end-ring maps in order.

Source: derived here.
-/
theorem additiveFunctorEndRingMap_comp (F : C ⥤ D) [F.Additive]
    (G : D ⥤ E) [G.Additive] (X : C) (f : End X) :
    additiveFunctorEndRingMap (F ⋙ G) X f =
      additiveFunctorEndRingMap G (F.obj X) (additiveFunctorEndRingMap F X f) := rfl

/-- **Actual isomorphism end-ring transport retains native homCongr composition.**
All categories have their original independent object/morphism universes.
Functors and isomorphisms are actual displayed coefficient transports;
scalar restriction uses the existing native product-action comparison.

For actual \(e:X\simeq Y\), \(q:Y\simeq Z\), and original \(f\),
the transport along \(e\gg q\) equals successive native ring transports along \(e\) then \(q\).

Source: derived here.
-/
theorem isoEndRingEquiv_trans {X Y Z : C} (e : X ≅ Y) (q : Y ≅ Z) (f : End X) :
    isoEndRingEquiv (e ≪≫ q) f = isoEndRingEquiv q (isoEndRingEquiv e f) := by
  apply (End.homEquiv).injective
  exact Iso.homCongr_trans e e q q f.asHom

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

/-- **The actual scalar chain retains its original endomorphism coefficient.**
All categories have their original independent object/morphism universes.
Functors and isomorphisms are actual displayed coefficient transports;
scalar restriction uses the existing native product-action comparison.

For \(\phi:R\to S\), \(\psi:S\to T\), and original product action \(X\)
over \(T\), conjugating the direct native restriction by its existing comparison isomorphism
gives the two-step end-ring transport \(H_\psi\) then \(H_\phi\), in the typed native order.

Source: derived here.
-/
theorem scalarEndRingMap_chain (φ : R →+* S) (ψ : S →+* T)
    (X : Action (ModuleCat.{vV} T) (M × N)) (f : End X) :
    isoEndRingEquiv ((scalarActionRestrictionComp (M := M) (N := N) φ ψ).app X)
      (additiveFunctorEndRingMap (scalarActionRestriction (ψ.comp φ)) X f) =
      additiveFunctorEndRingMap (scalarActionRestriction φ)
        ((scalarActionRestriction ψ).obj X)
        (additiveFunctorEndRingMap (scalarActionRestriction ψ) X f) := by
  apply (End.homEquiv).injective
  apply (cancel_epi ((scalarActionRestrictionComp (M := M) (N := N) φ ψ).app X).hom).mp
  have h := (scalarActionRestrictionComp (M := M) (N := N) φ ψ).hom.naturality f.asHom
  simpa [isoEndRingEquiv, Iso.homCongr, additiveFunctorEndRingMap, Category.assoc] using h

end MathlibExt.ScalarBoundaryObservation
