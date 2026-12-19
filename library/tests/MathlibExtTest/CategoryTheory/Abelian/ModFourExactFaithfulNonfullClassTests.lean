/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ExactFaithfulProjectiveClassReflection
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyCoefficientNaturality
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonfullDiagonalQuotientTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Nonzero projective-source classes under a genuinely nonfull exact faithful coefficient

The native diagonal functor is faithful and preserves finite limits and colimits,
but its published mod-four control proves it is not full. The general exact faithful
criterion nevertheless reflects the original free-source cohomology classes of an
unbounded zero-differential complex. The coefficient retaining only the first
coordinate is nonzero and noninvertible and satisfies the actual homology diagram.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourExactFaithfulNonfullClass

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

private abbrev Δ : C ⥤ C × C := Functor.diag C
private instance : Δ.Additive := by infer_instance
private instance : Δ.Faithful := by infer_instance
private instance : PreservesFiniteLimits Δ := by infer_instance
private instance : PreservesFiniteColimits Δ := by infer_instance

/-- **The actual exact faithful coefficient is genuinely nonfull.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and native
$\Delta:C\to C\times C$, $X\mapsto(X,X)$.
This additive functor is faithful and preserves finite limits and colimits,
while the published original pair-coordinate control gives $\neg\Delta.\mathrm{Full}$.

Source: derived here. -/
lemma diagonal_exact_faithful_not_full : ¬ Δ.Full :=
  MathlibExtTest.ModFourNonfullDiagonalQuotient.diagonal_not_full

/-- **The actual original identity class has a normalized diagonal image in every integer degree.**
For $R=\mathbb Z/4$, free projective $P=R$, $Z^n=P,d=0$ and $n\in\mathbb Z$,
let $x_n=[\mathrm{id}_P]$ be the original native single-source class.
Using the native single comparison $\chi_\Delta$, define
$y_n=(\chi_\Delta^{-1})^*(\Delta_*x_n)
\in H^n\operatorname{Hom}(\Delta(P)[0],\Delta Z)$.

Source: derived here. -/
def diagonalIdentityClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor (C × C) 0).obj (Δ.obj P))
      ((Δ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) n :=
  CohomologyClass.precompAddHom
    ((HomologicalComplex.singleMapHomologicalComplex Δ (.up ℤ) 0).inv.app P)
    (CohomologyClass.mapFunctorAddHom Δ (identityClass n))

/-- **Exact faithfulness retains the genuine nonzero original class despite lack of fullness.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, $P=R$, original
$Z^n=P,d=0$, $n\in\mathbb Z$ and nonfull native diagonal $\Delta:C\to C\times C$.
The actual normalized $y_n=(\chi_\Delta^{-1})^*(\Delta_*[\mathrm{id}_P])$ is nonzero.
The general projective-source criterion uses exact faithfulness, not a full-functor premise.

Source: derived here. -/
lemma diagonalIdentityClass_ne_zero (n : ℤ) : diagonalIdentityClass n ≠ 0 := by
  intro h
  apply identityClass_ne_zero n
  exact (projectiveClass_exactFaithful_eq_zero Δ P zeroComplex n (identityClass n)).1 h

/-- **The actual nonfull exact faithful coefficient gives an injective original quotient
map.**
For $R=\mathbb Z/4$, $P=R$, $Z^n=P,d=0$, $n\in\mathbb Z$ and native nonfull
$\Delta:C\to C\times C$, the original normalized projective-source map
$\zeta_\Delta:H^n\operatorname{Hom}(P[0],Z)\to H^n\operatorname{Hom}(\Delta(P)[0],\Delta Z)$
is injective by the exact faithful criterion. No fullness or image-projectivity
assumption is supplied.

Source: derived here. -/
lemma diagonal_normalized_quotient_injective (n : ℤ) :
    Function.Injective (fun x :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n =>
        CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Δ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Δ x)) :=
  projectiveClass_exactFaithful_injective Δ P zeroComplex n

/-- **The actual pair-coordinate coefficient is additive, noninvertible and retains the
first coordinate.**
Let $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and native diagonal $\Delta$.
The original transformation $\tau:\Delta\to\Delta$ has component
$\tau_X=(\mathrm{id}_X,0)$; its naturality is native pair composition.

Source: derived here. -/
def firstCoordinateCoefficient : Δ ⟶ Δ where
  app X := (𝟙 X, 0)
  naturality {X Y} f := by
    apply Prod.ext <;> simp

/-- **The actual coefficient component is nonzero on the original free module.**
For $R=\mathbb Z/4$, free $P=R$ and native diagonal $\Delta$,
$\tau_P=(\mathrm{id}_P,0):\Delta(P)\to\Delta(P)$ is nonzero.
The first coordinate evaluated at $1\in R$ gives the actual value one.

Source: derived here. -/
lemma firstCoordinateCoefficient_ne_zero : firstCoordinateCoefficient.app P ≠ 0 := by
  intro h
  have he := congrArg (fun f : Δ.obj P ⟶ Δ.obj P => f.1 (1 : R)) h
  change (1 : R) = 0 at he
  exact (by decide : (1 : R) ≠ 0) he

/-- **The original coefficient component is noninvertible.**
For $R=\mathbb Z/4$, $P=R$, native diagonal $\Delta$ and
$\tau_P=(\mathrm{id}_P,0)$, the actual component is not an isomorphism.
If it were, its inverse second coordinate would give $0=\mathrm{id}_P$,
contradicted by the native value at $1\in R$.

Source: derived here. -/
lemma firstCoordinateCoefficient_not_isIso : ¬ IsIso (firstCoordinateCoefficient.app P) := by
  intro h
  letI := h
  have he := IsIso.inv_hom_id (firstCoordinateCoefficient.app P)
  have hv := congrArg (fun f : Δ.obj P ⟶ Δ.obj P => f.2 (1 : R)) he
  change (0 : R) = 1 at hv
  exact (by decide : (0 : R) ≠ 1) hv

/-- **The nonfull exact faithful coefficient and noninvertible transformation give the
native diagram.**
For $R=\mathbb Z/4$, $P=R$, $Z^n=P,d=0$, $n\in\mathbb Z$, native nonfull $\Delta$
and original nonzero $x_n=[\mathrm{id}_P]$, let $y_n=\zeta_\Delta x_n$.
With $\tau_X=(\mathrm{id}_X,0)$, the actual readout obeys
$\sigma_{\Delta P,\Delta Z,n}(y_n);H^n(\tau_Z)
=\tau_P;\sigma_{\Delta P,\Delta Z,n}(y_n)$.
The generic coefficient diagram retains the original noninvertible component.

Source: derived here. -/
lemma diagonal_identity_coefficient_homology_diagram (n : ℤ) :
    singleSourceHomologyComparison (Δ.obj P) ((Δ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) n
        (diagonalIdentityClass n) ≫
        HomologicalComplex.homologyMap
          ((firstCoordinateCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
      firstCoordinateCoefficient.app P ≫
        singleSourceHomologyComparison (Δ.obj P)
          ((Δ.mapHomologicalComplex (.up ℤ)).obj zeroComplex) n (diagonalIdentityClass n) :=
  singleSourceHomologyComparison_mapped_natTrans Δ Δ P zeroComplex n
    firstCoordinateCoefficient (identityClass n)

end MathlibExtTest.ModFourExactFaithfulNonfullClass
