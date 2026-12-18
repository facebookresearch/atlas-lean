/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.MappedSingleCocycleNormalization
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorCoefficientMatrixTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonprojectiveHomologyComparisonTests

/-!
# Nonexact tensor coefficients on an original identity-class homology diagram

The tensor coefficient with two mod-two coordinates does not preserve finite
limits and sends the free rank-one source to a nonprojective object. An independent
original integer complex has that free object in every degree and zero differential.
The mapped identity class gives a nonzero native homology morphism in every degree;
its invertibility follows from the actual zero differentials. The original tensor
matrix transformations give coefficient diagrams on these morphisms and remain
noninvertible on their native homology maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorCoefficientMatrix

/-- **The independent original input has free terms and actual zero differentials.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and free $P=R$.
Define the integer complex $Z$ by $Z^n=P$, $d^{n,n+1}=0$ for all $n\in\mathbb Z$.
This original input is independent of the published exact complex with differential two.

Source: derived here. -/
def zeroComplex : CochainComplex C ℤ :=
  CochainComplex.of (fun (_ : ℤ) => P) (fun _ => 0) (fun _ => by simp)

private lemma zeroComplex_d (n : ℤ) : zeroComplex.d n (n + 1) = 0 :=
  CochainComplex.of_d (fun (_ : ℤ) => P) (fun _ => 0) n

private lemma zeroComplex_d_prev (n : ℤ) : zeroComplex.d (n - 1) n = 0 := by
  simpa only [show (n - 1) + 1 = n by omega] using zeroComplex_d (n - 1)

local notation "Φ" => tensorVectorCoefficient
local notation "ZΦ" => (Φ.mapHomologicalComplex (.up ℤ)).obj zeroComplex
local notation "a" => (coefficientA.mapHomologicalComplex (.up ℤ)).app zeroComplex
local notation "b" => (coefficientB.mapHomologicalComplex (.up ℤ)).app zeroComplex

private lemma mapped_d (n : ℤ) : ZΦ.d n (n + 1) = 0 := by
  change Φ.map (zeroComplex.d n (n + 1)) = 0
  rw [zeroComplex_d, Φ.map_zero]

private lemma mapped_d_prev (n : ℤ) : ZΦ.d (n - 1) n = 0 := by
  change Φ.map (zeroComplex.d (n - 1) n) = 0
  rw [zeroComplex_d_prev, Φ.map_zero]

private def coordinateInclusion : M ⟶ V :=
  ModuleCat.ofHom ((LinearMap.id : M₀ →ₗ[R] M₀).prod (0 : M₀ →ₗ[R] M₀))

private def coordinateProjection : V ⟶ M :=
  ModuleCat.ofHom (LinearMap.fst R M₀ M₀)

private lemma coordinate_retract : coordinateInclusion ≫ coordinateProjection = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual tensor image of the free source is not projective.**
Fix $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action and
$\Phi=V\otimes_R-$ on $C=\operatorname{ModuleCat}^{0}_R$.
The native unitor identifies $\Phi(P)$ with $V$, and the first coordinate makes
$\mathbb Z/2$ a retract of $V$. The proved nonprojectivity of that quotient yields
$\neg\operatorname{Projective}(\Phi(P))$, without a projective-image premise.

Source: derived here. -/
lemma tensor_image_not_projective : ¬ Projective (Φ.obj P) := by
  intro h
  letI := h
  let hV : Retract V (Φ.obj P) :=
    ⟨vectorUnitIso.inv, vectorUnitIso.hom, vectorUnitIso.inv_hom_id⟩
  letI : Projective V := hV.projective
  let hM : Retract M V := ⟨coordinateInclusion, coordinateProjection, coordinate_retract⟩
  letI : Projective M := hM.projective
  exact MathlibExtTest.ModFourNonprojectiveHomologyComparison.quotient_source_not_projective
    (by infer_instance)

/-- **The actual two-coordinate tensor coefficient fails finite-limit preservation.**
For $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$\Phi=V\otimes_R-$ is additive and preserves finite colimits natively.
The published exact integer complex $K^n=R,d=2$ has a nonzero projective-source
class in $\Phi K$; its actual obstruction proves $\neg\operatorname{PreservesFiniteLimits}(\Phi)$.
This uses the original exact input, distinct from the zero-differential input $Z$.

Source: derived here. -/
lemma tensor_coefficient_not_preservesFiniteLimits : ¬ PreservesFiniteLimits Φ := by
  letI : PreservesFiniteColimits Φ := by infer_instance
  exact target_projective_obstruction_not_preservesFiniteLimits
    (Φ := Φ) (K := doubleComplex) (n := 0) P (doubleComplex_exactAt 0)
    (coordinateClassZero 0) (coordinateClassZero_ne_zero 0)

/-- **Each original identity cycle gives a native single-source class in the independent input.**
Fix $R=\mathbb Z/4$, $P=R$, $Z^n=P,d=0$ and $n\in\mathbb Z$.
The actual identity cycle defines $x_n=[\mathrm{id}_P]\in H^n\operatorname{Hom}(P[0],Z)$.
Its cycle equation follows from the original constructed zero differential.

Source: derived here. -/
def identityClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n :=
  .mk (Cocycle.fromSingleMk (𝟙 P) (zero_add n) (n + 1) rfl
    (by rw [zeroComplex_d, comp_zero]))

/-- **The original mapped identity class determines a morphism into native homology.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$, let $\chi_\Phi$ be the native single comparison.
The earned morphism is $h_n=\sigma_{\Phi P,\Phi Z,n}((\chi_\Phi^{-1})^*(\Phi_*x_n))
:\Phi P\to H^n(\Phi Z)$, with $x_n=[\mathrm{id}_P]$.
The source $\Phi P$ is the actual nonprojective tensor image.

Source: derived here. -/
def mappedIdentityHomology (n : ℤ) : Φ.obj P ⟶ ZΦ.homology n :=
  singleSourceHomologyComparison (Φ.obj P) ZΦ n
    (CohomologyClass.precompAddHom
      ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
      (CohomologyClass.mapFunctorAddHom Φ (identityClass n)))

private lemma mappedIdentityHomology_formula (n : ℤ) :
    mappedIdentityHomology n = ZΦ.liftCycles (𝟙 (Φ.obj P)) (n + 1)
      ((ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl))
      (by rw [mapped_d, comp_zero]) ≫ ZΦ.homologyπ n := by
  dsimp only [mappedIdentityHomology, identityClass]
  rw [singleSourceHomologyComparison_mapped_cycle]
  simp only [Φ.map_id]

/-- **The original mapped identity morphism is an isomorphism earned from actual differentials.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$. The morphism $h_n:\Phi P\to H^n(\Phi Z)$
from the mapped identity class is invertible: both incoming and outgoing mapped
differentials are actually zero, and the native cycles/projection isomorphisms apply.
Neither functor exactness nor projectivity of $\Phi P$ is assumed.

Source: derived here. -/
lemma mappedIdentityHomology_isIso (n : ℤ) : IsIso (mappedIdentityHomology n) := by
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  have hp : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change (n - 1) + 1 = n; omega)
  letI := HomologicalComplex.isIso_iCycles (K := ZΦ) (i := n) (j := n + 1) hk (mapped_d n)
  letI := HomologicalComplex.isIso_homologyπ (K := ZΦ) (i := n - 1) (j := n) hp
    (mapped_d_prev n)
  have hl : ZΦ.liftCycles (𝟙 (Φ.obj P)) (n + 1) hk (by rw [mapped_d, comp_zero]) =
      inv (ZΦ.iCycles n) := by
    apply (cancel_mono (ZΦ.iCycles n)).1
    rw [HomologicalComplex.liftCycles_i, IsIso.inv_hom_id]
  rw [mappedIdentityHomology_formula, hl]
  infer_instance

/-- **The actual mapped identity gives a nonzero native homology morphism in every degree.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$, the original $h_n:\Phi P\to H^n(\Phi Z)$ is nonzero.
Its proved invertibility and the original nonzero coordinate $P\to V$ give the witness.

Source: derived here. -/
lemma mappedIdentityHomology_ne_zero (n : ℤ) : mappedIdentityHomology n ≠ 0 := by
  intro h
  letI := mappedIdentityHomology_isIso n
  have hi : 𝟙 (Φ.obj P) = 0 := by
    rw [← IsIso.hom_inv_id (mappedIdentityHomology n), h, zero_comp]
  have he := congrArg (fun f : Φ.obj P ⟶ Φ.obj P =>
    coordinateZero ≫ vectorUnitIso.inv ≫ f ≫ vectorUnitIso.hom) hi
  have hz : coordinateZero = 0 := by
    simpa only [Category.id_comp, Category.comp_id, Category.assoc,
      Iso.inv_hom_id, comp_zero, zero_comp] using he
  exact coordinateZero_ne_zero hz

/-- **The original $E_{12}$ tensor transformation gives the actual mapped identity diagram.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$. Let $\tau_A:\Phi\to\Phi$ be the native
coefficient of $E_{12}$ and $a=(\tau_A)_{Z}:\Phi Z\to\Phi Z$.
The computed $h_n$ satisfies $h_n;H^n(a)=(\tau_A)_P;h_n$ with its actual nonprojective source.

Source: derived here. -/
lemma coefficientA_mappedIdentity_square (n : ℤ) :
    mappedIdentityHomology n ≫ HomologicalComplex.homologyMap a n =
      coefficientA.app P ≫ mappedIdentityHomology n :=
  singleSourceHomologyComparison_mapped_natTrans Φ Φ P zeroComplex n coefficientA (identityClass n)

/-- **The original $E_{21}$ coefficient gives the second actual mapped identity diagram.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$, let $\tau_B:\Phi\to\Phi$ be the native
coefficient of $E_{21}$ and $b=(\tau_B)_{Z}$.
Then $h_n;H^n(b)=(\tau_B)_P;h_n$ for the original mapped identity morphism.

Source: derived here. -/
lemma coefficientB_mappedIdentity_square (n : ℤ) :
    mappedIdentityHomology n ≫ HomologicalComplex.homologyMap b n =
      coefficientB.app P ≫ mappedIdentityHomology n :=
  singleSourceHomologyComparison_mapped_natTrans Φ Φ P zeroComplex n coefficientB (identityClass n)

private lemma coefficientA_unit_conjugation :
    (vectorUnitIso.inv ≫ coefficientA.app P) ≫ vectorUnitIso.hom = matrixA := by
  change ((ρ_ V).inv ≫ (matrixA ▷ (𝟙_ C))) ≫ (ρ_ V).hom = matrixA
  rw [← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma coefficientB_unit_conjugation :
    (vectorUnitIso.inv ≫ coefficientB.app P) ≫ vectorUnitIso.hom = matrixB := by
  change ((ρ_ V).inv ≫ (matrixB ▷ (𝟙_ C))) ≫ (ρ_ V).hom = matrixB
  rw [← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The first original tensor coefficient component is genuinely noninvertible.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ and $\Phi=V\otimes_R-$,
$\tau_A$ is the native coefficient of $E_{12}$. The actual $(\tau_A)_P:\Phi P\to\Phi P$
is noninvertible, since native unitor conjugation gives the original noninvertible matrix.

Source: derived here. -/
lemma coefficientA_component_not_isIso : ¬ IsIso (coefficientA.app P) := by
  intro h
  letI := h
  apply matrixA_not_isIso
  rw [← coefficientA_unit_conjugation]
  infer_instance

/-- **The second original tensor coefficient component is also genuinely noninvertible.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ and $\Phi=V\otimes_R-$,
$\tau_B$ is the native coefficient of $E_{21}$. Native unitor conjugation identifies
$(\tau_B)_P$ with the original noninvertible matrix $E_{21}$, so this component is not an iso.

Source: derived here. -/
lemma coefficientB_component_not_isIso : ¬ IsIso (coefficientB.app P) := by
  intro h
  letI := h
  apply matrixB_not_isIso
  rw [← coefficientB_unit_conjugation]
  infer_instance

/-- **The first actual coefficient homology map is noninvertible in every integer degree.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$. For $a=(\tau_A)_Z$ from $E_{12}$,
$H^n(a)$ is not an isomorphism: the earned $h_n$ conjugates it to noninvertible $(\tau_A)_P$.

Source: derived here. -/
lemma coefficientA_homology_not_isIso (n : ℤ) :
    ¬ IsIso (HomologicalComplex.homologyMap a n) := by
  intro h
  letI := h
  letI := mappedIdentityHomology_isIso n
  have he : coefficientA.app P =
      (mappedIdentityHomology n ≫ HomologicalComplex.homologyMap a n) ≫
        inv (mappedIdentityHomology n) := by
    have e := congrArg (fun f => f ≫ inv (mappedIdentityHomology n))
      (coefficientA_mappedIdentity_square n)
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using e.symm
  apply coefficientA_component_not_isIso
  rw [he]
  infer_instance

/-- **The second actual coefficient homology map is noninvertible in every integer degree.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$, $n\in\mathbb Z$ and $b=(\tau_B)_Z$ from $E_{21}$,
the original diagram and invertible $h_n$ identify $H^n(b)$ with noninvertible $(\tau_B)_P$.

Source: derived here. -/
lemma coefficientB_homology_not_isIso (n : ℤ) :
    ¬ IsIso (HomologicalComplex.homologyMap b n) := by
  intro h
  letI := h
  letI := mappedIdentityHomology_isIso n
  have he : coefficientB.app P =
      (mappedIdentityHomology n ≫ HomologicalComplex.homologyMap b n) ≫
        inv (mappedIdentityHomology n) := by
    have e := congrArg (fun f => f ≫ inv (mappedIdentityHomology n))
      (coefficientB_mappedIdentity_square n)
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using e.symm
  apply coefficientB_component_not_isIso
  rw [he]
  infer_instance

private lemma matrixA_ne_zero : matrixA ≠ 0 := by
  intro h
  have he := congrArg (fun f : V ⟶ V => f ((0 : M₀), (1 : M₀))) h
  change ((1 : M₀), (0 : M₀)) = ((0 : M₀), (0 : M₀)) at he
  exact (by decide : ((1 : M₀), (0 : M₀)) ≠ ((0 : M₀), (0 : M₀))) he

private lemma matrixB_ne_zero : matrixB ≠ 0 := by
  intro h
  have he := congrArg (fun f : V ⟶ V => f ((1 : M₀), (0 : M₀))) h
  change ((0 : M₀), (1 : M₀)) = ((0 : M₀), (0 : M₀)) at he
  exact (by decide : ((0 : M₀), (1 : M₀)) ≠ ((0 : M₀), (0 : M₀))) he

/-- **The first noninvertible tensor coefficient component is actually nonzero.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ and $\Phi=V\otimes_R-$.
The native $E_{12}$ transformation $\tau_A$ has $(\tau_A)_P\ne0$, since unitor
conjugation gives $E_{12}(0,1)=(1,0)\ne0$ in the actual two-coordinate quotient module.

Source: derived here. -/
lemma coefficientA_component_ne_zero : coefficientA.app P ≠ 0 := by
  intro h
  apply matrixA_ne_zero
  rw [← coefficientA_unit_conjugation, h, comp_zero, zero_comp]

/-- **The second noninvertible tensor coefficient component is also nonzero.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ and $\Phi=V\otimes_R-$,
the native $E_{21}$ transformation $\tau_B$ satisfies $(\tau_B)_P\ne0$.
Its native unitor conjugate sends the original coordinate $(1,0)$ to $(0,1)\ne0$.

Source: derived here. -/
lemma coefficientB_component_ne_zero : coefficientB.app P ≠ 0 := by
  intro h
  apply matrixB_ne_zero
  rw [← coefficientB_unit_conjugation, h, comp_zero, zero_comp]

/-- **The first actual coefficient homology map is nonzero in every integer degree.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$, the original $a=(\tau_A)_Z$ from $E_{12}$
has $H^n(a)\ne0$. The actual mapped identity diagram and earned invertibility of
$h_n$ transfer the nonzero native component $(\tau_A)_P$.

Source: derived here. -/
lemma coefficientA_homology_ne_zero (n : ℤ) : HomologicalComplex.homologyMap a n ≠ 0 := by
  intro h
  letI := mappedIdentityHomology_isIso n
  apply coefficientA_component_ne_zero
  apply (cancel_mono (mappedIdentityHomology n)).1
  rw [← coefficientA_mappedIdentity_square, h, comp_zero, zero_comp]

/-- **The second actual coefficient homology map is also nonzero in every degree.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $\Phi=V\otimes_R-$,
$Z^n=P,d=0$ and $n\in\mathbb Z$. For $b=(\tau_B)_Z$ from $E_{21}$,
the original mapped identity diagram gives $H^n(b)\ne0$ from $(\tau_B)_P\ne0$.
This uses the earned native $h_n$, despite nonprojectivity of the actual source $\Phi P$.

Source: derived here. -/
lemma coefficientB_homology_ne_zero (n : ℤ) : HomologicalComplex.homologyMap b n ≠ 0 := by
  intro h
  letI := mappedIdentityHomology_isIso n
  apply coefficientB_component_ne_zero
  apply (cancel_mono (mappedIdentityHomology n)).1
  rw [← coefficientB_mappedIdentity_square, h, comp_zero, zero_comp]

/-- **The original identity class is itself nonzero in every integer degree.**
For $R=\mathbb Z/4$, $P=R$, the original independent $Z^n=P,d=0$ and
$n\in\mathbb Z$, one has $x_n=[\mathrm{id}_P]\ne0$ in
$H^n\operatorname{Hom}(P[0],Z)$. Its original image under the nonexact two-coordinate
tensor functor has the nonzero native homology readout $h_n$.

Source: derived here. -/
lemma identityClass_ne_zero (n : ℤ) : identityClass n ≠ 0 := by
  intro h
  apply mappedIdentityHomology_ne_zero n
  simp only [mappedIdentityHomology, h, map_zero]

end MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
