/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyShiftCoefficientNaturality
public import MathlibExt.Algebra.Homology.HomComplex.MappedCohomologyTargetShift
public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyCoefficientHomotopy
public import MathlibExt.Algebra.Homology.HomComplex.SingleClassCoefficientComparison
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveCoefficientObstruction
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonprojectiveHomologyComparisonTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourDoubleComplexProjectiveTests
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Odd target signs in an actual nonexact mixed mod-four tensor coefficient

The coefficient is the actual R-module R×Mod2 with R=ZMod4. Tensoring is additive,
but the torsion coordinate gives a nonexactness obstruction and a nonprojective
image of the free source. The free coordinate distinguishes −1 from 1. In an
original identity-differential input, the uncorrected odd-shift primitive has
readout3, while the signed primitive has readout1. The native noninvertible free
projection coefficient retains this coordinate, and a separate degree gives a
nonzero shifted class with a nonzero ordinary homology readout.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourMixedOddShiftCoefficient

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective

/-- **The actual coefficient retains a mod-four free coordinate and a mod-two torsion coordinate.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action and $C=\operatorname{ModuleCat}^{0}_R$.
Put $W=\operatorname{ModuleCat.of}_R(R\times M)$ and $\Phi=W\otimes_R-$.
The native right unitor $u:\Phi(R)\cong W$ is the actual tensor-unit comparison.

Source: derived here. -/
abbrev W : C := ModuleCat.of R (R × M₀)

private abbrev Φ : C ⥤ C := MonoidalCategory.tensorLeft W
private def unitIso : Φ.obj P ≅ W := ρ_ W
private def torsionInclusion : M ⟶ W :=
  ModuleCat.ofHom ((0 : M₀ →ₗ[R] R).prod (LinearMap.id : M₀ →ₗ[R] M₀))
private def torsionProjection : W ⟶ M := ModuleCat.ofHom (LinearMap.snd R R M₀)
private def freeInclusion : P ⟶ W :=
  ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).prod (0 : R →ₗ[R] M₀))
private def freeProjection : W ⟶ P := ModuleCat.ofHom (LinearMap.fst R R M₀)

private lemma torsion_split : torsionInclusion ≫ torsionProjection = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma free_split : freeInclusion ≫ freeProjection = 𝟙 P := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def torsionCycle : P ⟶ Φ.obj P := p ≫ torsionInclusion ≫ unitIso.inv
private def torsionReadout : Φ.obj P ⟶ M := unitIso.hom ≫ torsionProjection
private def freeInput : P ⟶ Φ.obj P := freeInclusion ≫ unitIso.inv
private def freeReadout : Φ.obj P ⟶ P := unitIso.hom ≫ freeProjection

private lemma torsionCycle_readout : torsionCycle ≫ torsionReadout = p := by
  simp only [torsionCycle, torsionReadout, Category.assoc, Iso.inv_hom_id_assoc,
    torsion_split, Category.comp_id]

private lemma freeInput_readout : freeInput ≫ freeReadout = 𝟙 P := by
  simp only [freeInput, freeReadout, Category.assoc, Iso.inv_hom_id_assoc, free_split]

private lemma reduction_ne_zero : p ≠ 0 := by
  intro h
  have he := congrArg (fun f : P ⟶ M => f (1 : R)) h
  change p (1 : R) = (0 : M₀) at he
  have hp : p (1 : R) = (1 : M₀) := p_intCast 1
  rw [hp] at he
  exact (by decide : (1 : M₀) ≠ 0) he

private lemma reduction_two_zero : (2 : ℤ) • p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • p x = (0 : M₀)
  exact (by decide : ∀ y : M₀, (2 : ℤ) • y = 0) (p x)

private lemma mappedDouble : Φ.map double = (2 : ℤ) • 𝟙 (Φ.obj P) := by
  rw [double, Functor.map_zsmul, Φ.map_id]

private lemma torsionCycle_double : torsionCycle ≫ Φ.map double = 0 := by
  rw [mappedDouble, comp_zsmul, Category.comp_id]
  simp only [torsionCycle, ← zsmul_comp, reduction_two_zero, zero_comp]

private lemma mappedDouble_readout : Φ.map double ≫ torsionReadout = 0 := by
  rw [mappedDouble, zsmul_comp, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • torsionReadout x = (0 : M₀)
  exact (by decide : ∀ y : M₀, (2 : ℤ) • y = 0) (torsionReadout x)

private def torsionClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj doubleComplex) n :=
  .mk (Cocycle.fromSingleMk torsionCycle (zero_add n) (n + 1) rfl (by
    change torsionCycle ≫ Φ.map (doubleComplex.d n (n + 1)) = 0
    rw [doubleComplex_d, torsionCycle_double]))

private lemma torsionClass_ne_zero (n : ℤ) : torsionClass n ≠ 0 := by
  intro h
  change CohomologyClass.mk (Cocycle.fromSingleMk torsionCycle (zero_add n)
    (n + 1) rfl _) = 0 at h
  obtain ⟨g, hg⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff torsionCycle
    (zero_add n) (n + 1) rfl _ (n - 1) (by simp)).1 ((CohomologyClass.mk_eq_zero_iff _).1 h)
  change g ≫ Φ.map (doubleComplex.d (n - 1) n) = torsionCycle at hg
  rw [doubleComplex_d_prev] at hg
  have he := congrArg (fun f : P ⟶ Φ.obj P => f ≫ torsionReadout) hg
  have hz : (0 : P ⟶ M) = p := by
    simpa only [Category.assoc, mappedDouble_readout, comp_zero, torsionCycle_readout] using he
  exact reduction_ne_zero hz.symm

/-- **The actual mixed tensor coefficient fails finite-limit preservation.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, $W=R\times M$,
$\Phi=W\otimes_R-$ and free $P=R$, the torsion coordinate gives a nonzero native
class in the image of the published exact integer complex with differential two.
Thus $\Phi$ fails finite-limit preservation. The retract $M\hookrightarrow W\twoheadrightarrow M$
and native unitor also give $\neg\operatorname{Projective}(\Phi(P))$.

Source: derived here. -/
lemma mixed_coefficient_not_preservesFiniteLimits : ¬ PreservesFiniteLimits Φ := by
  letI : PreservesFiniteColimits Φ := by infer_instance
  exact target_projective_obstruction_not_preservesFiniteLimits
    (Φ := Φ) (K := doubleComplex) (n := 0) P (doubleComplex_exactAt 0)
    (torsionClass 0) (torsionClass_ne_zero 0)

/-- **The actual mixed coefficient image of the free source is not projective.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, $W=R\times M$,
$\Phi=W\otimes_R-$ and $P=R$. The native unitor identifies $\Phi(P)$ with $W$.
The torsion split coordinate and the proved nonprojectivity of $M$ imply
$\neg\operatorname{Projective}(\Phi(P))$, without a projective-image premise.

Source: derived here. -/
lemma mixed_coefficient_image_not_projective : ¬ Projective (Φ.obj P) := by
  intro h
  letI := h
  let hW : Retract W (Φ.obj P) := ⟨unitIso.inv, unitIso.hom, unitIso.inv_hom_id⟩
  letI : Projective W := hW.projective
  let hM : Retract M W := ⟨torsionInclusion, torsionProjection, torsion_split⟩
  letI : Projective M := hM.projective
  exact MathlibExtTest.ModFourNonprojectiveHomologyComparison.quotient_source_not_projective
    (by infer_instance)

/-- **An independent original identity differential supplies the signed primitive experiment.**
Let $R=\mathbb Z/4$ and $P=R$. Define integer complex $U$ with $U^n=P$,
$d^{0,1}=\mathrm{id}_P$ and all other successor differentials zero.
Its two consecutive differentials have actual zero composite. The input is distinct
from the differential-two complex used to prove nonexactness of the same coefficient.

Source: derived here. -/
def unitComplex : CochainComplex C ℤ :=
  CochainComplex.of (fun (_ : ℤ) => P)
    (fun n => if n = 0 then 𝟙 P else 0) (by
      intro n
      by_cases h : n = 0
      · subst n; simp
      · simp [h])

local notation "UΦ" => (Φ.mapHomologicalComplex (.up ℤ)).obj unitComplex

private lemma mappedUnit_zero : UΦ.d 0 1 = 𝟙 (Φ.obj P) := by
  change Φ.map (unitComplex.d 0 1) = 𝟙 (Φ.obj P)
  rw [unitComplex, CochainComplex.of_d, if_pos rfl, Φ.map_id]

private lemma mappedUnit_other (n : ℤ) (hn : n ≠ 0) : UΦ.d n (n + 1) = 0 := by
  change Φ.map (unitComplex.d n (n + 1)) = 0
  rw [unitComplex, CochainComplex.of_d, if_neg hn, Φ.map_zero]

private def primitive : Cochain ((CochainComplex.singleFunctor C 0).obj P) UΦ 0 :=
  Cochain.fromSingleMk freeInput (zero_add 0)

private def boundaryCycle : Cocycle ((CochainComplex.singleFunctor C 0).obj P) UΦ 1 :=
  Cocycle.fromSingleMk freeInput (zero_add 1) 2 rfl (by
    rw [mappedUnit_other 1 (by decide), comp_zero])

private lemma primitive_boundary : δ 0 1 primitive = (boundaryCycle : Cochain _ _ 1) := by
  change δ 0 1 (Cochain.fromSingleMk freeInput (zero_add 0)) =
    Cochain.fromSingleMk freeInput (zero_add 1)
  rw [Cochain.δ_fromSingleMk _ (zero_add 0) 1 1 (zero_add 1),
    mappedUnit_zero, Category.comp_id]

private def oddPrimitive : Cochain ((CochainComplex.singleFunctor C 0).obj P) (UΦ⟦1⟧) (-1) :=
  primitive.rightShift 1 (-1) (by omega)

private def correctedOddPrimitive :
    Cochain ((CochainComplex.singleFunctor C 0).obj P) (UΦ⟦1⟧) (-1) :=
  (1 : ℤ).negOnePow • oddPrimitive

private def shiftedReadout
    (z : Cochain ((CochainComplex.singleFunctor C 0).obj P) (UΦ⟦1⟧) 0) : P ⟶ P :=
  Cochain.fromSingleEquiv (zero_add 0) z ≫
    (UΦ.shiftFunctorObjXIso 1 0 1 rfl).hom ≫ freeReadout

private lemma shiftedReadout_neg
    (z : Cochain ((CochainComplex.singleFunctor C 0).obj P) (UΦ⟦1⟧) 0) :
    shiftedReadout (-z) = -shiftedReadout z := by
  simp only [shiftedReadout, map_neg, neg_comp]

private lemma boundary_readout :
    shiftedReadout (boundaryCycle.rightShift 1 0 rfl : Cochain _ _ 0) = 𝟙 P := by
  rw [Cocycle.rightShift_coe]
  change (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).inv ≫
    ((Cochain.fromSingleMk freeInput (zero_add 1)).rightShift 1 0 rfl).v 0 0 rfl ≫
      (UΦ.shiftFunctorObjXIso 1 0 1 rfl).hom ≫ freeReadout = 𝟙 P
  rw [Cochain.rightShift_v _ 1 0 rfl 0 0 rfl 1 (zero_add 1), Cochain.fromSingleMk_v]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, freeInput_readout]

private lemma uncorrected_differential :
    δ (-1) 0 oddPrimitive = -(boundaryCycle.rightShift 1 0 rfl : Cochain _ _ 0) := by
  have h := Cochain.δ_rightShift primitive 1 (-1) 0 (by omega) 1 rfl
  rw [primitive_boundary] at h
  simpa only [oddPrimitive, Int.negOnePow_one, Units.smul_def, neg_one_smul,
    Cocycle.rightShift_coe] using h

private lemma corrected_differential :
    δ (-1) 0 correctedOddPrimitive = (boundaryCycle.rightShift 1 0 rfl : Cochain _ _ 0) := by
  exact Cocycle.rightShift_boundary_primitive (a := 1) (m' := -1) (n' := 0)
    boundaryCycle primitive primitive_boundary (by omega) rfl

/-- **The uncorrected odd-shift incoming primitive has actual mod-four readout three.**
Fix $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$ and
original $U^n=R,d^{0,1}=1$, all other differentials zero. Let $P=R$,
$j_R(r)=(r,0)$, $u:\Phi P\cong W$, and $b$ the degree-zero native single cochain
of $j_R;u^{-1}:P\to\Phi(U)^0$. After target shift one,
$\delta_{-1,0}(b.\operatorname{rightShift})$ has free-coordinate readout $3$ at $1\in R$.
The readout uses the native target-term comparison and tensor unitor.

Source: derived here. -/
lemma odd_unscaled_primitive_readout_three :
    (shiftedReadout (δ (-1) 0 oddPrimitive)) (1 : R) = (3 : R) := by
  rw [uncorrected_differential, shiftedReadout_neg, boundary_readout]
  change -(1 : R) = (3 : R)
  decide

/-- **The signed odd-shift primitive has actual mod-four readout one.**
Fix $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$, $P=R$,
$U^n=R,d^{0,1}=1$ and all other differentials zero. For $j_R(r)=(r,0)$ and native
$u:\Phi P\cong W$, let $b$ be the degree-zero single cochain of $j_R;u^{-1}$.
Multiply its actual right shift
by the actual unit $\epsilon_1=-1$. Then its differential has free-coordinate readout
$1$ at $1\in R$, agreeing with the original right-shifted boundary.

Source: derived here. -/
lemma odd_corrected_primitive_readout_one :
    (shiftedReadout (δ (-1) 0 correctedOddPrimitive)) (1 : R) = (1 : R) := by
  rw [corrected_differential, boundary_readout]
  rfl

/-- **The two actual primitive differentials are unequal over mod four.**
Fix $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$ and the
original $U^n=R,d^{0,1}=1$ and all other differentials zero. Put $P=R$,
$j_R(r)=(r,0)$, $u:\Phi P\cong W$, and let $b$ be the degree-zero single cochain
of $j_R;u^{-1}$. Its odd right shift and signed correction have differential
free-coordinate readouts $3$ and $1$, respectively.
Thus omitting the sign changes the actual cochain, even though the corrected value is a boundary.

Source: derived here. -/
lemma odd_primitive_differentials_ne :
    δ (-1) 0 oddPrimitive ≠ δ (-1) 0 correctedOddPrimitive := by
  intro h
  have he := congrArg (fun z => shiftedReadout z (1 : R)) h
  rw [odd_unscaled_primitive_readout_three, odd_corrected_primitive_readout_one] at he
  exact (by decide : (3 : R) ≠ 1) he

private def freeIdempotent : W ⟶ W :=
  ModuleCat.ofHom ((LinearMap.fst R R M₀).prod (0 : (R × M₀) →ₗ[R] M₀))

/-- **The same nonexact mixed coefficient has a genuine noninvertible free-projection
transformation.**
Let $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$ with reduction action and
$\Phi=W\otimes_R-$. The original projection $e(r,m)=(r,0)$ gives the native
coefficient $\tau_e:\Phi\to\Phi$ by tensoring. It retains the free coordinate
that distinguishes the two odd-shift readouts.

Source: derived here. -/
def freeCoefficient : Φ ⟶ Φ := (tensoringLeft C).map freeIdempotent

private lemma freeIdempotent_ne_zero : freeIdempotent ≠ 0 := by
  intro h
  have he := congrArg (fun f : W ⟶ W => f ((1 : R), (0 : M₀))) h
  change ((1 : R), (0 : M₀)) = ((0 : R), (0 : M₀)) at he
  exact (by decide : ((1 : R), (0 : M₀)) ≠ ((0 : R), (0 : M₀))) he

private lemma freeIdempotent_not_isIso : ¬ IsIso freeIdempotent := by
  intro h
  letI := h
  have he : freeIdempotent ((0 : R), (1 : M₀)) = freeIdempotent ((0 : R), (0 : M₀)) := rfl
  have hi : Function.Injective freeIdempotent := (ModuleCat.mono_iff_injective _).1 inferInstance
  exact (by decide : ((0 : R), (1 : M₀)) ≠ ((0 : R), (0 : M₀))) (hi he)

private lemma freeCoefficient_unit :
    (unitIso.inv ≫ freeCoefficient.app P) ≫ unitIso.hom = freeIdempotent := by
  change ((ρ_ W).inv ≫ (freeIdempotent ▷ (𝟙_ C))) ≫ (ρ_ W).hom = freeIdempotent
  rw [← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual free-projection coefficient component is nonzero.**
For $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, $\Phi=W\otimes_R-$ and $P=R$,
the native free-projection transformation has $(\tau_e)_P\ne0$.
Its unitor conjugate fixes $(1,0)$ in the actual mixed coefficient object.

Source: derived here. -/
lemma freeCoefficient_component_ne_zero : freeCoefficient.app P ≠ 0 := by
  intro h
  apply freeIdempotent_ne_zero
  rw [← freeCoefficient_unit, h, comp_zero, zero_comp]

/-- **The actual free-projection coefficient is noninvertible.**
Fix $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, $\Phi=W\otimes_R-$ and $P=R$.
The native $(\tau_e)_P$ is not an isomorphism: its unitor conjugate kills the nonzero
second coordinate while fixing the free coordinate.

Source: derived here. -/
lemma freeCoefficient_component_not_isIso : ¬ IsIso (freeCoefficient.app P) := by
  intro h
  letI := h
  apply freeIdempotent_not_isIso
  rw [← freeCoefficient_unit]
  infer_instance

private lemma freeInput_ne_zero : freeInput ≠ 0 := by
  intro h
  have he := congrArg (fun f : P ⟶ Φ.obj P => (f ≫ freeReadout) (1 : R)) h
  rw [freeInput_readout] at he
  change (1 : R) = 0 at he
  exact (by decide : (1 : R) ≠ 0) he

/-- **A separate actual degree gives a nonzero free-coordinate class for the nonexact coefficient.**
For $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, $\Phi=W\otimes_R-$ and the original
identity-differential input $U$, its mapped incoming and outgoing differentials at
integer degree two are zero. The native free-coordinate cycle gives
$y=[j_R;u^{-1}]\in H^2\operatorname{Hom}(R[0],\Phi U)$, with its original tensor unitor.

Source: derived here. -/
def freeCycleClass :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) UΦ 2 :=
  .mk (Cocycle.fromSingleMk freeInput (zero_add 2) 3 rfl (by
    rw [mappedUnit_other 2 (by decide), comp_zero]))

/-- **The actual free-coordinate class is nonzero in its original degree.**
Fix $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$ and the
identity-differential input $U$. The native degree-two $y=[j_R;u^{-1}]$ is nonzero
because its incoming differential is zero and its original coordinate map is nonzero.

Source: derived here. -/
lemma freeCycleClass_ne_zero : freeCycleClass ≠ 0 := by
  apply (fromSingleClass_eq_zero_iff_of_zero_incoming freeInput
    (by rw [mappedUnit_other 2 (by decide), comp_zero])
    (by simpa using mappedUnit_other 1 (by decide))).not.2
  exact freeInput_ne_zero

/-- **The native odd target shift retains the nonzero free-coordinate class.**
For $R=\mathbb Z/4$, mixed $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$ and $U$,
the degree-two free-coordinate $y$ has a nonzero native right shift
$S_1y\in H^1\operatorname{Hom}(R[0],(\Phi U)[1])$.
The actual signed-boundary inverse law proves nonvanishing.

Source: derived here. -/
lemma oddShift_freeCycleClass_ne_zero :
    CohomologyClass.rightShiftAddHom 1 1 rfl freeCycleClass ≠ 0 := by
  intro h
  have he := congrArg (CohomologyClass.rightUnshiftAddHom (n := 2) (a := 1) (n' := 1) rfl) h
  rw [CohomologyClass.rightUnshift_rightShift, map_zero] at he
  exact freeCycleClass_ne_zero he

/-- **The nonzero odd-shifted class has a nonzero actual ordinary homology readout.**
For $R=\mathbb Z/4$, $P=R$, mixed nonexact $\Phi=(R\times\mathbb Z/2)\otimes_R-$ and $U$,
$S_1y\in H^1\operatorname{Hom}(P[0],(\Phi U)[1])$ is the original nonzero shifted class.
Its actual $\sigma$ readout is nonzero in $\operatorname{Hom}(P,H^1((\Phi U)[1]))$.
The source $P$ is genuinely projective; the distinct image $\Phi(P)$ is not assumed projective.

Source: derived here. -/
lemma oddShift_freeCycleClass_homology_ne_zero :
    singleSourceHomologyComparison P (UΦ⟦1⟧) 1
      (CohomologyClass.rightShiftAddHom 1 1 rfl freeCycleClass) ≠ 0 := by
  intro h
  rw [singleSourceHomologyComparison_eq_projectiveReader] at h
  apply oddShift_freeCycleClass_ne_zero
  apply (projectiveHomologyReader P (UΦ⟦1⟧) 1).injective
  simpa only [map_zero] using h

private def originalIdentityClassTwo :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) unitComplex 2 :=
  .mk (Cocycle.fromSingleMk (𝟙 P) (zero_add 2) 3 rfl (by
    rw [unitComplex, CochainComplex.of_d, if_neg (by decide : (2 : ℤ) ≠ 0), comp_zero]))

/-- **The nonzero shifted free class has the original native homology-shift readout.**
Fix $R=\mathbb Z/4$, mixed $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$,
$P=R$, identity-differential input $U$ and its actual degree-two free class $y$.
For native $s:H^1((\Phi U)[1])\cong H^2(\Phi U)$,
$\sigma_{P,(\Phi U)[1],1}(S_1 y);s=\sigma_{P,\Phi U,2}(y)$.
This uses the actual signed quotient shift and the original native homology comparison.

Source: derived here. -/
lemma oddShift_freeCycleClass_homology_characteristic :
    singleSourceHomologyComparison P (UΦ⟦1⟧) 1
        (CohomologyClass.rightShiftAddHom 1 1 rfl freeCycleClass) ≫
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso 1 1 2 (by omega)).hom.app UΦ =
      singleSourceHomologyComparison P UΦ 2 freeCycleClass :=
  singleSourceHomologyComparison_rightShift P UΦ 1 1 freeCycleClass

/-- **The same actual nonexact and noninvertible coefficient satisfies the signed target diagram.**
For $R=\mathbb Z/4$, $W=R\times\mathbb Z/2$, nonexact $\Phi=W\otimes_R-$,
$P=R$ and original identity-differential $U$, take $x=[\mathrm{id}_P]$ in degree two.
Let $y=(\chi_\Phi^{-1})^*(\Phi_*S_1x)$, with native single comparison $\chi_\Phi$,
shift commutation $c_\Phi$ and homology shift $s_\Phi$.
Then $\sigma_{\Phi P,\Phi(U[1]),1}(y);H^1(c_\Phi);s_\Phi;H^2((\tau_e)_U)
=(\tau_e)_P;\sigma_{\Phi P,\Phi(U[1]),1}(y);H^1(c_\Phi);s_\Phi$.
The nonprojective image and genuine noninvertible free-projection coefficient are retained.

Source: derived here. -/
lemma mixed_oddShift_actual_coefficient_diagram :
    singleSourceHomologyComparison (Φ.obj P)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj (unitComplex⟦1⟧)) 1
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Φ
            (CohomologyClass.rightShiftAddHom 1 1 rfl originalIdentityClassTwo))) ≫
        HomologicalComplex.homologyMap
          (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app unitComplex) 1 ≫
        ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso 1 1 2 (by omega)).hom.app UΦ ≫
        HomologicalComplex.homologyMap ((freeCoefficient.mapHomologicalComplex (.up ℤ)).app
          unitComplex) 2 =
      freeCoefficient.app P ≫
        singleSourceHomologyComparison (Φ.obj P)
          ((Φ.mapHomologicalComplex (.up ℤ)).obj (unitComplex⟦1⟧)) 1
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ
              (CohomologyClass.rightShiftAddHom 1 1 rfl originalIdentityClassTwo))) ≫
          HomologicalComplex.homologyMap
            (((Φ.mapHomologicalComplex (.up ℤ)).commShiftIso 1).hom.app unitComplex) 1 ≫
          ((HomologicalComplex.homologyFunctor C (.up ℤ) 0).shiftIso 1 1 2 (by omega)).hom.app UΦ :=
  singleSourceHomologyComparison_shifted_mapped_natTrans Φ Φ unitComplex 1 1 P
    freeCoefficient originalIdentityClassTwo

end MathlibExtTest.ModFourMixedOddShiftCoefficient
