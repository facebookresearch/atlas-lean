/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologySequences
public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDataCoefficientPreservation
public import MathlibExtTest.CategoryTheory.Abelian.ModFourLocalCoefficientKernelImageTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonsplitTensorAllSources

/-!
# Actual nonsplit tensor coefficient homology sequence under local preservation

The original Mod Four short exact sequence gives actual tensor coefficient
transformations. At the free rank-one module the native right unitors identify
their component sequence with that original nonsplit sequence. The native local
zero homology charts therefore earn the short exact sequence of coefficient
homology maps, despite the nonflat tensor coefficient and without a mapped
sequence outcome as an assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory

namespace MathlibExtTest.ModFourLocalTensorCoefficientSequence

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonsplitEpicTensorKernel
open MathlibExtTest.ModFourLocalCoefficientKernelImageTests

private instance : T.Additive := by infer_instance
private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : localZeroData.IsPreservedBy T :=
  ShortComplex.zeroData_isPreservedBy localZeroShortComplex T rfl rfl
private instance : localZeroData.IsPreservedBy unitTensorCoefficient :=
  ShortComplex.zeroData_isPreservedBy localZeroShortComplex unitTensorCoefficient rfl rfl

/-- **The actual original inclusion gives the native tensor coefficient transformation.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, original
$i:M\to P$ with $i(1)=2$, native nonflat $T=M\otimes_R-$ and
$A=P\otimes_R-$. The actual natural transformation $\iota_T:T\to A$
has component $i\otimes\mathrm{id}_X$ at each original $X$.
It is the native tensoring functor applied to the retained original inclusion.

Source: derived here. -/
def nativeTensorInclusion : T ⟶ unitTensorCoefficient := (tensoringLeft C).map i

private lemma tensor_coefficient_zero : nativeTensorInclusion ≫ quotientTensorCoefficient = 0 := by
  change (tensoringLeft C).map i ≫ (tensoringLeft C).map p = 0
  rw [← Functor.map_comp, i_p, Functor.map_zero]

/-- **The actual original short exact sequence gives a native coefficient short complex.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, original
$S=(M\xrightarrow{i}P\xrightarrow{p}M)$ with $i(1)=2$ and reduction $p$,
use native $T=M\otimes_R-$, $A=P\otimes_R-$, actual
$\iota_T=i\otimes-$ and $\pi_T=p\otimes-$.
The native coefficient short complex is $(T\xrightarrow{\iota_T}A\xrightarrow{\pi_T}T)$;
its actual zero composite is mapped from $i;p=0$, without a coefficient exactness premise.

Source: derived here. -/
def tensorCoefficientSequence : ShortComplex (C ⥤ C) :=
  ShortComplex.mk nativeTensorInclusion quotientTensorCoefficient (by exact tensor_coefficient_zero)

/-- **The actual free-unit component sequence is the retained original nonsplit short exact sequence.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, native coefficient
sequence $(T\xrightarrow{i\otimes-}A\xrightarrow{p\otimes-}T)$.
Evaluation at $P$ is short exact. Native right unitors identify it with the
retained original $S=(M\xrightarrow{i}R\xrightarrow{p}M)$, which has
$i(1)=2$, reduction $p$ and earned short exactness. No flatness of $T$ or
expected component exactness is supplied.

Source: derived here. -/
lemma tensorCoefficientSequence_component_shortExact :
    (tensorCoefficientSequence.map ((evaluation C C).obj P)).ShortExact := by
  let e : tensorCoefficientSequence.map ((evaluation C C).obj P) ≅
      MathlibExtTest.ModFourAllPositiveExt.S := ShortComplex.isoMk coefficientUnitIso (ρ_ P)
        coefficientUnitIso (by
          change (ρ_ M).hom ≫ i = (i ▷ (𝟙_ C)) ≫ (ρ_ P).hom
          exact (MonoidalCategory.rightUnitor_naturality i).symm) (by
          change (ρ_ P).hom ≫ p = (p ▷ (𝟙_ C)) ≫ (ρ_ M).hom
          exact (MonoidalCategory.rightUnitor_naturality p).symm)
  exact (ShortComplex.shortExact_iff_of_iso e).2 hS

/-- **The actual locally preserved coefficient homology sequence is short exact.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, native nonflat
$T=M\otimes_R-$, unit tensor $A=P\otimes_R-$, actual $i\otimes-$ and
$p\otimes-$, and native $S_0=(P\xrightarrow{0}P\xrightarrow{0}P)$ with
its native zero left homology data, the sequence
$H(S_0T)\xrightarrow{H(S_0(i\otimes-))}H(S_0A)
\xrightarrow{H(S_0(p\otimes-))}H(S_0T)$ is short exact.
The actual free-unit component sequence and the proved local three-chart
criterion earn the result, without globally exact tensor functors or a mapped
short-exactness premise.

Source: derived here. -/
lemma tensorCoefficientSequence_local_homology_shortExact :
    (ShortComplex.mk
      (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans nativeTensorInclusion))
      (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient))
      (ShortComplex.preservedCoefficientHomology_sequence_relation localZeroData T
        unitTensorCoefficient T nativeTensorInclusion quotientTensorCoefficient (by exact tensor_coefficient_zero))).ShortExact := by
  apply (ShortComplex.preservedCoefficientHomology_sequence_shortExact_iff localZeroData T
    unitTensorCoefficient T nativeTensorInclusion quotientTensorCoefficient tensor_coefficient_zero).2
  change (tensorCoefficientSequence.map ((evaluation C C).obj P)).ShortExact
  exact tensorCoefficientSequence_component_shortExact

private lemma tensor_inclusion_component_ne_zero : nativeTensorInclusion.app P ≠ 0 := by
  intro hz
  have hc := MonoidalCategory.rightUnitor_naturality i
  change nativeTensorInclusion.app P ≫ (ρ_ P).hom = coefficientUnitIso.hom ≫ i at hc
  rw [hz, zero_comp] at hc
  have hi : i = 0 := by
    apply (cancel_epi coefficientUnitIso.hom).1
    simpa only [comp_zero] using hc.symm
  have h1 := congrArg (fun f : M ⟶ P => f (1 : M₀)) hi
  rw [i_one] at h1
  exact (by decide : (2 : R) ≠ 0) h1

private lemma tensor_projection_component_ne_zero : quotientTensorCoefficient.app P ≠ 0 := by
  intro hz
  have hc := MonoidalCategory.rightUnitor_naturality p
  change quotientTensorCoefficient.app P ≫ coefficientUnitIso.hom = (ρ_ P).hom ≫ p at hc
  rw [hz, zero_comp] at hc
  have hp : p = 0 := by
    apply (cancel_epi (ρ_ P).hom).1
    simpa only [comp_zero] using hc.symm
  have h1 := congrArg (fun f : P ⟶ M => f (1 : R)) hp
  rw [p_intCast 1] at h1
  exact (by decide : (1 : M₀) ≠ 0) h1

/-- **Both actual native local coefficient homology maps are nonzero.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, native
$T=M\otimes_R-$ and $A=P\otimes_R-$, actual $i\otimes-$ and $p\otimes-$,
and native zero base $S_0$ with its selected zero data. Both actual homology
maps are nonzero. The native local coefficient zero criteria read their original
free-unit components; the right unitors reduce nonvanishing to $i(1)=2\ne0$
and $p(1)=1\ne0$. No homology nonvanishing outcome is assumed.

Source: derived here. -/
lemma tensorCoefficientSequence_local_maps_ne_zero :
    ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans nativeTensorInclusion) ≠ 0 ∧
      ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hz
    exact tensor_inclusion_component_ne_zero
      ((ShortComplex.preservedCoefficientHomology_zero_iff localZeroData T
        unitTensorCoefficient nativeTensorInclusion).1 hz)
  · intro hz
    exact tensor_projection_component_ne_zero
      ((ShortComplex.preservedCoefficientHomology_zero_iff localZeroData unitTensorCoefficient
        T quotientTensorCoefficient).1 hz)

/-- **The actual native local coefficient homology sequence is nonsplit.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, native
$T=M\otimes_R-$ and $A=P\otimes_R-$, actual $i\otimes-$ and $p\otimes-$,
and native zero base $S_0$ with its zero data. The actual homology projection
$H(S_0(p\otimes-))$ has no section. Its earned native homology charts would
turn a section into one of $(p\otimes-)_P$, contradicting the retained actual
nonsplit quotient-tensor component. No nonsplitting outcome is an input premise.

Source: derived here. -/
lemma tensorCoefficientSequence_local_projection_no_section :
    ¬ ∃ u : (localZeroShortComplex.map T).homology ⟶
        (localZeroShortComplex.map unitTensorCoefficient).homology,
      u ≫ ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient) =
        𝟙 ((localZeroShortComplex.map T).homology) := by
  rintro ⟨u, hu⟩
  apply quotient_tensor_component_no_section
  refine ⟨((localZeroData.map T).homologyIso.inv ≫ u) ≫
    (localZeroData.map unitTensorCoefficient).homologyIso.hom, ?_⟩
  have hp := ShortComplex.preservedCoefficientHomology_comm localZeroData
    unitTensorCoefficient T quotientTensorCoefficient
  calc
    (((localZeroData.map T).homologyIso.inv ≫ u) ≫
        (localZeroData.map unitTensorCoefficient).homologyIso.hom) ≫
        quotientTensorCoefficient.app P =
        ((localZeroData.map T).homologyIso.inv ≫ u) ≫
          ((localZeroData.map unitTensorCoefficient).homologyIso.hom ≫
            quotientTensorCoefficient.app P) := Category.assoc _ _ _
    _ = ((localZeroData.map T).homologyIso.inv ≫ u) ≫
        (ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient) ≫
          (localZeroData.map T).homologyIso.hom) := by rw [← hp]
    _ = (localZeroData.map T).homologyIso.inv ≫
        (u ≫ ShortComplex.homologyMap (localZeroShortComplex.mapNatTrans quotientTensorCoefficient)) ≫
        (localZeroData.map T).homologyIso.hom := by simp only [Category.assoc]
    _ = 𝟙 (T.obj P) := by rw [hu, Category.id_comp, Iso.inv_hom_id]

end MathlibExtTest.ModFourLocalTensorCoefficientSequence
