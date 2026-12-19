/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.DualNumberNativeUnitNonsplittingTests
public import MathlibExt.CategoryTheory.Abelian.Ext.NativeBoundaryModelRepresentatives
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A genuine native coinduced injective-middle dual-number extension

The native restriction/coextension adjunction pulls the actual chosen target
injective presentation back to an original injective presentation. Its embedding
is the native unit followed by coextension of the target chosen embedding.
The original nonsplit unit prevents an embedding retraction; the actual cokernel
sequence therefore has a nonzero native extension class with an earned injective
middle object. Native scalar restriction kills that class, without an expected
Ext isomorphism or invented injectivity instance.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberCoinducedInjectiveMiddleTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberFaithfulNativeExtClassLoss
open MathlibExtTest.DualNumberNativeUnitNonsplittingTests
open CategoryTheory.Abelian

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : Projective P := by infer_instance

/-- **The target presentation is the actual native injective-under presentation of the restricted
simple module.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, original quotient module $M=k$, and native
scalar restriction $F:C\to\operatorname{ModuleCat}^{0}(k)$.
The actual target injective presentation uses $I=\mathrm{Injective.under}(FM)$
and $i=\mathrm{Injective.\iota}_{FM}:FM\to I$. Native enough-injectives and its
chosen presentation supply injectivity and monicity; no result is assumed.

Source: derived here. -/
def targetChosenInjectivePresentation : InjectivePresentation (scalarRestriction.obj M) where
  J := Injective.under (scalarRestriction.obj M)
  f := Injective.ι (scalarRestriction.obj M)

/-- **The original coinduced presentation is earned by the actual native adjunction.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native scalar restriction
$F$, coextension $G$ and their actual adjunction $F\dashv G$.
Apply the native injective-presentation constructor to the actual target
$i:FM\to I=\mathrm{Injective.under}(FM)$.
It gives original $j:M\to G(I)$ with injective middle $G(I)$ and monic $j$.
Preservation and reflection of monomorphisms come from actual exact faithful $F$;
no mapped injectivity or expected original presentation is assumed.

Source: derived here. -/
def originalCoinducedInjectivePresentation : InjectivePresentation M :=
  nativeRestrictionCoextensionAdjunction.injectivePresentationOfMap M
    targetChosenInjectivePresentation

/-- **The actual original embedding is the native unit followed by the mapped target embedding.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native $F\dashv G$,
actual target $i:FM\to I=\mathrm{Injective.under}(FM)$ and its original
coinduced embedding $j:M\to G(I)$.
One has $j=\eta_M;G(i)$. This is the native adjunction Hom characteristic applied
to the original target chosen embedding, not an expected unit compatibility.

Source: derived here. -/
lemma original_coinduced_embedding_unit_characteristic :
    originalCoinducedInjectivePresentation.f = nativeRestrictionCoextensionAdjunction.unit.app M ≫
      nativeCoextensionReturn.map (Injective.ι (scalarRestriction.obj M)) := by
  change nativeRestrictionCoextensionAdjunction.homEquiv M
    (Injective.under (scalarRestriction.obj M))
    (Injective.ι (scalarRestriction.obj M)) = _
  exact nativeRestrictionCoextensionAdjunction.homEquiv_unit _

/-- **The actual coinduced injective embedding has no original retraction.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native $F\dashv G$,
actual target chosen embedding $i:FM\to I$ and original $j=\eta_M;G(i):M\to G(I)$.
There is no $r:G(I)\to M$ with $j;r=\mathrm{id}_M$.
Such a retraction would give $G(i);r:G(FM)\to M$ retracting the native unit,
contradicting the earned unit obstruction from the genuine lost original class.
No nonsplitting outcome or injectivity of the original simple module is assumed.

Source: derived here. -/
lemma original_coinduced_embedding_no_retraction :
    ¬ ∃ r : originalCoinducedInjectivePresentation.J ⟶ M,
      originalCoinducedInjectivePresentation.f ≫ r = 𝟙 M := by
  rintro ⟨r, hr⟩
  apply native_unit_no_retraction
  refine ⟨nativeCoextensionReturn.map (Injective.ι (scalarRestriction.obj M)) ≫ r, ?_⟩
  rw [← Category.assoc, ← original_coinduced_embedding_unit_characteristic, hr]

/-- **The actual original injective-middle cokernel sequence is short exact.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$ and the earned native
coinduced injective presentation $j:M\to J=G(\mathrm{Injective.under}(FM))$.
The actual native sequence $T=(M\to^jJ\to\operatorname{coker}(j))$ is short exact.
Its monomorphism is part of the actual native injective presentation, and its
projection and exactness are the native cokernel sequence; no desired exactness
or injectivity premise is supplied.

Source: derived here. -/
lemma original_coinduced_sequence_shortExact :
    (ShortComplex.cokernelSequence originalCoinducedInjectivePresentation.f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (by infer_instance) (by infer_instance)

/-- **The actual earned injective-middle extension class is nonzero.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, original native coinduced
injective embedding $j:M\to J$ and its actual short exact cokernel sequence $T$.
The native class $[T]\in\operatorname{Ext}^{1,\{0\}}_R(\operatorname{coker}(j),M)$
is nonzero. The existing original retraction criterion would otherwise give a
retraction of $j$, contradicting the earned native unit obstruction.
The original injective middle is constructed, not supplied as a premise.

Source: derived here. -/
lemma original_coinduced_extClass_ne_zero :
    (original_coinduced_sequence_shortExact.extClass :
      Ext.{0} (cokernel originalCoinducedInjectivePresentation.f) M 1) ≠ 0 := by
  intro hz
  exact original_coinduced_embedding_no_retraction
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
      original_coinduced_sequence_shortExact).1 hz)

/-- **Actual exact faithful scalar restriction kills the earned injective-middle class.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, earned native coinduced
injective $j:M\to J$ and actual short exact $T=(M\to J\to Q=\operatorname{coker}(j))$.
The nonzero original $[T]$ has zero image under native scalar restriction $F$.
The actual restricted $FQ$ is a vector space over $k$; its native basis earns
projectivity, so native positive Ext vanishing gives $F_*[T]=0$.
No projectivity of $FQ$, mapped injectivity of $J$, expected Ext group or
coefficient-vanishing result is assumed.

Source: derived here. -/
lemma original_coinduced_extClass_scalarRestriction_zero :
    (original_coinduced_sequence_shortExact.extClass.mapExactFunctor scalarRestriction :
      Ext.{0} (scalarRestriction.obj (cokernel originalCoinducedInjectivePresentation.f))
        (scalarRestriction.obj M) 1) = 0 := by
  letI : Projective (scalarRestriction.obj (cokernel originalCoinducedInjectivePresentation.f)) :=
    ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k
      (scalarRestriction.obj (cokernel originalCoinducedInjectivePresentation.f)))
  exact Ext.eq_zero_of_projective _

/-- **The original projective and earned coinduced injective models represent the same nonzero
class.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$ and original
$S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
Let $j:M\to J$ be the actual native coinduced injective presentation and
$T=(M\to^jJ\to Q=\operatorname{coker}(j))$ its actual short exact sequence.
There are actual $f:M\to M$ and $g:M\to Q$ with
$[S];\operatorname{mk}_0(f)=[S]=\operatorname{mk}_0(g);[T]$.
Both corresponding native scalar-restriction boundary readouts are zero.
Original native projectivity of $P$ and earned injectivity of $J$ supply the two
representatives through native Ext exactness; the actual original lost class
supplies the mapped zeros. No expected representative or mapped model property
is an assumption.

Source: derived here. -/
lemma original_class_projective_coinduced_two_model_readouts :
    ∃ f : M ⟶ M, ∃ g : M ⟶ cokernel originalCoinducedInjectivePresentation.f,
      originalSequence_shortExact.extClass.comp (Ext.mk₀ f) (add_zero 1) =
        (originalSequence_shortExact.extClass : Ext.{0} M M 1) ∧
      (Ext.mk₀ g).comp original_coinduced_sequence_shortExact.extClass (zero_add 1) =
        (originalSequence_shortExact.extClass : Ext.{0} M M 1) ∧
      (originalSequence_shortExact.map_of_exact scalarRestriction).extClass.comp
        (Ext.mk₀ (scalarRestriction.map f)) (add_zero 1) = 0 ∧
      (Ext.mk₀ (scalarRestriction.map g)).comp
        (original_coinduced_sequence_shortExact.map_of_exact scalarRestriction).extClass
          (zero_add 1) = 0 := by
  haveI : Injective (ShortComplex.cokernelSequence originalCoinducedInjectivePresentation.f).X₂ :=
    originalCoinducedInjectivePresentation.injective
  obtain ⟨f, g, hf, hg, hFf, hFg⟩ :=
    ShortComplex.ShortExact.exists_native_boundary_model_representatives_with_coefficient
      originalSequence_shortExact original_coinduced_sequence_shortExact scalarRestriction
      (originalSequence_shortExact.extClass : Ext.{0} M M 1)
  exact ⟨f, g, hf, hg, hFf.symm.trans scalarRestriction_extClass_zero,
    hFg.symm.trans scalarRestriction_extClass_zero⟩

end MathlibExtTest.DualNumberCoinducedInjectiveMiddleTests
