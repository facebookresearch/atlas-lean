/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.LocalPostFunctorReadoutReflection
public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDataCoefficientPreservation
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointPostFunctorReadouts
public import MathlibExtTest.CategoryTheory.Abelian.ModFourLocalPreservationFailure

/-!
# Actual nonflat and nonfull local postfunctor readout controls

The actual nonflat quotient tensor preserves the native zero target data but
fails the global finite-limit condition. Its direct identity readout is still
nonzero in every integer degree. The published native exact faithful nonfull
two-point postfunctor also satisfies the degreewise input, earned directly from
zero target data; the local readout theorem retains its original kernels.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourLocalPostFunctorControls

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourLocalCoefficientKernelImageTests
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts

private instance : U.Additive := by infer_instance
private instance : T.Additive := by infer_instance
private instance : twoPointPostFunctor.Additive := by
  constructor
  intro X Y f g
  rfl
private instance : twoPointPostFunctor.Faithful := by infer_instance

private lemma zero_source_f (n : ℤ) : (zeroComplex.sc n).f = 0 := rfl
private lemma zero_source_g (n : ℤ) : (zeroComplex.sc n).g = 0 := rfl

/-- **The actual nonflat tensor satisfies the native degreewise preservation input.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, actual nonflat $U=M^2\otimes_R-$,
free $P=R$, original unbounded $Z^n=P,d_Z=0$ and $n\in\mathbb Z$.
Then $U$ preserves the native left homology at $Z.sc(n)$, while $U$ does not
preserve finite limits globally. Native zero kernel/boundary-cokernel preservation
and the retained nonflat tensor obstruction prove these actual properties.

Source: derived here. -/
lemma nonflat_native_target_local_preservation (n : ℤ) :
    U.PreservesLeftHomologyOf (zeroComplex.sc n) ∧ ¬ PreservesFiniteLimits U :=
  ⟨ShortComplex.preservesLeftHomologyOf_zeros (zeroComplex.sc n) U
      (zero_source_f n) (zero_source_g n), tensor_coefficient_not_preservesFiniteLimits⟩

/-- **The actual nonflat direct postfunctor identity readout remains nonzero.**
For $R=\mathbb Z/4$, actual nonflat $U=(\mathbb Z/2)^2\otimes_R-$, free
$P=R$, original unbounded $Z^n=P,d_Z=0$ and $n\in\mathbb Z$, the direct
postcomposed readout for the original identity coefficient and
$[\mathrm{id}_P]$ is nonzero. The actual native identity whiskering and mapped
single normalization identify it with the retained invertible $U$-identity
homology readout. No global exactness or projectivity of $U(P)$ is assumed.

Source: derived here. -/
lemma nonflat_direct_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout ((𝟭 C) ⋙ U) ((𝟭 C) ⋙ U)
      (Functor.whiskerRight (𝟙 (𝟭 C)) U) P zeroComplex n (identityClass n) ≠ 0 := by
  have hi : Functor.whiskerRight (𝟙 (𝟭 C)) U = 𝟙 U := by
    apply NatTrans.ext
    funext X
    exact U.map_id X
  change coefficientHomologyReadout U U (Functor.whiskerRight (𝟙 (𝟭 C)) U)
    P zeroComplex n (identityClass n) ≠ 0
  rw [hi]
  change mappedIdentityHomology n ≫
    HomologicalComplex.homologyMap (((𝟙 U).mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠ 0
  simp only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, Category.comp_id]
  exact mappedIdentityHomology_ne_zero n

private lemma tensor_zero_f (n : ℤ) : (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).sc n).f = 0 := by
  change T.map (0 : P ⟶ P) = 0
  exact T.map_zero _ _

private lemma tensor_zero_g (n : ℤ) : (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).sc n).g = 0 := by
  change T.map (0 : P ⟶ P) = 0
  exact T.map_zero _ _

private instance twoPoint_target_local (n : ℤ) :
    twoPointPostFunctor.PreservesLeftHomologyOf
      (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).sc n) :=
  ShortComplex.preservesLeftHomologyOf_zeros _ twoPointPostFunctor (tensor_zero_f n) (tensor_zero_g n)

/-- **The actual nonfull two-point postfunctor preserves the target data at every integer degree.**
Fix $R=\mathbb Z/4$, actual nonflat $T=(\mathbb Z/2)\otimes_R-$, original
unbounded $Z^n=R,d_Z=0$, published native two-point $G$ and $n\in\mathbb Z$.
Then $G$ preserves the native left homology at $(TZ).sc(n)$ and $G$ is not full.
The two actual mapped differentials are zero, so native zero data earns the
degreewise condition. The retained reset proves nonfullness; no global exactness
condition is an input to this local construction.

Source: derived here. -/
lemma nonfull_native_target_local_preservation (n : ℤ) :
    twoPointPostFunctor.PreservesLeftHomologyOf
      (((T.mapHomologicalComplex (.up ℤ)).obj zeroComplex).sc n) ∧
      ¬ twoPointPostFunctor.Full :=
  ⟨inferInstance, twoPointPostFunctor_not_full⟩

/-- **The actual local nonfull postfunctor retains the nonflat projection readout kernel.**
For $R=\mathbb Z/4$, actual nonflat $U=M^2\otimes_R-$, $T=M\otimes_R-$,
projection $\pi:U\to T$, free $P=R$, original unbounded $Z^n=P,d_Z=0$,
published native faithful nonfull two-point $G$ and $n\in\mathbb Z$, the
original and direct postcomposed readout kernels agree. Native zero target data
earns the only local preservation input, and the local faithful criterion proves
this actual kernel equality without fullness or mapped-source projectivity.

Source: derived here. -/
lemma nonfull_local_projection_kernel (n : ℤ) :
    (coefficientHomologyReadout U T projectionCoefficient P zeroComplex n).ker =
      (coefficientHomologyReadout (U ⋙ twoPointPostFunctor) (T ⋙ twoPointPostFunctor)
        (Functor.whiskerRight projectionCoefficient twoPointPostFunctor) P zeroComplex n).ker :=
  localPostFunctorReadout_kernel U T projectionCoefficient twoPointPostFunctor P zeroComplex n

end MathlibExtTest.ModFourLocalPostFunctorControls
