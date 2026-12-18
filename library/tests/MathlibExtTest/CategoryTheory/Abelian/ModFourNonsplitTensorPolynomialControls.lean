/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonsplitTensorAllSources
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonflatReadoutKernelImages
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicPolynomialDescent

/-!
# Genuine integer polynomial controls for the nonsplit quotient tensor source

The native quotient tensor has twice the identity equal to zero, so every actual
quotient-coefficient readout is killed by integer two and fixed by integer three.
The free-source identity readout is nonzero, despite the nonprojective tensor
image and proved nonsplit source component. Thus the finite polynomials $2t$ and
$3t$ respectively kill and retain a genuine original identity input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonsplitTensorPolynomialControls

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonsplitEpicTensorKernel
open MathlibExtTest.ModFourNonsplitTensorAllSources
open MathlibExtTest.ModFourNonflatReadoutKernelImages

private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

private lemma tensor_identity_add_self_zero : (𝟙 T) + (𝟙 T) = 0 := by
  have hM : (𝟙 M) + (𝟙 M) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x + x = 0
    exact (by decide : ∀ x : M₀, x + x = 0) x
  have h := congrArg (fun f : M ⟶ M => (tensoringLeft C).map f) hM
  simpa only [Functor.map_add, Functor.map_id, Functor.map_zero] using h

private lemma tensor_homology_identity_add_self_zero (K : CochainComplex C ℤ) (n : ℤ) :
    (𝟙 (((T.mapHomologicalComplex (.up ℤ)).obj K).homology n)) + (𝟙 _) = 0 := by
  have hK : (𝟙 ((T.mapHomologicalComplex (.up ℤ)).obj K)) + (𝟙 _) = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    change (𝟙 (T.obj (K.X i))) + (𝟙 _) = 0
    exact congrArg (fun θ : T ⟶ T => θ.app (K.X i)) tensor_identity_add_self_zero
  have h := congrArg (fun f : (T.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (T.mapHomologicalComplex (.up ℤ)).obj K =>
      (HomologicalComplex.homologyFunctor C (.up ℤ) n).map f) hK
  simpa only [Functor.map_add, Functor.map_id, Functor.map_zero] using h

private lemma identity_arrow_singleton_polynomial (Φ Ψ : C ⥤ C)
    [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ) (X : C) (K : CochainComplex C ℤ)
    (n : ℤ) (z : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n) :
    coefficientArrowPolynomialReadout Φ Ψ τ X K n (End.of (𝟙 (Arrow.mk τ))) {1}
        (fun _ => z) x = z • coefficientHomologyReadout Φ Ψ τ X K n x := by
  change coefficientHomologyReadout Φ Ψ τ X K n x ≫
      (∑ i ∈ ({1} : Finset ℕ), z • ((End.of (HomologicalComplex.homologyMap
        (((𝟙 Ψ).mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = _
  rw [Finset.sum_singleton]
  simp only [pow_one, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id, comp_zsmul, Category.comp_id]

/-- **Integer two kills every actual nonsplit quotient-tensor coefficient readout.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$ and $\alpha=p\otimes-$, arbitrary original $X$, integer
complex $K$, $n\in\mathbb Z$ and original class $x$.
Then $2\,r_{\alpha,X,K,n}(x)=0$. The actual native $\mathrm{id}_T+\mathrm{id}_T=0$
gives the same identity equation on mapped homology, so composition kills twice
the readout without flatness or projectivity.

Source: derived here. -/
lemma quotient_tensor_readout_two_zero (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n) :
    (2 : ℤ) • coefficientHomologyReadout unitTensorCoefficient T
      quotientTensorCoefficient X K n x = 0 := by
  rw [two_zsmul]
  calc
    coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient X K n x +
        coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient X K n x =
        coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient X K n x ≫
          ((𝟙 (((T.mapHomologicalComplex (.up ℤ)).obj K).homology n)) + (𝟙 _)) := by
      rw [comp_add, Category.comp_id]
    _ = 0 := by rw [tensor_homology_identity_add_self_zero, comp_zero]

/-- **Integer three fixes every actual nonsplit quotient-tensor coefficient readout.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$, $\alpha=p\otimes-$, arbitrary original $X$, integer $K$,
$n\in\mathbb Z$ and original $x$, one has $3r_\alpha(x)=r_\alpha(x)$.
The proved two-annihilation and $3=2+1$ give this integer scalar result;
it does not assert that the original class is fixed by three.

Source: derived here. -/
lemma quotient_tensor_readout_three_self (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) K n) :
    (3 : ℤ) • coefficientHomologyReadout unitTensorCoefficient T
        quotientTensorCoefficient X K n x =
      coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient X K n x := by
  rw [show (3 : ℤ) = (2 : ℤ) + 1 from rfl, add_zsmul, one_zsmul,
    quotient_tensor_readout_two_zero, zero_add]

private lemma identity_tensor_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n) ≠ 0 := by
  intro h
  let s : Arrow.mk (𝟙 T) ⟶ Arrow.mk inclusionCoefficient :=
    Arrow.homMk (𝟙 T) inclusionCoefficient (by
      simp only [Category.comp_id, Category.id_comp])
  have hs := coefficientHomologyReadout_arrow_morphism T T T U
    (𝟙 T) inclusionCoefficient s P zeroComplex n (identityClass n)
  change coefficientHomologyReadout T T (𝟙 T) P zeroComplex n (identityClass n) ≫
      HomologicalComplex.homologyMap
        ((inclusionCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
    (𝟙 (T.obj P)) ≫
      coefficientHomologyReadout T U inclusionCoefficient P zeroComplex n (identityClass n) at hs
  rw [h, zero_comp, Category.id_comp] at hs
  exact nonflat_inclusion_identity_readout_ne_zero n hs.symm

/-- **The actual free identity input has nonzero nonsplit quotient-tensor readout in every degree.**
Fix $R=\mathbb Z/4$, free $P=R$, quotient $M=\mathbb Z/2$, actual
$A=R\otimes_R-$, nonflat $T=M\otimes_R-$, $\alpha=p\otimes-$ and
original unbounded $Z^n=P,d_Z=0$. For every $n\in\mathbb Z$,
$r_{\alpha,P,Z,n}([\mathrm{id}_P])\ne0$. Its epic-source kernel agrees
with the identity $T$-readout kernel; the actual nonzero split inclusion image
detects that identity readout. No source section or mapped projectivity is needed.

Source: derived here. -/
lemma quotient_tensor_identity_readout_ne_zero (n : ℤ) :
    coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient P
      zeroComplex n (identityClass n) ≠ 0 := by
  intro h
  apply identity_tensor_readout_ne_zero n
  change identityClass n ∈ (coefficientHomologyReadout T T (𝟙 T) P zeroComplex n).ker
  rw [← nonsplit_tensor_all_source_kernels P zeroComplex n]
  exact h

/-- **The finite polynomial $2t$ kills a genuine original identity input.**
For $R=\mathbb Z/4$, free $P=R$, actual $A=R\otimes_R-$,
$T=(\mathbb Z/2)\otimes_R-$, $\alpha=p\otimes-$, original unbounded
$Z^n=P,d_Z=0$ and $n\in\mathbb Z$, the retained $[\mathrm{id}_P]$ is
nonzero while its actual finite-polynomial readout for the identity arrow
endomorphism, finite set $\{1\}$ and integer weight $2$ is zero.
The native singleton polynomial formula and actual two-annihilation prove this loss.

Source: derived here. -/
lemma quotient_tensor_polynomial_two_kills_identity (n : ℤ) :
    identityClass n ≠ 0 ∧
      coefficientArrowPolynomialReadout unitTensorCoefficient T quotientTensorCoefficient P
        zeroComplex n (End.of (𝟙 (Arrow.mk quotientTensorCoefficient))) {1}
        (fun _ => 2) (identityClass n) = 0 := by
  refine ⟨identityClass_ne_zero n, ?_⟩
  rw [identity_arrow_singleton_polynomial]
  exact quotient_tensor_readout_two_zero P zeroComplex n (identityClass n)

/-- **The finite polynomial $3t$ retains the same actual nonzero nonsplit identity image.**
Fix $R=\mathbb Z/4$, free $P=R$, actual $A=R\otimes_R-$,
$T=(\mathbb Z/2)\otimes_R-$, $\alpha=p\otimes-$, original unbounded
$Z^n=P,d_Z=0$ and $n\in\mathbb Z$. The identity-arrow finite polynomial
with set $\{1\}$ and integer weight $3$ gives exactly
$r_{\alpha,P,Z,n}([\mathrm{id}_P])\ne0$.
The native singleton formula and proved three-fixes-readout equation retain this
nonzero image; no claim on scalar action on the original class is substituted.

Source: derived here. -/
lemma quotient_tensor_polynomial_three_retains_identity (n : ℤ) :
    coefficientArrowPolynomialReadout unitTensorCoefficient T quotientTensorCoefficient P
        zeroComplex n (End.of (𝟙 (Arrow.mk quotientTensorCoefficient))) {1}
        (fun _ => 3) (identityClass n) =
      coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient P
        zeroComplex n (identityClass n) ∧
      coefficientArrowPolynomialReadout unitTensorCoefficient T quotientTensorCoefficient P
        zeroComplex n (End.of (𝟙 (Arrow.mk quotientTensorCoefficient))) {1}
        (fun _ => 3) (identityClass n) ≠ 0 := by
  rw [identity_arrow_singleton_polynomial, quotient_tensor_readout_three_self]
  exact ⟨rfl, quotient_tensor_identity_readout_ne_zero n⟩

end MathlibExtTest.ModFourNonsplitTensorPolynomialControls
