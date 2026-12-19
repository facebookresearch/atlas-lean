/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonsplitTensorAllSources
public import MathlibExt.Algebra.Homology.HomComplex.MappedSingleCocycleNormalization
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Actual injective cells killed by the quotient tensor readout

The native quotient tensor kills the original inclusion $i:\mathbb Z/2\to\mathbb Z/4$,
$i(1)=2$. Every map from $\mathbb Z/2$ to an actual injective module extends
across this original monomorphism, so the same tensor kills that map. The native
single-cocycle normalization then kills its mapped original class and coefficient
readout. Injectivity is the actual native cell property, not a mapped-injectivity
or derived-vanishing premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourInjectiveCellCoefficientLoss

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourNonsplitEpicTensorKernel

private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : T.Additive := by infer_instance

/-- **The actual quotient tensor kills the original monomorphism $i(1)=2$.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, original
$i:M\to P$ with $i(1)=2$, and native nonflat $T=M\otimes_R-$.
Then the actual $T(i):T(M)\to T(P)$ is zero. Native simple tensors reduce
to the two values of the second $M$-coordinate, and $2m=0$ moves the coefficient
to the first factor. No flatness or exactness hypothesis is imposed.

Source: derived here. -/
lemma tensor_original_inclusion_zero : T.map i = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m x
  change m ⊗ₜ[R] i x = 0
  have hx : x = 0 ∨ x = 1 := (by decide : ∀ x : M₀, x = 0 ∨ x = 1) x
  rcases hx with hx | hx
  · rw [hx, i.hom.map_zero, TensorProduct.tmul_zero]
  · rw [hx, i_one]
    have hm : (2 : R) • m = 0 := (by decide : ∀ m : M₀, (2 : R) • m = 0) m
    calc
      m ⊗ₜ[R] (2 : R) = ((2 : R) • m) ⊗ₜ[R] (1 : R) := by
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      _ = 0 := by rw [hm, TensorProduct.zero_tmul]

/-- **The actual quotient tensor kills every map into a native injective module.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, original monic $i:M\to R$,
native nonflat $T=M\otimes_R-$, actual $J\in\operatorname{ModuleCat}_R^0$
with native $\operatorname{Injective}(J)$, and actual $f:M\to J$, one has
$T(f)=0$. Native injectivity gives an actual $g:R\to J$ with $i;g=f$;
the preceding $T(i)=0$ and native functor composition prove the result.
No injectivity of $T(J)$ or desired coefficient-vanishing premise is used.

Source: derived here. -/
lemma tensor_map_to_injective_zero {J : C} [Injective J] (f : M ⟶ J) : T.map f = 0 := by
  obtain ⟨g, hg⟩ := Injective.factors f i
  rw [← hg, T.map_comp, tensor_original_inclusion_zero, zero_comp]

/-- **A native injective original cell makes its actual normalized quotient-tensor cocycle zero.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, native $T=M\otimes_R-$, integer
complex $K$, $n\in\mathbb Z$, actual native injective cell $K^n$ and cycle
$f:M\to K^n$ with $f;d_K=0$. The native normalized mapped class of $[f]$
under $T$ is zero. The actual $T(f)=0$ and existing native single-cocycle
normalization prove the statement, without flatness or mapped-source projectivity.

Source: derived here. -/
lemma tensor_normalized_injective_cell_cycle_zero (K : CochainComplex C ℤ) (n : ℤ)
    [Injective (K.X n)] (f : M ⟶ K.X n) (hf : f ≫ K.d n (n + 1) = 0) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M)
        (CohomologyClass.mapFunctorAddHom T
          (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))) = 0 := by
  rw [mappedSingleClass_native_representative]
  simp only [tensor_map_to_injective_zero f, Cocycle.fromSingleMk_zero,
    CohomologyClass.mk_zero]

/-- **Every actual single cocycle into a native injective cell has zero normalized tensor class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, native nonflat $T=M\otimes_R-$,
integer complex $K$, $n\in\mathbb Z$, native injective cell $K^n$ and actual
$z\in Z^n\operatorname{Hom}(M[0],K)$, its native normalized $T$-mapped
class is zero. The existing single-source cocycle constructor is surjective,
so the preceding actual injective-cell computation applies to every $z$.

Source: derived here. -/
lemma tensor_normalized_injective_cell_cocycle_zero (K : CochainComplex C ℤ) (n : ℤ)
    [Injective (K.X n)] (z : Cocycle ((CochainComplex.singleFunctor C 0).obj M) K n) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M)
        (CohomologyClass.mapFunctorAddHom T (.mk z)) = 0 := by
  obtain ⟨f, hf, hz⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [← hz]
  exact tensor_normalized_injective_cell_cycle_zero K n f hf

/-- **The actual epic quotient coefficient readout kills every native injective-cell cocycle.**
Fix $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, actual $A=R\otimes_R-$,
$T=M\otimes_R-$ and $\alpha=p\otimes-$, integer complex $K$, $n\in\mathbb Z$,
native injective cell $K^n$, and actual $z\in Z^n\operatorname{Hom}(M[0],K)$.
Then $r_{\alpha,M,K,n}([z])=0$. The existing additive coefficient rectangle
reads this as $\alpha_M$ followed by the zero normalized $T$-class comparison.
Neither projectivity of the original $M$ nor exactness of $T$ is assumed.

Source: derived here. -/
lemma injective_cell_quotient_coefficient_readout_zero (K : CochainComplex C ℤ) (n : ℤ)
    [Injective (K.X n)] (z : Cocycle ((CochainComplex.singleFunctor C 0).obj M) K n) :
    coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient M K n (.mk z) = 0 := by
  have hs := singleSourceHomologyComparison_mapped_natTrans unitTensorCoefficient T M K n
    quotientTensorCoefficient (.mk z)
  change coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient M K n (.mk z) =
    quotientTensorCoefficient.app M ≫ singleSourceHomologyComparison (T.obj M)
      ((T.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M)
        (CohomologyClass.mapFunctorAddHom T (.mk z))) at hs
  rw [tensor_normalized_injective_cell_cocycle_zero, map_zero, comp_zero] at hs
  exact hs

end MathlibExtTest.ModFourInjectiveCellCoefficientLoss
