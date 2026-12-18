/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.CoefficientQuotientCommutingTransports
public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorBocksteinNaturality

/-!
# Original quotient-model comparisons for actual tensor End-Hom graded boundaries

The native tensor coefficient quotient chart intertwines the actual
categorical tensor End with the original induced quotient End. Its actual
endpoint inverse earns an isomorphism of the two original End-Hom graded
kernel-layer rows. Their native Bockstein zero conditions therefore agree.

Coefficient maps on the original quotient model induce actual Hom-operator
squares, so the native existing scalar snake maps retain quotient-model
coefficient naturality. No quotient comparison or boundary outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.TensorCoefficientQuotient

variable {R : Type uR} [CommRing R] {X Y N N' : ModuleCat.{max uR vM} R}

/-- **The actual original coefficient-range quotient carries the induced categorical End.**
For \(Q_K=(Y\otimes_R N)/J_K\), the native End is
\(\operatorname{End.of}(\bar e_K)\), retaining the original quotient action.

**Context.** The underlying linear End is the native induced mapQ
of \(e\) on the proved invariant coefficient image, not an expected target End factory.

Source: derived here. -/
def categoricalQuotientEnd (e : End Y) (K : Submodule R N) :
    End (ModuleCat.of R ((Y ⊗[R] N) ⧸ coefficientRange Y K)) :=
  End.of (ModuleCat.ofHom (quotientEnd e.asHom.hom K))

/-- **The actual native tensor quotient chart is the original categorical endpoint isomorphism.**
The chart is \(c_K:Y\otimes_R(N/K)\cong(Y\otimes_R N)/J_K\).

**Context.** This is exactly the native tensorQuotientEquiv converted
to a module-category isomorphism; the actual quotient denominator is unchanged.

Source: derived here. -/
def categoricalQuotientChart (Y : ModuleCat.{max uR vM} R) (K : Submodule R N) :
    (tensorRight (ModuleCat.of R (N ⧸ K))).obj Y ≅
      ModuleCat.of R ((Y ⊗[R] N) ⧸ coefficientRange Y K) :=
  (TensorProduct.tensorQuotientEquiv Y K).toModuleIso

/-- **The actual categorical tensor End intertwines the original quotient End.**
One has \(e_{N/K}\gg c_K=c_K\gg\bar e_K\).

**Context.** The native linear quotient chart square proved above
is the actual module-category morphism square, with the normalized independent universe height.

Source: derived here. -/
theorem categoricalQuotientChart_operator_square (e : End Y) (K : Submodule R N) :
    (EndHomTensorCoefficient.tensorTargetEnd (ModuleCat.of R (N ⧸ K)) e).asHom ≫
        (categoricalQuotientChart Y K).hom =
      (categoricalQuotientChart Y K).hom ≫ (categoricalQuotientEnd e K).asHom := by
  apply ModuleCat.hom_ext
  exact tensorQuotientChart_operator_square e.asHom.hom K

/-- **The original quotient chart earns a graded End-Hom row isomorphism.**
For every \(n\), the rows \(S_{X,e_{N/K},n}\) and \(S_{X,\bar e_K,n}\) are isomorphic.

**Context.** The actual native endpoint chart and its inverse retain
the original Hom kernel quotients and ranges; no desired graded-row isomorphism is an input.

Source: derived here. -/
def quotientModelKernelLayerIso (e : End Y) (K : Submodule R N) (n : ℕ) :
    EndHom.kernelLayerRangeSequence X
      (EndHomTensorCoefficient.tensorTargetEnd (ModuleCat.of R (N ⧸ K)) e) n ≅
    EndHom.kernelLayerRangeSequence X (categoricalQuotientEnd e K) n :=
  EndHom.endpointKernelLayerIso (categoricalQuotientChart Y K) _ _
    (categoricalQuotientChart_operator_square e K) n

/-- **Actual tensor and original quotient-model Bockstein zero conditions agree.**
For every \(n,z\), one has \(\delta_{X,e_{N/K},n,z}=0\iff\delta_{X,\bar e_K,n,z}=0\).

**Context.** The actual endpoint chart and inverse supply the two
native zero-reflection implications through the earned original graded-row maps.
No flatness or desired connecting-map outcome is assumed.

Source: derived here. -/
theorem quotientModel_nativeBoundary_zero_iff (e : End Y) (K : Submodule R N) (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.nativeConnecting X
      (EndHomTensorCoefficient.tensorTargetEnd (ModuleCat.of R (N ⧸ K)) e) n z = 0 ↔
    EndHomLayerBockstein.nativeConnecting X (categoricalQuotientEnd e K) n z = 0 := by
  constructor
  · exact EndHomLayerBockstein.nativeConnecting_zero_target_of_endpointIso
      (categoricalQuotientChart Y K) _ _ (categoricalQuotientChart_operator_square e K) n z
  · exact EndHomLayerBockstein.nativeConnecting_zero_target_of_endpointIso
      (categoricalQuotientChart Y K).symm _ _
      (EndHom.inverse_endpoint_intertwining (categoricalQuotientChart Y K)
        _ _ (categoricalQuotientChart_operator_square e K)) n z

/-- **The actual quotient coefficient map gives an original integer-linear Hom transport.**
For \(u(K)\subseteq K'\), the map sends \(f:X\to Q_K\) to \(f\gg Q_u\).

**Context.** The original quotient coefficient map is converted to
its native module-category morphism and used by canonical integer-linear postcomposition.

Source: derived here. -/
def quotientModelCoefficientHomMap (K : Submodule R N) (K' : Submodule R N')
    (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (X ⟶ ModuleCat.of R ((Y ⊗[R] N) ⧸ coefficientRange Y K)) →ₗ[ℤ]
      (X ⟶ ModuleCat.of R ((Y ⊗[R] N') ⧸ coefficientRange Y K')) :=
  CategoryTheory.Linear.rightComp ℤ X (ModuleCat.ofHom (coefficientQuotientMap K K' u hu))

/-- **The actual quotient coefficient Hom transport retains the original End square.**
One has \(L_uP_{\bar e_K}=P_{\bar e_{K'}}L_u\).

**Context.** The original native quotient coefficient square for
\(e\) proves this actual Hom-operator square, without a scalar-End-ring linearity premise.

Source: derived here. -/
theorem quotientModelCoefficientHomMap_operator_square (e : End Y) (K : Submodule R N)
    (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u) :
    (quotientModelCoefficientHomMap (X := X) K K' u hu).comp
        (EndHom.postOperator X (categoricalQuotientEnd e K)) =
      (EndHom.postOperator X (categoricalQuotientEnd e K')).comp
        (quotientModelCoefficientHomMap K K' u hu) := by
  have h : (categoricalQuotientEnd e K).asHom ≫
      ModuleCat.ofHom (coefficientQuotientMap (M := Y) K K' u hu) =
      ModuleCat.ofHom (coefficientQuotientMap K K' u hu) ≫
        (categoricalQuotientEnd e K').asHom := by
    apply ModuleCat.hom_ext
    exact coefficientQuotientMap_operator_square e.asHom.hom K K' u hu
  apply LinearMap.ext
  intro f
  change (f ≫ (categoricalQuotientEnd e K).asHom) ≫ _ = (f ≫ _) ≫ _
  rw [Category.assoc, h, ← Category.assoc]

/-- **The native quotient-model boundaries retain actual coefficient naturality.**
The equation is \(\delta_{\bar e_K}\gg C_u=K_u\gg\delta_{\bar e_{K'}}\)
for the original kernel and cokernel rows of the actual operator-square snake map.

**Context.** Both existing scalar snake inputs are retained. The
actual original quotient coefficient Hom square is proved above.
The original scalar endomorphism complexes are retained.

Source: derived here. -/
theorem quotientModel_nativeBoundary_coefficient_naturality (e : End Y)
    (K : Submodule R N) (K' : Submodule R N') (u : N →ₗ[R] N') (hu : K ≤ K'.comap u)
    (n : ℕ) (z : ℤ) :
    let f := EndHomLayerBockstein.operatorSquareSnakeMap (categoricalQuotientEnd e K)
      (categoricalQuotientEnd e K') (quotientModelCoefficientHomMap (X := X) K K' u hu)
      (quotientModelCoefficientHomMap_operator_square e K K' u hu) n z
    EndHomLayerBockstein.nativeConnecting X (categoricalQuotientEnd e K) n z ≫ f.f₃.τ₁ =
      f.f₀.τ₃ ≫ EndHomLayerBockstein.nativeConnecting X (categoricalQuotientEnd e K') n z :=
  EndHomLayerBockstein.nativeConnecting_operatorSquare_naturality _ _ _ _ n z

end MathlibExt.TensorCoefficientQuotient
