/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordObstructionNaturality

/-!
# The natural residual quotient of the coefficient obstruction

For actual short exact coefficient data and a positive finite word, native
snake exactness identifies the kernel of the first quotient coefficient map
with the image of the actual positive boundary. Therefore that quotient map
factors through the native cokernel of the boundary as a monomorphism, giving
\[
0\to\operatorname{coker}\partial\to\operatorname{coker}\rho_2
\to\operatorname{coker}\rho_3\to0.
\]
The first term is also the actual chosen kernel of the last quotient map.
These constructions are natural for the original coefficient row maps. No
flatness or vanishing of the boundary is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d)

/-- **The actual residual quotient inclusion.** For \(D\), the positive
boundary satisfies \(\partial q_{12}=0\). Descend the original quotient map:
\[
j:\operatorname{coker}\partial\to\operatorname{coker}\rho_2,
\qquad \pi_\partial j=q_{12}.
\]
The source is the native cokernel of the constructed boundary.

Source: derived here. -/
def residualInclusion : cokernel (D.boundary hd) ⟶ cokernel D.relation₂ :=
  cokernel.desc (D.boundary hd) (D.cokernelMap₁₂ hd) (D.boundary_cokernelMap hd)

/-- **The residual quotient reads the original representatives.** For \(D\),
\[
\pi_\partial j=q_{12}.
\]

Source: derived here. -/
@[reassoc]
theorem π_residualInclusion :
    cokernel.π (D.boundary hd) ≫ D.residualInclusion hd = D.cokernelMap₁₂ hd :=
  cokernel.π_desc _ _ _

/-- **The residual quotient inclusion is monic.** For \(D\), exactness at
\(\operatorname{coker}\rho_1\) gives
\[
\operatorname{Mono}(j).
\]
No vanishing of the connecting obstruction is needed.

Source: derived here. -/
theorem residualInclusion_mono : Mono (D.residualInclusion hd) :=
  (D.boundaryRightRow_exact hd).mono_cokernelDesc

/-- **The residual inclusion is killed by the last quotient map.** For \(D\),
\[
jq_{23}=0.
\]

Source: derived here. -/
@[reassoc]
theorem residualInclusion_cokernelMap :
    D.residualInclusion hd ≫ D.cokernelMap₂₃ hd = 0 := by
  apply (cancel_epi (cokernel.π (D.boundary hd))).1
  rw [← Category.assoc, D.π_residualInclusion hd,
    D.cokernelMap_comp_zero hd, comp_zero]

/-- **The original residual quotient coefficient row.** For \(D\), retain
\[
Q_\bullet=(\operatorname{coker}\partial\xrightarrow{j}
\operatorname{coker}\rho_2\xrightarrow{q_{23}}\operatorname{coker}\rho_3).
\]

Source: derived here. -/
def residualRow := ShortComplex.mk (D.residualInclusion hd) (D.cokernelMap₂₃ hd)
  (D.residualInclusion_cokernelMap hd)

/-- **The residual quotient row is exact.** For \(D\), native quotient
factorization and the original quotient-row exactness give
\[
\operatorname{im}j=\ker q_{23}.
\]

Source: derived here. -/
theorem residualRow_exact : (D.residualRow hd).Exact := by
  let φ : D.cokernelRow hd ⟶ D.residualRow hd :=
    { τ₁ := cokernel.π (D.boundary hd)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simpa using D.π_residualInclusion hd
      comm₂₃ := by simp }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (D.cokernelRow_exact hd)

/-- **The natural residual quotient sequence is short exact.** For the
actual short exact coefficient data \(D\),
\[
0\to\operatorname{coker}\partial\xrightarrow{j}\operatorname{coker}\rho_2
\xrightarrow{q_{23}}\operatorname{coker}\rho_3\to0.
\]
The first map is the actual descended quotient coefficient map.

Source: derived here. -/
theorem residualRow_shortExact : (D.residualRow hd).ShortExact :=
  ShortComplex.ShortExact.mk' (D.residualRow_exact hd)
    (D.residualInclusion_mono hd) (D.cokernelMap₂₃_epi hd)

/-- **The residual quotient is the actual last-map kernel.** For \(D\),
the earned short exact sequence gives the native comparison
\[
\operatorname{coker}\partial\cong\ker q_{23}.
\]
Both objects are the original chosen cokernel and kernel.

Source: derived here. -/
def residualKernelIso : cokernel (D.boundary hd) ≅ kernel (D.cokernelMap₂₃ hd) :=
  (D.residualRow_shortExact hd).fIsKernel.conePointUniqueUpToIso
    (kernelIsKernel (D.cokernelMap₂₃ hd))

/-- **The residual kernel comparison retains the original inclusion.**
For \(D\), if \(J:\operatorname{coker}\partial\cong\ker q_{23}\), then
\[
J.\mathrm{hom}\,\iota_{q_{23}}=j.
\]

Source: derived here. -/
theorem residualKernelIso_hom_ι :
    (D.residualKernelIso hd).hom ≫ kernel.ι (D.cokernelMap₂₃ hd) =
      D.residualInclusion hd :=
  IsLimit.conePointUniqueUpToIso_hom_comp (D.residualRow_shortExact hd).fIsKernel
    (kernelIsKernel (D.cokernelMap₂₃ hd)) WalkingParallelPair.zero

variable {D E : CoefficientSequence.{uR, vM} R d} (μ : CoefficientHom D E)

/-- **Actual coefficient maps transport the residual quotient.** For
\(\mu:D\to E\), native boundary naturality induces
\[
Q(\mu):\operatorname{coker}\partial_D\to\operatorname{coker}\partial_E,
\qquad \pi_{\partial_D}Q(\mu)=C_1(\mu)\pi_{\partial_E}.
\]
This uses the proved boundary square, not an assumed quotient comparison.

Source: derived here. -/
def CoefficientHom.residualMap : cokernel (D.boundary hd) ⟶ cokernel (E.boundary hd) :=
  cokernel.map (D.boundary hd) (E.boundary hd) (μ.lastKernelMap hd)
    (μ.firstCokernelMap hd) (μ.boundary_naturality hd)

/-- **Residual transport acts on actual boundary-quotient representatives.**
For \(\mu:D\to E\),
\[
\pi_{\partial_D}Q(\mu)=C_1(\mu)\pi_{\partial_E}.
\]

Source: derived here. -/
@[reassoc]
theorem CoefficientHom.π_residualMap :
    cokernel.π (D.boundary hd) ≫ μ.residualMap hd =
      μ.firstCokernelMap hd ≫ cokernel.π (E.boundary hd) :=
  cokernel.π_desc _ _ _

/-- **Naturality of the actual residual inclusion.** For \(\mu:D\to E\),
\[
j_D C_2(\mu)=Q(\mu)j_E.
\]
The square is a consequence of the proved coefficient quotient square.

Source: derived here. -/
theorem CoefficientHom.residualInclusion_naturality :
    D.residualInclusion hd ≫ μ.middleCokernelMap hd =
      μ.residualMap hd ≫ E.residualInclusion hd := by
  apply (cancel_epi (cokernel.π (D.boundary hd))).1
  rw [← Category.assoc, D.π_residualInclusion hd, ← Category.assoc,
    μ.π_residualMap hd, Category.assoc, E.π_residualInclusion hd]
  exact μ.cokernelMap_naturality hd

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
