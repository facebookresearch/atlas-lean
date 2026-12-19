/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.ExactFragments
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The kernel-cokernel short exact row of cofiber homology

For a chain map \(\varphi:X\to Y\) in an abelian category and every
\(n\in\mathbb Z\), the consecutive exact homology fragments construct
\[
0\longrightarrow\operatorname{coker}H_n(\varphi)
\longrightarrow H_n\operatorname{Cof}(\varphi)
\longrightarrow\ker H_{n-1}(\varphi)\longrightarrow0.
\]
The left map descends the target inclusion; the right map lifts the
shifted source projection. Their monomorphism and epimorphism are earned
from exactness of the adjoining fragments. The middle exactness is
transported through the cokernel epimorphism and kernel monomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : ChainComplex C ℤ} (φ : X ⟶ Y)

/-- Target homology inclusion descends through the original homology cokernel.

For \(\varphi:X\to Y\) and degree \(n\), this map has source
\(\operatorname{coker}H_n(\varphi)\) and target \(H_n\operatorname{Cof}(\varphi)\).
It is the unique descent of \(H_n(\operatorname{inr})\). -/
def cofiberHomologyCokernelInclusion (n : ℤ) :
    cokernel (homologyMap φ n) ⟶ (homotopyCofiber φ).homology n :=
  cokernel.desc (homologyMap φ n) (homologyMap (cofiberInr φ) n)
    (cofiberHomology_incoming_zero φ n)

/-- The homology cokernel projection followed by its cofiber map is target inclusion. -/
@[reassoc (attr := simp)]
lemma cofiberHomologyCokernelInclusion_fac (n : ℤ) :
    cokernel.π (homologyMap φ n) ≫ cofiberHomologyCokernelInclusion φ n =
      homologyMap (cofiberInr φ) n := by
  simp only [cofiberHomologyCokernelInclusion, cokernel.π_desc]

/-- The cofiber projection lifts to the kernel of the preceding homology map.

For \(n\in\mathbb Z\), its composite with
\(\ker H_{n-1}(\varphi)\hookrightarrow H_{n-1}X\) is the shifted homology projection. -/
def cofiberHomologyKernelProjection (n : ℤ) :
    (homotopyCofiber φ).homology n ⟶ kernel (homologyMap φ (n - 1)) :=
  kernel.lift (homologyMap φ (n - 1)) (cofiberHomologyShiftedProjection φ n)
    (cofiberHomology_outgoing_zero φ n)

/-- The cofiber-to-kernel map followed by kernel inclusion is the shifted projection. -/
@[reassoc (attr := simp)]
lemma cofiberHomologyKernelProjection_fac (n : ℤ) :
    cofiberHomologyKernelProjection φ n ≫ kernel.ι (homologyMap φ (n - 1)) =
      cofiberHomologyShiftedProjection φ n := by
  simp only [cofiberHomologyKernelProjection, kernel.lift_ι]

/-- The cokernel-to-cofiber map is monic by exactness at target homology. -/
instance cofiberHomologyCokernelInclusion_mono (n : ℤ) :
    Mono (cofiberHomologyCokernelInclusion φ n) := by
  change Mono (cokernel.desc (homologyMap φ n) (homologyMap (cofiberInr φ) n)
    (cofiberHomology_incoming_zero φ n))
  exact (cofiberHomologyIncoming_exact φ n).mono_cokernelDesc

/-- The cofiber-to-kernel map is epi by exactness at preceding source homology. -/
instance cofiberHomologyKernelProjection_epi (n : ℤ) :
    Epi (cofiberHomologyKernelProjection φ n) := by
  change Epi (kernel.lift (homologyMap φ (n - 1))
    (cofiberHomologyShiftedProjection φ n) (cofiberHomology_outgoing_zero φ n))
  exact (cofiberHomologyOutgoing_exact φ n).epi_kernelLift

/-- The two canonical kernel-cokernel row maps compose to zero. -/
lemma cofiberHomologyCokernelInclusion_comp_kernelProjection (n : ℤ) :
    cofiberHomologyCokernelInclusion φ n ≫ cofiberHomologyKernelProjection φ n = 0 := by
  apply (cancel_mono (kernel.ι (homologyMap φ (n - 1)))).1
  simp only [Category.assoc, cofiberHomologyKernelProjection_fac, zero_comp]
  apply (cancel_epi (cokernel.π (homologyMap φ n))).1
  simp only [cofiberHomologyCokernelInclusion_fac_assoc,
    cofiberHomology_middle_zero, comp_zero]

/-- The cofiber homology row retains its actual cokernel and kernel endpoints.

For an abelian category, chain map \(\varphi:X\to Y\), and degree \(n\),
its terms are \(\operatorname{coker}H_n(\varphi)\),
\(H_n\operatorname{Cof}(\varphi)\), and \(\ker H_{n-1}(\varphi)\). -/
def cofiberHomologyKernelCokernelRow (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (cofiberHomologyCokernelInclusion φ n)
    (cofiberHomologyKernelProjection φ n)
    (cofiberHomologyCokernelInclusion_comp_kernelProjection φ n)

/-- The kernel-cokernel row is exact at cofiber homology.

The cokernel quotient changes the image of target inclusion by an epimorphic
source map; the kernel lift changes the projection by a monomorphic target map. -/
lemma cofiberHomologyKernelCokernelRow_exact (n : ℤ) :
    (cofiberHomologyKernelCokernelRow φ n).Exact := by
  have hz : cofiberHomologyCokernelInclusion φ n ≫
      cofiberHomologyShiftedProjection φ n = 0 := by
    apply (cancel_epi (cokernel.π (homologyMap φ n))).1
    simp only [cofiberHomologyCokernelInclusion_fac_assoc,
      cofiberHomology_middle_zero, comp_zero]
  let T : ShortComplex C := ShortComplex.mk
    (cofiberHomologyCokernelInclusion φ n) (cofiberHomologyShiftedProjection φ n) hz
  let α : cofiberHomologyMiddle φ n ⟶ T := ShortComplex.homMk
    (cokernel.π (homologyMap φ n)) (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using cofiberHomologyCokernelInclusion_fac φ n)
    (by simp only [Category.id_comp, Category.comp_id])
  haveI : Epi α.τ₁ := by change Epi (cokernel.π (homologyMap φ n)); infer_instance
  haveI : IsIso α.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI : Mono α.τ₃ := by change Mono (𝟙 _); infer_instance
  have hT : T.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
      (cofiberHomologyMiddle_exact φ n)
  let β : cofiberHomologyKernelCokernelRow φ n ⟶ T := ShortComplex.homMk
    (𝟙 _) (𝟙 _) (kernel.ι (homologyMap φ (n - 1)))
    (by simp only [Category.id_comp, Category.comp_id])
    (by simpa only [Category.id_comp] using (cofiberHomologyKernelProjection_fac φ n).symm)
  haveI : Epi β.τ₁ := by change Epi (𝟙 _); infer_instance
  haveI : IsIso β.τ₂ := by change IsIso (𝟙 _); infer_instance
  haveI : Mono β.τ₃ := by change Mono (kernel.ι (homologyMap φ (n - 1))); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).mpr hT

/-- The canonical cofiber homology kernel-cokernel row is short exact.

This constructs the extension of \(\ker H_{n-1}(\varphi)\) by
\(\operatorname{coker}H_n(\varphi)\), with no splitting premise. -/
lemma cofiberHomologyKernelCokernelRow_shortExact (n : ℤ) :
    (cofiberHomologyKernelCokernelRow φ n).ShortExact where
  exact := cofiberHomologyKernelCokernelRow_exact φ n
  mono_f := by change Mono (cofiberHomologyCokernelInclusion φ n); infer_instance
  epi_g := by change Epi (cofiberHomologyKernelProjection φ n); infer_instance

/-- The cokernel-to-cofiber map is the kernel of the canonical kernel projection. -/
def cofiberHomologyCokernelInclusionIsKernel (n : ℤ) :
    IsLimit (KernelFork.ofι (cofiberHomologyCokernelInclusion φ n)
      (cofiberHomologyCokernelInclusion_comp_kernelProjection φ n)) :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.fIsKernel

/-- The cofiber-to-kernel map is the cokernel of the canonical cokernel inclusion. -/
def cofiberHomologyKernelProjectionIsCokernel (n : ℤ) :
    IsColimit (CokernelCofork.ofπ (cofiberHomologyKernelProjection φ n)
      (cofiberHomologyCokernelInclusion_comp_kernelProjection φ n)) :=
  (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.gIsCokernel

end HomologicalComplex
