/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeCoextensionShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The original integral coextension earns the native mapped cokernel

The original image is the native kernel of the cokernel projection. Its short
exact row maps to an actual short exact row under native integral coextension.
The original epi factor to that kernel remains epic, so the mapped projection
is a cokernel of the mapped arbitrary original arrow by its actual universal
property. No output comparison isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralDualNumberNativeMappedCokernel

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeCoextensionEpi
open MathlibExtTest.IntegralDualNumberNativeCoextensionShortExact

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive

/-- **The actual original kernel-of-cokernel row is short exact.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and actual integer-module arrow $f:X\to Y$.
The native original row
$\ker(\operatorname{coker}\pi_f)\to Y\to\operatorname{coker}(f)$ is short exact.
Its first arrow is the native kernel inclusion and its second the native
cokernel projection. Native kernel exactness, monicity and epimorphy supply the
actual witness; no image-row exactness result is an input premise.

Source: derived here. -/
lemma original_kernel_cokernel_row_shortExact {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) :
    (ShortComplex.kernelSequence (cokernel.π f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (cokernel.π f))
    (by infer_instance) (by infer_instance)

/-- **The actual original epi factor through the kernel of the cokernel stays epic under
coextension.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native integral coextension $G$ and actual
integer-module $f:X\to Y$.
The actual original factor $e=\operatorname{kernel.lift}(\pi_f,f):X\to\ker\pi_f$
is the native abelian image factor and is epic. Its actual $G(e)$ is therefore
epic by the proved original rank-two coextension lift.
No mapped-image identification or epi outcome is assumed.

Source: derived here. -/
lemma native_mapped_kernel_cokernel_factor_epi {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) :
    Epi (G.map (kernel.lift (cokernel.π f) f (cokernel.condition f))) := by
  letI : Epi (kernel.lift (cokernel.π f) f (cokernel.condition f)) :=
    inferInstanceAs (Epi (Abelian.factorThruImage f))
  exact native_coextension_map_epi _

/-- **The actual native coextension of the original cokernel cofork is colimiting.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native coextension $G$ and arbitrary original
integer-module arrow $f:X\to Y$.
The actual mapped cofork $G(Y)\to^{G(\pi_f)}G(\operatorname{coker}(f))$ is a
cokernel of $G(f)$. The earned mapped kernel-of-cokernel row makes $G(\pi_f)$
a cokernel of its original mapped kernel inclusion. The actual mapped epi
factor $G(e)$ changes the zero-composite condition from that inclusion to $G(f)$.
The native universal property then gives the required actual cokernel cofork.

Source: derived here. -/
lemma native_mapped_cokernel_cofork_isColimit {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (G.map (cokernel.π f))
      (by rw [← G.map_comp, cokernel.condition, G.map_zero])) := by
  let e := kernel.lift (cokernel.π f) f (cokernel.condition f)
  let i := kernel.ι (cokernel.π f)
  letI : Epi (G.map e) := native_mapped_kernel_cokernel_factor_epi f
  have hrow := native_coextension_map_shortExact (original_kernel_cokernel_row_shortExact f)
  letI : Epi (G.map (cokernel.π f)) := hrow.epi_g
  let h := hrow.exact.gIsCokernel
  refine isColimitAux _ (fun s => h.desc (CokernelCofork.ofπ s.π ?_)) ?_ ?_
  · apply (cancel_epi (G.map e)).1
    rw [comp_zero, ← Category.assoc, ← G.map_comp, kernel.lift_ι]
    exact s.condition
  · intro s
    exact h.fac _ WalkingParallelPair.one
  · intro s m hm
    apply (cancel_epi (G.map (cokernel.π f))).1
    exact hm.trans (h.fac _ WalkingParallelPair.one).symm

/-- **The actual native integral coextension preserves the original cokernel diagram.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native coextension $G$ and arbitrary original
integer-module arrow $f:X\to Y$.
The actual $G$ preserves the native colimit of the parallel pair $(f,0)$.
The original native cokernel cocone is colimiting, and the proved actual mapped
cofork is colimiting. Native preservation from one colimit cocone supplies the
instance, so no comparison-isomorphism or preservation premise is assumed.

Source: derived here. -/
lemma native_coextension_preserves_cokernel {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) G := by
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  exact (isColimitMapCoconeCoforkEquiv' G (cokernel.condition f)).symm
    (native_mapped_cokernel_cofork_isColimit f)

end MathlibExtTest.IntegralDualNumberNativeMappedCokernel
