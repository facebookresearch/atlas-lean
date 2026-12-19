/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageBoundaryCoimage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Coefficient comparisons for actual leading kernels and boundary quotients

Let \(\lambda:\operatorname{im}\alpha\to G\) be the leading-image comparison
of an exact pair \(S=(f,\alpha)\), and let \(\beta=q_\alpha\circ b\) come from
a second exact pair \((b,j)\). For a zero-preserving functor \(F:C\to D\),
the native kernel comparison maps \(F(\ker\lambda)\) to \(\ker(F\lambda)\).
The native cokernel comparison followed by the original grade isomorphism
maps \(\operatorname{coker}(F\beta)\) to \(F(G)\).

These comparisons are natural in arbitrary coefficient transformations and
compatible original input maps. Preservation of the individual kernel or
cokernel makes the corresponding comparison an isomorphism. Preservation
of the cokernel of \(\beta\) also constructs the exact mapped pair
\((F\beta,F\lambda)\). All objects on this route are the original functor
images of the leading image, kernel and grade.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The native kernel coefficient comparison.** For exact \(S=(f,\alpha)\),
\(j:S.X_2\to H\), and a zero-preserving \(F:C\to D\), this maps
\(F(\ker\lambda)\to\ker(F\lambda)\). The two ambient categories are abelian
and have independent object and morphism universes.

Source: derived here. -/
abbrev leadingMappedKernelComparison (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.obj (kernel (leadingImageToFiltrationGrade S hS j)) ⟶
      kernel (F.map (leadingImageToFiltrationGrade S hS j)) :=
  kernelComparison (leadingImageToFiltrationGrade S hS j) F

/-- **The coefficient comparison preserves the actual kernel inclusion.**
For exact \(S\), \(j\), and zero-preserving \(F\),
\(\iota_{F\lambda}\circ c_F=F(\iota_\lambda)\).

Source: derived here. -/
@[reassoc]
theorem leadingMappedKernelComparison_ι (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    leadingMappedKernelComparison S hS j F ≫
        kernel.ι (F.map (leadingImageToFiltrationGrade S hS j)) =
      F.map (kernel.ι (leadingImageToFiltrationGrade S hS j)) :=
  kernelComparison_comp_ι _ _

/-- **An individual preserved kernel gives the actual coefficient iso.**
Assume \(F:C\to D\) preserves the kernel diagram of the original leading map
\(\lambda\). Then \(F(\ker\lambda)\cong\ker(F\lambda)\) is the native
preservation isomorphism. Exactness of \(S\) and zero preservation remain explicit.

Source: derived here. -/
def leadingMappedKernelIso (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F] :
    F.obj (kernel (leadingImageToFiltrationGrade S hS j)) ≅
      kernel (F.map (leadingImageToFiltrationGrade S hS j)) :=
  PreservesKernel.iso F _

/-- **The preserved-kernel forward map is the original comparison.** Under
the individual kernel-preservation hypothesis for \(F,\lambda\), the forward
map of the native isomorphism equals \(c_F\).

Source: derived here. -/
theorem leadingMappedKernelIso_hom (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F] :
    (leadingMappedKernelIso S hS j F).hom = leadingMappedKernelComparison S hS j F :=
  PreservesKernel.iso_hom F _

/-- **Mapping the actual boundary projection gives the native mapped lift.**
For exact \(S\), \(b:W\to S.X_2\), \(j:S.X_2\to H\) with \(j\circ b=0\),
and zero-preserving \(F\), the composite
\(c_F\circ F(p_\beta)\) is the kernel lift of \(F\beta\) through \(F\lambda\).

Source: derived here. -/
theorem leadingMappedKernelComparison_boundary (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    F.map (leadingBoundaryKernelProjection S hS b j hb) ≫
        leadingMappedKernelComparison S hS j F =
      kernel.lift (F.map (leadingImageToFiltrationGrade S hS j))
        (F.map (leadingImageBoundaryArrow S b))
        (by rw [← F.map_comp,
          boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb, F.map_zero]) := by
  exact map_lift_kernelComparison _ F
    (boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb)

/-- **An arbitrary coefficient transformation induces the raw kernel map.**
For exact \(S\), \(j\), zero-preserving \(F,G:C\to D\), and \(\tau:F\to G\),
the actual naturality square of \(\lambda\) induces
\(\ker(F\lambda)\to\ker(G\lambda)\).

Source: derived here. -/
def leadingCoefficientKernelTransport (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    kernel (F.map (leadingImageToFiltrationGrade S hS j)) ⟶
      kernel (G.map (leadingImageToFiltrationGrade S hS j)) :=
  kernel.map _ _ (τ.app (image S.g)) (τ.app (imageFiltrationGrade S.f j))
    (τ.naturality (leadingImageToFiltrationGrade S hS j))

/-- **The arbitrary coefficient kernel map preserves its original square.**
With exact \(S\), \(j\), and zero-preserving coefficient functors,
\(\iota_{G\lambda}\circ\kappa_\tau=\tau_{\operatorname{im}\alpha}\circ
\iota_{F\lambda}\).

Source: derived here. -/
@[reassoc]
theorem leadingCoefficientKernelTransport_ι (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    leadingCoefficientKernelTransport S hS j F G τ ≫
        kernel.ι (G.map (leadingImageToFiltrationGrade S hS j)) =
      kernel.ι (F.map (leadingImageToFiltrationGrade S hS j)) ≫ τ.app (image S.g) :=
  kernel.lift_ι _ _ _

/-- **The identity coefficient transformation acts identically on the raw kernel.**
For exact \(S\), \(j\), and zero-preserving \(F\), the actual kernel map induced
by \(1_F\) is \(1_{\ker(F\lambda)}\).

Source: derived here. -/
theorem leadingCoefficientKernelTransport_id (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    leadingCoefficientKernelTransport S hS j F F (𝟙 F) =
      𝟙 (kernel (F.map (leadingImageToFiltrationGrade S hS j))) := by
  apply (cancel_mono (kernel.ι (F.map (leadingImageToFiltrationGrade S hS j)))).mp
  rw [leadingCoefficientKernelTransport_ι]
  change kernel.ι (F.map (leadingImageToFiltrationGrade S hS j)) ≫ 𝟙 _ =
    𝟙 _ ≫ kernel.ι (F.map (leadingImageToFiltrationGrade S hS j))
  rw [Category.comp_id, Category.id_comp]

/-- **Coefficient composition acts by composition on the raw kernel.**
For zero-preserving \(F,G,L\), \(\tau:F\to G\), \(\sigma:G\to L\), and the
original exact \(S,j\), one has \(\kappa_{\sigma\circ\tau}
=\kappa_\sigma\circ\kappa_\tau\).

Source: derived here. -/
theorem leadingCoefficientKernelTransport_comp (S : ShortComplex C) (hS : S.Exact)
    {H : C} (j : S.X₂ ⟶ H) (F G L : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    leadingCoefficientKernelTransport S hS j F G τ ≫
        leadingCoefficientKernelTransport S hS j G L σ =
      leadingCoefficientKernelTransport S hS j F L (τ ≫ σ) := by
  apply (cancel_mono (kernel.ι (L.map (leadingImageToFiltrationGrade S hS j)))).mp
  rw [Category.assoc, leadingCoefficientKernelTransport_ι, ← Category.assoc,
    leadingCoefficientKernelTransport_ι, Category.assoc, leadingCoefficientKernelTransport_ι]
  rfl

/-- **Kernel coefficient comparisons commute with arbitrary transformations.**
For the original exact \(S\), \(j\), and any \(\tau:F\to G\) between
zero-preserving functors,
\(\kappa_\tau\circ c_F=c_G\circ\tau_{\ker\lambda}\).
Kernel preservation is not needed for this morphism equality.

Source: derived here. -/
theorem leadingMappedKernelComparison_coefficient_naturality
    (S : ShortComplex C) (hS : S.Exact) {H : C} (j : S.X₂ ⟶ H) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    leadingMappedKernelComparison S hS j F ≫
        leadingCoefficientKernelTransport S hS j F G τ =
      τ.app (kernel (leadingImageToFiltrationGrade S hS j)) ≫
        leadingMappedKernelComparison S hS j G := by
  apply (cancel_mono (kernel.ι (G.map (leadingImageToFiltrationGrade S hS j)))).mp
  rw [Category.assoc, leadingCoefficientKernelTransport_ι, ← Category.assoc,
    leadingMappedKernelComparison_ι, Category.assoc, leadingMappedKernelComparison_ι]
  exact τ.naturality _

/-- **The inverse preserved-kernel isomorphisms have the same coefficient square.**
If \(F,G\) preserve the individual kernel of \(\lambda\), then
\(c_G^{-1}\circ\kappa_\tau=\tau_{\ker\lambda}\circ c_F^{-1}\).
The inverse maps are earned by the actual preservation hypotheses.

Source: derived here. -/
theorem leadingMappedKernelIso_coefficient_inv_naturality
    (S : ShortComplex C) (hS : S.Exact) {H : C} (j : S.X₂ ⟶ H) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) F]
    [PreservesLimit (parallelPair (leadingImageToFiltrationGrade S hS j) 0) G] :
    leadingCoefficientKernelTransport S hS j F G τ ≫ (leadingMappedKernelIso S hS j G).inv =
      (leadingMappedKernelIso S hS j F).inv ≫
        τ.app (kernel (leadingImageToFiltrationGrade S hS j)) := by
  apply (cancel_epi (leadingMappedKernelIso S hS j F).hom).mp
  rw [← Category.assoc, leadingMappedKernelIso_hom,
    leadingMappedKernelComparison_coefficient_naturality, Category.assoc,
    ← leadingMappedKernelIso_hom, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **The native boundary-cokernel comparison maps to the actual coefficient grade.**
For exact \(S,(b,j)\) and zero-preserving \(F\), the native comparison followed
by \(F\) of the original boundary-grade iso gives
\(\operatorname{coker}(F\beta)\to F(G)\). This comparison is defined without
assuming preservation of that cokernel.

Source: derived here. -/
def leadingMappedBoundaryGradeComparison (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel (F.map (leadingImageBoundaryArrow S b)) ⟶ F.obj (imageFiltrationGrade S.f j) :=
  cokernelComparison (leadingImageBoundaryArrow S b) F ≫
    F.map (leadingBoundaryFiltrationGradeIso S hS b j hb hB).hom

/-- **Individual cokernel preservation makes the actual comparison invertible.**
For exact \(S,(b,j)\) and zero-preserving \(F\), preservation of the cokernel
of \(\beta\) makes the constructed comparison to \(F(G)\) an isomorphism.
Its two factors are the native preservation comparison and \(F\) of the
original boundary-grade isomorphism.

Source: derived here. -/
instance leadingMappedBoundaryGradeComparison_isIso
    (S : ShortComplex C) (hS : S.Exact) {W H : C}
    (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) F] :
    IsIso (leadingMappedBoundaryGradeComparison S hS b j hb hB F) := by
  unfold leadingMappedBoundaryGradeComparison
  infer_instance

/-- **The mapped boundary comparison retains the original leading map.**
For the two exact pairs and zero-preserving \(F\), its composite with
\(\pi_{F\beta}\) is \(F\lambda\). This is an equality of the original mapped arrows.

Source: derived here. -/
@[reassoc]
theorem leadingMappedBoundaryGradeComparison_projection (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel.π (F.map (leadingImageBoundaryArrow S b)) ≫
        leadingMappedBoundaryGradeComparison S hS b j hb hB F =
      F.map (leadingImageToFiltrationGrade S hS j) := by
  rw [leadingMappedBoundaryGradeComparison, ← Category.assoc,
    π_comp_cokernelComparison, ← F.map_comp,
    leadingBoundaryFiltrationGradeIso_projection]

/-- **Preserving the individual boundary cokernel earns its coefficient iso.**
For exact \(S,(b,j)\), if zero-preserving \(F\) preserves the cokernel of
\(\beta\), then the actual comparison is an isomorphism
\(\operatorname{coker}(F\beta)\cong F(G)\).

Source: derived here. -/
def leadingMappedBoundaryGradeIso (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) F] :
    cokernel (F.map (leadingImageBoundaryArrow S b)) ≅ F.obj (imageFiltrationGrade S.f j) :=
  asIso (leadingMappedBoundaryGradeComparison S hS b j hb hB F)

/-- **The preserved boundary-cokernel iso has its original forward map.**
Under preservation of the individual cokernel of \(\beta\), its forward map
is the native comparison to \(F(G)\), with the same exact-pair inputs.

Source: derived here. -/
theorem leadingMappedBoundaryGradeIso_hom (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) F] :
    (leadingMappedBoundaryGradeIso S hS b j hb hB F).hom =
      leadingMappedBoundaryGradeComparison S hS b j hb hB F :=
  rfl

/-- **The preserved boundary cokernel constructs the exact mapped pair.**
For exact \(S,(b,j)\), zero-preserving \(F\), and preservation of the cokernel
of the actual \(\beta\), the pair \(F\beta,F\lambda\) is exact in \(D\).
The mapped exactness follows from the earned cokernel comparison.

Source: derived here. -/
theorem leadingMappedBoundarySequence_exact (S : ShortComplex C) (hS : S.Exact)
    {W H : C} (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) F] :
    (ShortComplex.mk (F.map (leadingImageBoundaryArrow S b))
      (F.map (leadingImageToFiltrationGrade S hS j))
      (by rw [← F.map_comp,
        boundary_comp_leadingImageToFiltrationGrade_zero S hS j b hb, F.map_zero])).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  exact cokernel.cokernelIso _ _ (leadingMappedBoundaryGradeIso S hS b j hb hB F)
    (leadingMappedBoundaryGradeComparison_projection S hS b j hb hB F)

/-- **An arbitrary coefficient transformation induces the mapped boundary quotient map.**
For the actual boundary \(\beta\), zero-preserving \(F,G\), and \(\tau:F\to G\),
the original naturality square induces
\(\operatorname{coker}(F\beta)\to\operatorname{coker}(G\beta)\).

Source: derived here. -/
def leadingCoefficientBoundaryCokernelTransport (S : ShortComplex C) {W : C}
    (b : W ⟶ S.X₂) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel (F.map (leadingImageBoundaryArrow S b)) ⟶
      cokernel (G.map (leadingImageBoundaryArrow S b)) :=
  cokernel.map _ _ (τ.app W) (τ.app (image S.g)) (τ.naturality (leadingImageBoundaryArrow S b))

/-- **The mapped boundary quotient map preserves its original projection.**
Under the zero-preserving coefficient hypotheses,
\(c_\tau\circ\pi_{F\beta}=\pi_{G\beta}\circ\tau_{\operatorname{im}\alpha}\).
The boundary and both component maps are the given original morphisms.

Source: derived here. -/
@[reassoc]
theorem leadingCoefficientBoundaryCokernelTransport_projection (S : ShortComplex C) {W : C}
    (b : W ⟶ S.X₂) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    cokernel.π (F.map (leadingImageBoundaryArrow S b)) ≫
        leadingCoefficientBoundaryCokernelTransport S b F G τ =
      τ.app (image S.g) ≫ cokernel.π (G.map (leadingImageBoundaryArrow S b)) :=
  cokernel.π_desc _ _ _

/-- **Identity coefficients act identically on the mapped boundary cokernel.**
For the original boundary \(\beta\) and zero-preserving \(F\), the map of
\(\operatorname{coker}(F\beta)\) induced by \(1_F\) is the identity.

Source: derived here. -/
theorem leadingCoefficientBoundaryCokernelTransport_id (S : ShortComplex C) {W : C}
    (b : W ⟶ S.X₂) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    leadingCoefficientBoundaryCokernelTransport S b F F (𝟙 F) =
      𝟙 (cokernel (F.map (leadingImageBoundaryArrow S b))) := by
  apply (cancel_epi (cokernel.π (F.map (leadingImageBoundaryArrow S b)))).mp
  rw [leadingCoefficientBoundaryCokernelTransport_projection]
  change 𝟙 _ ≫ cokernel.π (F.map (leadingImageBoundaryArrow S b)) =
    cokernel.π (F.map (leadingImageBoundaryArrow S b)) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- **Coefficient composition acts by composition on mapped boundary cokernels.**
For zero-preserving \(F,G,L\) and composable \(\tau,\sigma\), the actual
cokernel map of \(\sigma\circ\tau\) equals the composite of their maps.
The original boundary arrow is retained throughout.

Source: derived here. -/
theorem leadingCoefficientBoundaryCokernelTransport_comp (S : ShortComplex C) {W : C}
    (b : W ⟶ S.X₂) (F G L : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (τ : F ⟶ G) (σ : G ⟶ L) :
    leadingCoefficientBoundaryCokernelTransport S b F G τ ≫
        leadingCoefficientBoundaryCokernelTransport S b G L σ =
      leadingCoefficientBoundaryCokernelTransport S b F L (τ ≫ σ) := by
  apply (cancel_epi (cokernel.π (F.map (leadingImageBoundaryArrow S b)))).mp
  rw [← Category.assoc, leadingCoefficientBoundaryCokernelTransport_projection,
    Category.assoc, leadingCoefficientBoundaryCokernelTransport_projection,
    leadingCoefficientBoundaryCokernelTransport_projection, ← Category.assoc]
  rfl

/-- **The actual coefficient grades commute with arbitrary transformations.**
For exact \(S,(b,j)\), zero-preserving \(F,G\), and any \(\tau:F\to G\),
\(d_G\circ c_\tau=\tau_G\circ d_F\). This comparison equality holds before
any cokernel-preservation assumption.

Source: derived here. -/
theorem leadingMappedBoundaryGradeComparison_coefficient_naturality
    (S : ShortComplex C) (hS : S.Exact) {W H : C}
    (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    leadingCoefficientBoundaryCokernelTransport S b F G τ ≫
        leadingMappedBoundaryGradeComparison S hS b j hb hB G =
      leadingMappedBoundaryGradeComparison S hS b j hb hB F ≫
        τ.app (imageFiltrationGrade S.f j) := by
  apply (cancel_epi (cokernel.π (F.map (leadingImageBoundaryArrow S b)))).mp
  rw [← Category.assoc, leadingCoefficientBoundaryCokernelTransport_projection,
    Category.assoc, leadingMappedBoundaryGradeComparison_projection, ← Category.assoc,
    leadingMappedBoundaryGradeComparison_projection]
  exact (τ.naturality _).symm

/-- **Inverse naturality for the earned coefficient boundary-grade isos.**
If \(F,G\) preserve the individual cokernel of the actual \(\beta\), the
inverse comparisons commute with \(\tau_G\) and the actual cokernel transport.
Both exact pairs and zero preservation remain explicit.

Source: derived here. -/
theorem leadingMappedBoundaryGradeIso_coefficient_inv_naturality
    (S : ShortComplex C) (hS : S.Exact) {W H : C}
    (b : W ⟶ S.X₂) (j : S.X₂ ⟶ H) (hb : b ≫ j = 0)
    (hB : (ShortComplex.mk b j hb).Exact) (F G : C ⥤ D)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) F]
    [PreservesColimit (parallelPair (leadingImageBoundaryArrow S b) 0) G] :
    τ.app (imageFiltrationGrade S.f j) ≫ (leadingMappedBoundaryGradeIso S hS b j hb hB G).inv =
      (leadingMappedBoundaryGradeIso S hS b j hb hB F).inv ≫
        leadingCoefficientBoundaryCokernelTransport S b F G τ := by
  apply (cancel_epi (leadingMappedBoundaryGradeIso S hS b j hb hB F).hom).mp
  rw [← Category.assoc, leadingMappedBoundaryGradeIso_hom,
    ← leadingMappedBoundaryGradeComparison_coefficient_naturality S hS b j hb hB F G τ,
    Category.assoc, ← leadingMappedBoundaryGradeIso_hom, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- **Original input maps induce the mapped raw-kernel map.** Let \(S,T\)
be exact and let \(\phi,w\) satisfy the original full-object square. A
zero-preserving \(F:C\to D\) maps that square and induces
\(\ker(F\lambda_S)\to\ker(F\lambda_T)\) by the native kernel construction.

Source: derived here. -/
def leadingMappedKernelTransport {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    kernel (F.map (leadingImageToFiltrationGrade S hS j)) ⟶
      kernel (F.map (leadingImageToFiltrationGrade T hT j')) :=
  kernel.map _ _ (F.map (leadingImageTransport φ))
    (F.map (imageFiltrationGradeTransport φ j j' w hj))
    (by rw [← F.map_comp, leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT,
      F.map_comp])

/-- **Native kernel coefficient comparisons commute with original input maps.**
Under the exact-pair, full-square and zero-preserving functor hypotheses,
\(F(\kappa_\phi)\) and the kernel map of the mapped square commute with
\(c_F:\!F(\ker\lambda)\to\ker(F\lambda)\). This is the native kernel comparison
law specialized to the actual leading and grade maps.

Source: derived here. -/
theorem leadingMappedKernelComparison_source_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {H H' : C}
    (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H') (w : H ⟶ H')
    (hj : φ.τ₂ ≫ j' = j ≫ w) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    leadingMappedKernelComparison S hS j F ≫ leadingMappedKernelTransport hS hT φ j j' w hj F =
      F.map (leadingFiltrationKernelTransport hS hT φ j j' w hj) ≫
        leadingMappedKernelComparison T hT j' F := by
  exact kernelComparison_comp_kernel_map _ F _ _ _
    (leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT)

/-- **Original boundary maps induce the mapped boundary-cokernel map.**
For \(\phi:S\to T\), \(u:W\to W'\), and
\(\phi_2\circ b=b'\circ u\), a zero-preserving \(F\) maps the actual square
\((u,L_\phi)\) and induces
\(\operatorname{coker}(F\beta)\to\operatorname{coker}(F\beta')\).

Source: derived here. -/
def leadingMappedBoundaryCokernelTransport {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel (F.map (leadingImageBoundaryArrow S b)) ⟶
      cokernel (F.map (leadingImageBoundaryArrow T b')) :=
  cokernel.map _ _ (F.map u) (F.map (leadingImageTransport φ))
    (by rw [← F.map_comp, leadingImageBoundaryArrow_transport φ b b' u hb, F.map_comp])

/-- **Mapped boundary transport preserves the original mapped leading arrow.**
Under the original boundary-square and zero-preserving functor hypotheses,
the induced cokernel map sends \(\pi_{F\beta}\) to
\(\pi_{F\beta'}\circ F(L_\phi)\).

Source: derived here. -/
@[reassoc]
theorem leadingMappedBoundaryCokernelTransport_projection {S T : ShortComplex C} (φ : S ⟶ T)
    {W W' : C} (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    cokernel.π (F.map (leadingImageBoundaryArrow S b)) ≫
        leadingMappedBoundaryCokernelTransport φ b b' u hb F =
      F.map (leadingImageTransport φ) ≫ cokernel.π (F.map (leadingImageBoundaryArrow T b')) :=
  cokernel.π_desc _ _ _

/-- **Actual coefficient-grade comparisons commute with original boundary maps.**
Let \(S,T,(b,j),(b',j')\) be exact and let \(\phi,u,w\) satisfy the original
boundary and full-object squares. For any zero-preserving \(F\), the mapped
boundary-cokernel map and \(F\) of the actual grade map commute with the two
constructed coefficient comparisons.

Source: derived here. -/
theorem leadingMappedBoundaryGradeComparison_source_naturality {S T : ShortComplex C}
    (hS : S.Exact) (hT : T.Exact) (φ : S ⟶ T) {W W' H H' : C}
    (b : W ⟶ S.X₂) (b' : W' ⟶ T.X₂) (u : W ⟶ W')
    (hb : b ≫ φ.τ₂ = u ≫ b') (j : S.X₂ ⟶ H) (j' : T.X₂ ⟶ H')
    (w : H ⟶ H') (hj : φ.τ₂ ≫ j' = j ≫ w)
    (hBJ : b ≫ j = 0) (hB'J' : b' ≫ j' = 0)
    (hB : (ShortComplex.mk b j hBJ).Exact) (hB' : (ShortComplex.mk b' j' hB'J').Exact)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    leadingMappedBoundaryCokernelTransport φ b b' u hb F ≫
        leadingMappedBoundaryGradeComparison T hT b' j' hB'J' hB' F =
      leadingMappedBoundaryGradeComparison S hS b j hBJ hB F ≫
        F.map (imageFiltrationGradeTransport φ j j' w hj) := by
  apply (cancel_epi (cokernel.π (F.map (leadingImageBoundaryArrow S b)))).mp
  rw [← Category.assoc, leadingMappedBoundaryCokernelTransport_projection,
    Category.assoc, leadingMappedBoundaryGradeComparison_projection, ← Category.assoc,
    leadingMappedBoundaryGradeComparison_projection, ← F.map_comp, ← F.map_comp]
  exact F.congr_map (leadingImageToFiltrationGrade_naturality φ j j' w hj hS hT).symm

end CategoryTheory
