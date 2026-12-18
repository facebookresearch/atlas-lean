/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyKernelImage

/-!
# Actual coefficient kernels and images are independent of native homology-data choice

Two native left homology data choices for the same original short complex are
identified by their existing native homology charts. Naturality of an original
coefficient transformation gives the component square on this actual isomorphism.
Native zero cancellation, kernel maps and image maps therefore retain the
coefficient criteria without a chosen model-isomorphism premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (h k : S.LeftHomologyData)
  (Φ Ψ : C ⥤ D) (τ : Φ ⟶ Ψ)

/-- **The actual original coefficient components are natural across native homology-data choices.**
Fix abelian $C,D$ with four independent worlds, original $S$, two native left
homology data choices $h,k$, arbitrary $\Phi,\Psi:C\to D$ and actual $\tau$.
The existing native charts give $e=c_h^{-1};c_k:h.H\simeq k.H$.
Then $\Phi(e);\tau_{k.H}=\tau_{h.H};\Psi(e)$ by naturality on that actual
original morphism. No functor exactness, additivity, projectivity or supplied
model isomorphism is assumed.

Source: derived here. -/
lemma coefficientHomologyDataChoice_comm :
    Φ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom ≫ τ.app k.H =
      τ.app h.H ≫ Ψ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom :=
  τ.naturality _

/-- **The actual original coefficient zero criterion is independent of the native data choice.**
For abelian $C,D$ with independent worlds, original $S$, native left data
$h,k$, arbitrary coefficient functors $\Phi,\Psi$ and actual $\tau$,
$\tau_{h.H}=0\iff\tau_{k.H}=0$. The native chart isomorphism $e=c_h^{-1};c_k$
maps to isomorphisms under both functors, so its actual naturality square cancels.
No preservation or expected model-comparison condition is an input.

Source: derived here. -/
lemma coefficientHomologyDataChoice_zero_iff : τ.app h.H = 0 ↔ τ.app k.H = 0 := by
  constructor
  · intro hz
    apply (cancel_epi (Φ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)).1
    rw [coefficientHomologyDataChoice_comm, hz, zero_comp, comp_zero]
  · intro hz
    apply (cancel_mono (Ψ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)).1
    rw [← coefficientHomologyDataChoice_comm, hz, comp_zero, zero_comp]

/-- **The actual native kernel map identifies coefficient kernels for two data choices.**
Fix abelian $C,D$ with independent worlds, original $S$, native left data
$h,k$, arbitrary $\Phi,\Psi$ and actual $\tau$. The native kernel map from
$\ker\tau_{h.H}$ to $\ker\tau_{k.H}$ induced by the actual mapped chart
isomorphisms is an isomorphism. The native commuting-square kernel-map instance
applies, without another kernel or model-comparison factory.

Source: derived here. -/
lemma coefficientHomologyDataChoice_kernel_map_isIso :
    IsIso (kernel.map (τ.app h.H) (τ.app k.H)
      (Φ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)
      (Ψ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)
      (coefficientHomologyDataChoice_comm h k Φ Ψ τ).symm) := by
  infer_instance

/-- **The actual native image map identifies coefficient images for two data choices.**
For abelian $C,D$ with independent worlds, original $S$, native left data
$h,k$, arbitrary $\Phi,\Psi$ and actual $\tau$, the native image map from
$\operatorname{im}\tau_{h.H}$ to $\operatorname{im}\tau_{k.H}$ induced by
the actual mapped chart isomorphisms is an isomorphism. The native image functor
maps the native arrow isomorphism of this coefficient naturality square; no
parallel image or homology-data factory is defined.

Source: derived here. -/
lemma coefficientHomologyDataChoice_image_map_isIso :
    IsIso (image.map (Arrow.homMk
      (Φ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)
      (Ψ.map (h.homologyIso.symm ≪≫ k.homologyIso).hom)
      (coefficientHomologyDataChoice_comm h k Φ Ψ τ))) := by
  let e := Arrow.isoMk' (τ.app h.H) (τ.app k.H)
    (Φ.mapIso (h.homologyIso.symm ≪≫ k.homologyIso))
    (Ψ.mapIso (h.homologyIso.symm ≪≫ k.homologyIso))
    (coefficientHomologyDataChoice_comm h k Φ Ψ τ)
  change IsIso ((Limits.im D).map e.hom)
  infer_instance

end CategoryTheory.ShortComplex
