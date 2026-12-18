/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Actual coefficient kernels and images under selected native homology preservation

Preservation of the outgoing kernel and of the cokernel of boundaries into that
kernel is the existing native preservation input. It earns the two native homology
charts. The actual coefficient homology map is therefore compared with the original
coefficient component on the selected homology object. Native kernel and image
maps inherit isomorphisms, without a global exact-functor or parallel comparison
factory assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (h : S.LeftHomologyData)
  (Φ Ψ : C ⥤ D) [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]
  [h.IsPreservedBy Φ] [h.IsPreservedBy Ψ] (τ : Φ ⟶ Ψ)

/-- **The selected native homology charts retain the actual original coefficient component.**
Fix abelian $C,D$ with four independent object and Hom worlds, original short
complex $S$, selected native left homology data $h=(K,H,i,\pi)$, zero-preserving
$\Phi,\Psi:C\to D$, and actual $\tau:\Phi\to\Psi$.
For each functor assume the native preservation of $\ker S.g$ and
$\operatorname{coker}(h.f':S_1\to K)$. The earned charts
$c_F:H(SF)\simeq F(H)$ satisfy
$H(S\tau);c_\Psi=c_\Phi;\tau_H$.
The native homology map data of $\tau$ prove this actual square; no global
exactness, additive/linear-functor, or desired comparison-square premise is used.

Source: derived here. -/
lemma preservedCoefficientHomology_comm :
    homologyMap (S.mapNatTrans τ) ≫ (h.map Ψ).homologyIso.hom =
      (h.map Φ).homologyIso.hom ≫ τ.app h.H := by
  have hc : homologyMap (S.mapNatTrans τ) =
      (h.map Φ).homologyIso.hom ≫ τ.app h.H ≫ (h.map Ψ).homologyIso.inv :=
    (LeftHomologyMapData.natTransApp h τ).homologyMap_eq
  simp only [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma preservedCoefficient_component_comparison :
    τ.app h.H = (h.map Φ).homologyIso.inv ≫ homologyMap (S.mapNatTrans τ) ≫
      (h.map Ψ).homologyIso.hom := by
  calc
    τ.app h.H = ((h.map Φ).homologyIso.inv ≫ (h.map Φ).homologyIso.hom) ≫ τ.app h.H := by
      rw [Iso.inv_hom_id, Category.id_comp]
    _ = (h.map Φ).homologyIso.inv ≫ ((h.map Φ).homologyIso.hom ≫ τ.app h.H) :=
      Category.assoc _ _ _
    _ = (h.map Φ).homologyIso.inv ≫ (homologyMap (S.mapNatTrans τ) ≫
        (h.map Ψ).homologyIso.hom) :=
      congrArg (fun f => (h.map Φ).homologyIso.inv ≫ f)
        (preservedCoefficientHomology_comm h Φ Ψ τ).symm

/-- **Selected native preservation detects zero by the actual original homology component.**
For abelian $C,D$ with independent worlds, original $S$ and native left data $h$,
zero-preserving $\Phi,\Psi$ preserving the native outgoing kernel and boundary
cokernel of $h$, and actual $\tau$, one has $H(S\tau)=0\iff\tau_H=0$.
The earned native homology charts cancel the actual square. No global exactness,
faithfulness, fullness, or projectivity is imposed.

Source: derived here. -/
lemma preservedCoefficientHomology_zero_iff :
    homologyMap (S.mapNatTrans τ) = 0 ↔ τ.app h.H = 0 := by
  constructor
  · intro hz
    apply (cancel_epi (h.map Φ).homologyIso.hom).1
    rw [← preservedCoefficientHomology_comm, hz, zero_comp, comp_zero]
  · intro hz
    apply (cancel_mono (h.map Ψ).homologyIso.hom).1
    rw [preservedCoefficientHomology_comm, hz, comp_zero, zero_comp]

/-- **Selected native preservation detects monicity by the actual original homology component.**
Fix abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, zero-preserving $\Phi,\Psi$ with the native kernel/boundary-cokernel
preservations, and actual $\tau$. Then $H(S\tau)$ is monic if and only if
$\tau_H$ is monic. The two directions use the earned native homology charts;
no monicity outcome or global exact-functor premise is supplied.

Source: derived here. -/
lemma preservedCoefficientHomology_mono_iff :
    Mono (homologyMap (S.mapNatTrans τ)) ↔ Mono (τ.app h.H) := by
  have hc := (LeftHomologyMapData.natTransApp h τ).homologyMap_eq
  constructor
  · intro hm
    letI : Mono (homologyMap (S.mapNatTrans τ)) := hm
    rw [preservedCoefficient_component_comparison]
    infer_instance
  · intro hm
    letI : Mono (τ.app h.H) := hm
    rw [hc]
    infer_instance

/-- **Selected native preservation detects epicity by the actual original homology component.**
For abelian $C,D$ with independent worlds, original $S$ and native left data $h$,
zero-preserving $\Phi,\Psi$ with the native local kernel and boundary-cokernel
preservations, and actual $\tau$, one has
$\operatorname{Epi}H(S\tau)\iff\operatorname{Epi}\tau_H$.
Both directions compose with the earned native charts, without a global exactness
or expected epimorphism premise.

Source: derived here. -/
lemma preservedCoefficientHomology_epi_iff :
    Epi (homologyMap (S.mapNatTrans τ)) ↔ Epi (τ.app h.H) := by
  have hc := (LeftHomologyMapData.natTransApp h τ).homologyMap_eq
  constructor
  · intro he
    letI : Epi (homologyMap (S.mapNatTrans τ)) := he
    rw [preservedCoefficient_component_comparison]
    infer_instance
  · intro he
    letI : Epi (τ.app h.H) := he
    rw [hc]
    infer_instance

/-- **Selected native preservation detects isomorphisms by the actual original homology component.**
Fix abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, zero-preserving $\Phi,\Psi$ preserving its native outgoing kernel
and boundary cokernel, and actual $\tau$.
Then $H(S\tau)$ is an isomorphism if and only if $\tau_H$ is one.
The actual native chart formulas prove both directions; no model or output
isomorphism is an input assumption.

Source: derived here. -/
lemma preservedCoefficientHomology_isIso_iff :
    IsIso (homologyMap (S.mapNatTrans τ)) ↔ IsIso (τ.app h.H) := by
  have hc := (LeftHomologyMapData.natTransApp h τ).homologyMap_eq
  constructor
  · intro hi
    letI : IsIso (homologyMap (S.mapNatTrans τ)) := hi
    rw [preservedCoefficient_component_comparison]
    infer_instance
  · intro hi
    letI : IsIso (τ.app h.H) := hi
    rw [hc]
    infer_instance

/-- **The actual native kernel map transports the coefficient homology kernel isomorphically.**
For abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, locally preserving zero-preserving $\Phi,\Psi$ and actual $\tau$,
the native kernel map from $\ker H(S\tau)$ to $\ker\tau_H$ induced by the
earned charts is an isomorphism. The native commuting-square kernel-map instance
uses the actual isomorphism charts; no separate kernel comparison factory is created.

Source: derived here. -/
lemma preservedCoefficientHomology_kernel_map_isIso :
    IsIso (kernel.map (homologyMap (S.mapNatTrans τ)) (τ.app h.H)
      (h.map Φ).homologyIso.hom (h.map Ψ).homologyIso.hom
      (preservedCoefficientHomology_comm h Φ Ψ τ)) := by
  infer_instance

/-- **The actual native image map transports the coefficient homology image isomorphically.**
Fix abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, locally preserving zero-preserving $\Phi,\Psi$ and actual $\tau$.
The native image map from $\operatorname{im}H(S\tau)$ to $\operatorname{im}\tau_H$
induced by the earned charts is an isomorphism. The native image functor maps
the original native arrow isomorphism of those charts; no parallel image or
homology comparison factory is introduced.

Source: derived here. -/
lemma preservedCoefficientHomology_image_map_isIso :
    IsIso (image.map (Arrow.homMk (h.map Φ).homologyIso.hom (h.map Ψ).homologyIso.hom
      (preservedCoefficientHomology_comm h Φ Ψ τ).symm)) := by
  let e := Arrow.isoMk' (homologyMap (S.mapNatTrans τ)) (τ.app h.H)
    (h.map Φ).homologyIso (h.map Ψ).homologyIso
    (preservedCoefficientHomology_comm h Φ Ψ τ).symm
  change IsIso ((Limits.im D).map e.hom)
  infer_instance

end CategoryTheory.ShortComplex
