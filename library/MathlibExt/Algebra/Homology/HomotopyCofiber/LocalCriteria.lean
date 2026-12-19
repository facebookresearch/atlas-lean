/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.UniversalDescent

/-!
# Local kernel-cokernel criteria for cofiber homology

At degree \(n\), the cofiber homology object vanishes precisely when the
original map is epi on degree-n homology and mono on degree-(n-1)
homology. Separately, either primitive condition identifies cofiber
homology with the remaining kernel or cokernel endpoint. These are local
conditions on the original chain map, not a supplied cofiber comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : ChainComplex C ℤ} (φ : X ⟶ Y) (n : ℤ)

/-- Vanishing of cofiber homology is equivalent to vanishing of both actual endpoints. -/
lemma cofiberHomology_isZero_iff_endpoints :
    IsZero ((homotopyCofiber φ).homology n) ↔
      IsZero (cokernel (homologyMap φ n)) ∧ IsZero (kernel (homologyMap φ (n - 1))) := by
  constructor
  · intro h
    constructor
    · apply (IsZero.iff_id_eq_zero _).2
      apply (cancel_mono (cofiberHomologyCokernelInclusion φ n)).1
      simpa only [Category.id_comp, zero_comp] using
        h.eq_of_tgt (cofiberHomologyCokernelInclusion φ n) 0
    · apply (IsZero.iff_id_eq_zero _).2
      apply (cancel_epi (cofiberHomologyKernelProjection φ n)).1
      simpa only [Category.comp_id, comp_zero] using
        h.eq_of_src (cofiberHomologyKernelProjection φ n) 0
  · rintro ⟨hL, hR⟩
    have hzero : (cofiberHomologyKernelCokernelRow φ n).f = 0 := hL.eq_of_src _ _
    haveI : Mono (cofiberHomologyKernelProjection φ n) :=
      (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.mono_g hzero
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_mono (cofiberHomologyKernelProjection φ n)).1
    simpa only [Category.id_comp, zero_comp] using
      hR.eq_of_tgt (cofiberHomologyKernelProjection φ n) 0

/-- Cofiber homology vanishes exactly at the epi/mono transition of the original map.

For \(\varphi:X\to Y\), it is equivalent to \(H_n(\varphi)\) being epi
and \(H_{n-1}(\varphi)\) being mono. No condition is imposed on other degrees. -/
lemma cofiberHomology_isZero_iff_epi_mono :
    IsZero ((homotopyCofiber φ).homology n) ↔
      Epi (homologyMap φ n) ∧ Mono (homologyMap φ (n - 1)) := by
  rw [cofiberHomology_isZero_iff_endpoints]
  constructor
  · rintro ⟨hC, hK⟩
    exact ⟨Abelian.epi_of_cokernel_π_eq_zero _ (hC.eq_of_tgt _ _),
      Abelian.mono_of_kernel_ι_eq_zero _ (hK.eq_of_src _ _)⟩
  · rintro ⟨hE, hM⟩
    letI := hE
    letI := hM
    exact ⟨isZero_cokernel_of_epi _, isZero_kernel_of_mono _⟩

/-- Epimorphism on target-degree homology identifies cofiber homology with the kernel endpoint. -/
lemma cofiberHomologyKernelProjection_isIso_of_epi [Epi (homologyMap φ n)] :
    IsIso (cofiberHomologyKernelProjection φ n) := by
  have hC := isZero_cokernel_of_epi (homologyMap φ n)
  haveI : Mono (cofiberHomologyKernelProjection φ n) :=
    (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.mono_g (hC.eq_of_src _ _)
  infer_instance

/-- Monomorphism on preceding homology identifies cofiber homology with the cokernel endpoint. -/
lemma cofiberHomologyCokernelInclusion_isIso_of_mono [Mono (homologyMap φ (n - 1))] :
    IsIso (cofiberHomologyCokernelInclusion φ n) := by
  have hK := isZero_kernel_of_mono (homologyMap φ (n - 1))
  haveI : Epi (cofiberHomologyCokernelInclusion φ n) :=
    (cofiberHomologyKernelCokernelRow_shortExact φ n).exact.epi_f (hK.eq_of_tgt _ _)
  infer_instance

/-- Epi on degree-n homology and mono on preceding homology give zero cofiber homology. -/
lemma cofiberHomology_isZero_of_epi_mono
    [Epi (homologyMap φ n)] [Mono (homologyMap φ (n - 1))] :
    IsZero ((homotopyCofiber φ).homology n) :=
  (cofiberHomology_isZero_iff_epi_mono φ n).mpr ⟨inferInstance, inferInstance⟩

/-- Under the target-degree epi condition, vanishing is precisely preceding-degree monicity. -/
lemma cofiberHomology_isZero_iff_mono_of_epi [Epi (homologyMap φ n)] :
    IsZero ((homotopyCofiber φ).homology n) ↔ Mono (homologyMap φ (n - 1)) := by
  rw [cofiberHomology_isZero_iff_epi_mono]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- Under the preceding-degree mono condition, vanishing is precisely target-degree epicity. -/
lemma cofiberHomology_isZero_iff_epi_of_mono [Mono (homologyMap φ (n - 1))] :
    IsZero ((homotopyCofiber φ).homology n) ↔ Epi (homologyMap φ n) := by
  rw [cofiberHomology_isZero_iff_epi_mono]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- A nonzero kernel endpoint forces a nonzero cofiber homology object. -/
lemma cofiberHomology_not_isZero_of_kernel
    (hK : ¬ IsZero (kernel (homologyMap φ (n - 1)))) :
    ¬ IsZero ((homotopyCofiber φ).homology n) := by
  intro h
  exact hK ((cofiberHomology_isZero_iff_endpoints φ n).mp h).2

/-- A nonzero cokernel endpoint forces a nonzero cofiber homology object. -/
lemma cofiberHomology_not_isZero_of_cokernel
    (hC : ¬ IsZero (cokernel (homologyMap φ n))) :
    ¬ IsZero ((homotopyCofiber φ).homology n) := by
  intro h
  exact hC ((cofiberHomology_isZero_iff_endpoints φ n).mp h).1

end HomologicalComplex
