/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairHomology
public import MathlibExt.Algebra.Homology.ExteriorDiskPairDecomposition

/-!
# The full degree-one homology of the exterior disk pair

The exterior product decomposition shows that every cycle is a mixed
cycle plus a boundary in the second extreme weight. The mixed homology
section and readout are therefore inverse morphisms. This identifies
the degree-one homology with `M⊗N` for arbitrary modules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

local notation "E" => exteriorDiskPair R M N

/-- Exterior projection onto the second factor is the degree-one boundary retraction.

\(r_1=\Lambda^2(\mathrm{snd}):E_1\to E_2\).

Source: derived here. -/
def exteriorDiskPairBoundaryRetraction : E.X 1 ⟶ E.X 2 :=
  ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((map 2 (LinearMap.snd R M N)).comp ULift.moduleEquiv.toLinearMap)

/-- Exterior inclusion of the first factor is the section of the outgoing differential.

\(s_0=\Lambda^2(\mathrm{inl}):E_0\to E_1\).

Source: derived here. -/
def exteriorDiskPairOutgoingSection : E.X 0 ⟶ E.X 1 :=
  ModuleCat.ofHom <| ULift.moduleEquiv.symm.toLinearMap.comp
    ((map 2 (LinearMap.inl R M N)).comp ULift.moduleEquiv.toLinearMap)

/-- The two extreme chain components and mixed projector satisfy the middle identity.

\(s_0d_1+d_2r_1+i_{11}p_{11}=\mathrm{id}_{E_1}\).

Source: derived here. -/
theorem exteriorDiskPair_middle_decomposition :
    E.d 1 0 ≫ exteriorDiskPairOutgoingSection R M N +
      exteriorDiskPairBoundaryRetraction R M N ≫ E.d 2 1 +
        exteriorDiskPairMixedReadout R M N ≫ exteriorDiskPairMixedPoint R M N = 𝟙 (E.X 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change map 2 (LinearMap.inl R M N) (map 2 (LinearMap.fst R M N) x.down) +
      map 2 (LinearMap.inr R M N) (map 2 (LinearMap.snd R M N) x.down) +
        diskPairMixedLift R M N (diskPairMixedReadout R M N x.down) = x.down
  exact LinearMap.congr_fun (diskPairExterior_decomposition R M N) x.down

private theorem cycles_mixed_projector :
    E.iCycles 1 ≫ exteriorDiskPairMixedReadout R M N ≫
        E.liftCycles (exteriorDiskPairMixedPoint R M N) 0
          ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
          (exteriorDiskPairMixedPoint_cycle R M N) =
      𝟙 (E.cycles 1) - E.iCycles 1 ≫ exteriorDiskPairBoundaryRetraction R M N ≫ E.toCycles 2 1 := by
  apply (cancel_mono (E.iCycles 1)).mp
  simp only [Category.assoc, sub_comp, Category.id_comp,
    HomologicalComplex.liftCycles_i, HomologicalComplex.toCycles_i]
  have h := congrArg (fun f : E.X 1 ⟶ E.X 1 => E.iCycles 1 ≫ f)
    (exteriorDiskPair_middle_decomposition R M N)
  simp only [comp_add, Category.assoc, HomologicalComplex.iCycles_d_assoc,
    zero_comp, zero_add, Category.comp_id] at h
  exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using h)

/-- Every homology class equals the mixed class selected by its readout.

\(I_{11}P_{11}=\mathrm{id}_{H_1(E)}\).

Source: derived here. -/
theorem exteriorDiskPairHomologySection_retraction :
    exteriorDiskPairHomologyRetraction R M N ≫ exteriorDiskPairHomologySection R M N =
      𝟙 (E.homology 1) := by
  apply (cancel_epi (E.homologyπ 1)).mp
  simp only [exteriorDiskPairHomologyRetraction, exteriorDiskPairHomologySection,
    Category.assoc, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.p_descOpcycles_assoc, Category.comp_id]
  have h := congrArg (fun f : E.cycles 1 ⟶ E.cycles 1 => f ≫ E.homologyπ 1)
    (cycles_mixed_projector R M N)
  simpa only [Category.assoc, sub_comp, Category.id_comp,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, sub_zero] using h

/-- The mixed readout is an isomorphism from the degree-one homology to the tensor module.

\(H_1(\Lambda^2_{\mathrm{diag}}K)\cong M\otimes_RN\).

Source: derived here. -/
def exteriorDiskPairHomologyIso : E.homology 1 ≅ diskPairMixedModule R M N where
  hom := exteriorDiskPairHomologyRetraction R M N
  inv := exteriorDiskPairHomologySection R M N
  hom_inv_id := exteriorDiskPairHomologySection_retraction R M N
  inv_hom_id := exteriorDiskPairHomologyRetraction_section R M N

end exteriorPower
