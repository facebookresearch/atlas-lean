/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.FreeSurface
public import PhyslibExt.Astrophysics.ChandrasekharMass.Equilibrium
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Chandrasekhar limit in the purely ultra-relativistic white-dwarf model

Every ideal equilibrium of fixed composition has the same mass, whatever its central density.

## i. Overview

The normalized density shape is the regular index-three Lane–Emden profile, not an input to
this theorem. Rescaling that profile constructs a hydrostatic star for each central density;
conversely, any free-surface equilibrium with that density has the same radius, density and
pressure on its stellar interior. Here every mass equals the limiting mass exactly. Convergence
for the full cold-electron equation of state is a distinct assertion.

## ii. Key results

- `exists_freeSurface` constructs a free-surface star of prescribed positive central density.
- `chandrasekhar_limit` identifies its density profile, radius, and exact density-independent mass,
  and proves uniqueness on the physical interior.

## iii. Table of contents

- A. Existence at prescribed central density
- B. The mass formula and classification of equilibria

## iv. References

- S. Chandrasekhar, [*The Maximum Mass of Ideal White Dwarfs*](https://doi.org/10.1086/143324),
  *The Astrophysical Journal* 74 (1931), 81–82.
- O. R. Pols, *Stellar Structure and Evolution* (2011), Eqs. (3.37), (4.21)–(4.22) and Table 4.1.

## A. Existence at prescribed central density
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- For every `K, G, ρc > 0` there is a free-surface equilibrium of some radius `R > 0`
with `ρ(0) = ρc`, C¹ pressure on `[0,R)`, and `P(r) → 0` as `r → R⁻`. -/
theorem exists_freeSurface {K G ρc : ℝ} (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    ∃ (R : ℝ) (ρ P : ℝ → ℝ), FreeSurfaceModel K G R ρ P ∧ ρ 0 = ρc := by
  obtain ⟨θ, z, hz, _, hC⟩ := exists_c1_indexThree_profile
  obtain ⟨h, h0⟩ := isHydrostaticStar_of_regularProfile hz hK hG hρ
  let a := lengthScale K G ρc
  let R := a * z
  let ρ := fun r => ρc * θ (r / a) ^ 3
  let P := fun r => K * ρc ^ (4 / 3 : ℝ) * θ (r / a) ^ 4
  change IsHydrostaticStar K G R ρ P at h
  have ha : 0 < a := lengthScale_pos hK hG hρ
  have hmap : MapsTo (fun r => r / a) (Icc 0 R) (Icc 0 z) := by
    intro r hr
    refine ⟨div_nonneg hr.1 ha.le, (div_le_iff₀ ha).mpr ?_⟩
    simpa only [mul_comm z a] using hr.2
  have hsm : ContDiffOn ℝ 1 P (Icc 0 R) :=
    contDiffOn_const.mul ((hC.comp (contDiffOn_id.div_const a) hmap).pow 4)
  have hPR : P R = 0 := by
    rw [h.eos R ⟨h.R_pos.le, le_rfl⟩, h.ρ_surface, Real.zero_rpow (by norm_num), mul_zero]
  have hlim := ((hsm.continuousOn R ⟨h.R_pos.le, le_rfl⟩).tendsto).mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h.R_pos))
  exact ⟨R, ρ, P, ⟨hK, hG, h.R_pos, h.ρ_cont.mono Ico_subset_Icc_self, h.ρ_pos,
    hsm.mono Ico_subset_Icc_self, hPR ▸ hlim, fun x hx => h.eos x (Ico_subset_Icc_self hx),
    h.hydro⟩, h0⟩

/-! ## B. The mass formula and classification of equilibria -/

/-- **Chandrasekhar mass for a cold, purely ultra-relativistic ideal white dwarf.**
Let `H = ℏc`, `m = μₑmᵤ` and `G` be positive. For every central density `ρc > 0`
there is a unique free-surface equilibrium (density and pressure agree on its interior).
Its density is `ρ(r) = ρc θ(r/α)³` for `0 ≤ r < R` and its radius is `R = αz`, with
`α = √(K/(πG)) ρc^(-1/3)` for the electron pressure coefficient `K`.
The regular index-three Lane–Emden profile `θ`, its first zero `z`, and its positive
one-sided surface flux `ω = -z² θ′(z⁻)` are universal. Its mass is exactly
`M = √(3π)/2 · ω · (H/G)^(3/2) / m²`, independent of `ρc`. -/
theorem chandrasekhar_limit :
    ∃ (θ : ℝ → ℝ) (z ω : ℝ), 0 < z ∧ 0 < ω ∧ IsRegularProfile θ z ∧ IsSol z θ ∧
      ω = -(z ^ 2 * derivWithin θ (Icc 0 z) z) ∧
      ∀ {H G m ρc : ℝ}, 0 < H → 0 < G → 0 < m → 0 < ρc →
        ∃ (R : ℝ) (ρ P : ℝ → ℝ), FreeSurfaceModel (electronPressureCoeff H m) G R ρ P ∧
          ρ 0 = ρc ∧ R = lengthScale (electronPressureCoeff H m) G ρc * z ∧
          EqOn ρ (fun r => ρc * θ (r / lengthScale (electronPressureCoeff H m) G ρc) ^ 3)
            (Ico 0 R) ∧
          mass ρ R = √(3 * π) / 2 * ω * (H / G) ^ (3 / 2 : ℝ) / m ^ 2 ∧
          ∀ {S : ℝ} {σ Q : ℝ → ℝ}, FreeSurfaceModel (electronPressureCoeff H m) G S σ Q →
            σ 0 = ρc → S = R ∧ EqOn σ ρ (Ico 0 R) ∧ EqOn Q P (Ico 0 R) ∧
              mass σ S = mass ρ R := by
  obtain ⟨z, ω, hz, hω, ⟨θ, hθ, hsol, hflux⟩, hall⟩ := hydrostatic_chandrasekharMass
  refine ⟨θ, z, ω, hz, hω, hθ, hsol, hflux, ?_⟩
  intro H G m ρc hH hG hm hρ
  have hK : 0 < electronPressureCoeff H m := electronPressureCoeff_pos hH hm
  obtain ⟨R, ρ, P, h, h0⟩ := exists_freeSurface hK hG hρ
  have h0' : Function.update ρ R 0 0 = ρc := (Function.update_of_ne h.R_pos.ne _ _).trans h0
  obtain ⟨hR, hM⟩ := hall hH hm h.close
  rw [h0'] at hR
  rw [mass_update_surface] at hM
  have hdensity := (classify hθ hρ h.close h0').2
  refine ⟨R, ρ, P, h, h0, hR, ?_, hM, ?_⟩
  · intro r hr
    simpa only [Function.update_of_ne hr.2.ne] using hdensity (Ico_subset_Icc_self hr)
  intro S σ Q k k0
  have k0' : Function.update σ S 0 0 = ρc := (Function.update_of_ne k.R_pos.ne _ _).trans k0
  obtain ⟨e, eρ, eP⟩ := k.close.unique h.close (k0'.trans h0'.symm)
  subst S
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [Function.update_of_ne hx.2.ne] using eρ (Ico_subset_Icc_self hx)
  · intro x hx
    simpa only [Function.update_of_ne hx.2.ne] using eP (Ico_subset_Icc_self hx)
  · exact ((mass_update_surface σ R R).symm.trans (hall hH hm k.close).2).trans hM.symm

end PhyslibExt.Astrophysics.WhiteDwarf
