/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairMixed
public import Mathlib.Algebra.DirectSum.Module
public import Lean.Elab.Tactic.Omega

/-!
# The degree-two disk decomposition identity

The exterior product equivalence splits degree two into the
weights `(2,0)`, `(1,1)` and `(0,2)`. The two extreme weights are the
exterior inclusions of the factors; the mixed weight is the mixed cycle
followed by its readout. This gives the middle identity needed to compute
the full homology of the exterior disk pair.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]
  (N : Type uN) [AddCommGroup N] [Module R N]

local notation "p₂₀" => (⟨(2, 0), rfl⟩ : ProductFiltration.Index 2)
local notation "p₁₁" => (⟨(1, 1), rfl⟩ : ProductFiltration.Index 2)
local notation "p₀₂" => (⟨(0, 2), rfl⟩ : ProductFiltration.Index 2)
local notation "A" =>
  (map 2 (LinearMap.inl R M N)).comp (map 2 (LinearMap.fst R M N)) +
    (map 2 (LinearMap.inr R M N)).comp (map 2 (LinearMap.snd R M N)) +
      (diskPairMixedLift R M N).comp (diskPairMixedReadout R M N)

private theorem map_fst_inl (x : ⋀[R]^2 M) :
    map 2 (LinearMap.fst R M N) (map 2 (LinearMap.inl R M N) x) = x := by
  change ((map 2 (LinearMap.fst R M N)).comp (map 2 (LinearMap.inl R M N))) x = x
  rw [← map_comp]
  have h : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := by
    ext m
    rfl
  rw [h, map_id]
  rfl

private theorem map_snd_inr (x : ⋀[R]^2 N) :
    map 2 (LinearMap.snd R M N) (map 2 (LinearMap.inr R M N) x) = x := by
  change ((map 2 (LinearMap.snd R M N)).comp (map 2 (LinearMap.inr R M N))) x = x
  rw [← map_comp]
  have h : (LinearMap.snd R M N).comp (LinearMap.inr R M N) = LinearMap.id := by
    ext n
    rfl
  rw [h, map_id]
  rfl

private theorem map_snd_inl (x : ⋀[R]^2 M) :
    map 2 (LinearMap.snd R M N) (map 2 (LinearMap.inl R M N) x) = 0 := by
  have h : (map 2 (LinearMap.snd R M N)).comp (map 2 (LinearMap.inl R M N)) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change map 2 (LinearMap.snd R M N) (map 2 (LinearMap.inl R M N) (ιMulti R 2 v)) = 0
    rw [map_apply_ιMulti, map_apply_ιMulti]
    exact (ιMulti R 2).map_coord_zero (0 : Fin 2) (by rfl)
  exact LinearMap.congr_fun h x

private theorem map_fst_inr (x : ⋀[R]^2 N) :
    map 2 (LinearMap.fst R M N) (map 2 (LinearMap.inr R M N) x) = 0 := by
  have h : (map 2 (LinearMap.fst R M N)).comp (map 2 (LinearMap.inr R M N)) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change map 2 (LinearMap.fst R M N) (map 2 (LinearMap.inr R M N) (ιMulti R 2 v)) = 0
    rw [map_apply_ιMulti, map_apply_ιMulti]
    exact (ιMulti R 2).map_coord_zero (0 : Fin 2) (by rfl)
  exact LinearMap.congr_fun h x

private theorem decomposition_inl (x : ⋀[R]^2 M) :
    A (map 2 (LinearMap.inl R M N) x) = map 2 (LinearMap.inl R M N) x := by
  have h := LinearMap.congr_fun (diskPairMixedReadout_inl R M N) x
  change diskPairMixedReadout R M N (map 2 (LinearMap.inl R M N) x) = 0 at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_fst_inl, map_snd_inl,
    h, map_zero, add_zero]

private theorem decomposition_inr (x : ⋀[R]^2 N) :
    A (map 2 (LinearMap.inr R M N) x) = map 2 (LinearMap.inr R M N) x := by
  have h := LinearMap.congr_fun (diskPairMixedReadout_inr R M N) x
  change diskPairMixedReadout R M N (map 2 (LinearMap.inr R M N) x) = 0 at h
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_snd_inr, map_fst_inr,
    h, map_zero, zero_add, add_zero]

private theorem decomposition_mixed (x : M ⊗[R] N) :
    A (diskPairMixedLift R M N x) = diskPairMixedLift R M N x := by
  have hf := LinearMap.congr_fun (diskPairMixedLift_fst R M N) x
  have hs := LinearMap.congr_fun (diskPairMixedLift_snd R M N) x
  have hr := LinearMap.congr_fun (diskPairMixedReadout_lift R M N) x
  change map 2 (LinearMap.fst R M N) (diskPairMixedLift R M N x) = 0 at hf
  change map 2 (LinearMap.snd R M N) (diskPairMixedLift R M N x) = 0 at hs
  change diskPairMixedReadout R M N (diskPairMixedLift R M N x) = x at hr
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hf, hs, hr, map_zero, zero_add]

private theorem index_two_cases (p : ProductFiltration.Index 2) :
    p = p₂₀ ∨ p = p₁₁ ∨ p = p₀₂ := by
  rcases p with ⟨⟨i, j⟩, h⟩
  have hi : (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by omega
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The two extreme projection-section maps and the mixed projector sum to the identity.

\(\Lambda^2(\mathrm{inl})\Lambda^2(\mathrm{fst})+
\Lambda^2(\mathrm{inr})\Lambda^2(\mathrm{snd})+\iota_{11}\pi_{11}=\mathrm{id}\).

Source: derived here. -/
theorem diskPairExterior_decomposition : A = LinearMap.id := by
  have h : A.comp (productEquiv R M N 2).symm.toLinearMap =
      (productEquiv R M N 2).symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro p
    apply LinearMap.ext
    intro z
    change A (ProductFiltration.injection R M N 2 p z) =
      ProductFiltration.injection R M N 2 p z
    rcases index_two_cases p with rfl | rfl | rfl
    · refine TensorProduct.inductionOn z ?_ ?_
      · intro x y
        rw [diskPairInjection_two_zero]
        rw [map_smul, decomposition_inl]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    · refine TensorProduct.inductionOn z ?_ ?_
      · intro x y
        have he : ProductFiltration.injection R M N 2 p₁₁ (x ⊗ₜ[R] y) =
            diskPairMixedLift R M N (oneEquiv R M x ⊗ₜ[R] oneEquiv R N y) := by
          change _ = ProductFiltration.injection R M N 2 p₁₁
            (TensorProduct.map (oneEquiv R M).symm.toLinearMap
              (oneEquiv R N).symm.toLinearMap (oneEquiv R M x ⊗ₜ[R] oneEquiv R N y))
          rw [TensorProduct.map_tmul]
          simp only [LinearEquiv.symm_apply_apply]
        rw [he, decomposition_mixed]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    · refine TensorProduct.inductionOn z ?_ ?_
      · intro x y
        rw [diskPairInjection_zero_two]
        rw [map_smul, decomposition_inr]
      · intro u v hu hv
        simp only [map_add, hu, hv]
  apply LinearMap.ext
  intro v
  obtain ⟨z, hz⟩ := (productEquiv R M N 2).symm.surjective v
  have he := LinearMap.congr_fun h z
  change A ((productEquiv R M N 2).symm z) = (productEquiv R M N 2).symm z at he
  simpa only [hz] using he

end exteriorPower
