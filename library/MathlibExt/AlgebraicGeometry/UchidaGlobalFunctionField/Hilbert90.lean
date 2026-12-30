/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import MathlibExt.FieldTheory.Galois.InfiniteHilbert90

/-!
# Hilbert's theorem 90 for continuous cocycles

Let `K'/K` be a (possibly infinite) Galois extension and `U` an open subgroup of `Gal(K'/K)`. A map
`c` that is nonzero on `U`, satisfies `c (g * h) = c g * g (c h)` for `g` and `h` in `U` and is
equal to `1` on an open subgroup is a coboundary on `U`: some nonzero `β` has `c g = g β / β` for
every `g ∈ U`. This is the locally constant form of Hilbert's theorem 90, read at the fixed field of
`U`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open groupCohomology

-- Hilbert 90. For a Galois extension `K'/K`, a map that satisfies the cocycle relation on an open
-- subgroup `U`, is nonzero on `U` and is equal to `1` on some open subgroup is `g ↦ g β / β` on `U`
-- for some `β ≠ 0`.
theorem exists_eq_smul_div {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsGalois K K']
    {U : Subgroup Gal(K'/K)} (hU : IsOpen (U : Set Gal(K'/K)))
    (c : Gal(K'/K) → K') (hc0 : ∀ g ∈ U, c g ≠ 0)
    (hcoc : ∀ g ∈ U, ∀ h ∈ U, c (g * h) = c g * g (c h))
    {V : Subgroup Gal(K'/K)} (hV : IsOpen (V : Set Gal(K'/K))) (hcV : ∀ g ∈ V, c g = 1) :
    ∃ β : K', β ≠ 0 ∧ ∀ g ∈ U, c g = g β / β := by
  let L := IntermediateField.fixedField U
  have hLU : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen _ hU⟩
  let E := IntermediateField.fixedField (V ⊓ U)
  have hEU : E.fixingSubgroup = V ⊓ U := InfiniteGalois.fixingSubgroup_fixedField
    ⟨V ⊓ U, Subgroup.isClosed_of_isOpen _ (hV.inter hU)⟩
  have : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp (hEU ▸ hV.inter hU)
  have hLE : L ≤ E := IntermediateField.fixedField_le inf_le_right
  have : IsGalois L K' := IsGalois.tower_top_of_isGalois K L K'
  let E' : IntermediateField L K' := IntermediateField.extendScalars hLE
  have : FiniteDimensional L E' := by
    have : FiniteDimensional K E' := (inferInstance : FiniteDimensional K E)
    exact FiniteDimensional.right K L E'
  have hσ (σ : Gal(K'/L)) : σ.restrictScalars K ∈ U := hLU ▸ (L.fixingSubgroupEquiv.symm σ).2
  let f : Gal(K'/L) → K'ˣ := fun σ => Units.mk0 _ (hc0 _ (hσ σ))
  have hf : IsMulCocycle₁ f := by
    intro σ τ
    apply Units.ext
    exact (hcoc _ (hσ σ) _ (hσ τ)).trans (mul_comm _ _)
  have hlc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_exists_open f).mpr fun σ =>
      ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (E'.fixingSubgroup : Set Gal(K'/L)),
        E'.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id),
        show σ⁻¹ * σ ∈ E'.fixingSubgroup by simp, fun τ ht => ?_⟩
    have hv : (σ⁻¹ * τ).restrictScalars K ∈ V ⊓ U := by
      rw [← hEU]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
        (IntermediateField.mem_fixingSubgroup_iff E' _).mp ht x hx
    have h1 : f (σ⁻¹ * τ) = 1 := Units.ext (hcV _ hv.1)
    simpa only [mul_inv_cancel_left, h1, smul_one, one_mul] using hf σ (σ⁻¹ * τ)
  obtain ⟨β, hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant f hf hlc
  refine ⟨β, β.ne_zero, fun g hg => ?_⟩
  let σ := L.fixingSubgroupEquiv ⟨g, hLU.symm ▸ hg⟩
  have h := (congrArg Units.val (hb σ)).symm
  rw [Units.val_div_eq_div_val] at h
  exact h

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
