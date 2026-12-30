/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.IntertwinerGroup

/-!
# Evaluation on the inertia piece

The intertwiner group acts on the multiplicity space by precomposition with
the inverse intertwiner and postcomposition with the inertia action. In a finite
group evaluation recovers a simple inertia piece containing the chosen simple
normal type.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

variable {G H : Type} [Group G] [Group H]

section Multiplicity

variable {N : Subgroup G} [N.Normal] (U : FDRep ℂ N) (X : FDRep ℂ (inertia U))

/-- The subrepresentation of linear maps intertwining the actions of the normal subgroup. -/
def maps : Subrepresentation (Representation.linHom (action U) (X.ρ.comp (proj U))) where
  toSubmodule := (Representation.linHom U.ρ (X.ρ.comp (inside U))).invariants
  apply_mem_toSubmodule x f hf := by
    have he := (Representation.mem_linHom_invariants_iff_isIntertwining
      (ρ := U.ρ) (σ := X.ρ.comp (inside U)) f).mp hf
    apply (Representation.mem_linHom_invariants_iff_isIntertwining
      (ρ := U.ρ) (σ := X.ρ.comp (inside U)) _).mpr
    constructor
    intro t v
    change X.ρ (proj U x) (f (action U x⁻¹ (U.ρ t v))) =
      X.ρ (inside U t) (X.ρ (proj U x) (f (action U x⁻¹ v)))
    rw [action_intertwines, he.isIntertwining, MonoidHom.comp_apply, inside_conj,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, map_inv, inv_inv,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The action of the intertwiner group on the space of `N`-equivariant maps
from `U` to the restriction of the inertia representation `X`. -/
def multiplicitySpace : FDRep ℂ (cover U) := FDRep.of (maps U X).toRepresentation

/-- For a representation `U` of a normal subgroup `N` and a representation `X` of its inertia
subgroup, the degree of the multiplicity space equals the dimension of the space of
`N`-equivariant maps from `U` to the restriction of `X`. -/
theorem deg_multiplicitySpace :
    deg (multiplicitySpace U X) = pair (pull (inside U) X) U :=
  (Representation.linHom.invariantsEquivFDRepHom U (pull (inside U) X)).finrank_eq

set_option maxHeartbeats 500000 in
-- Elaborating the tensor action unfolds both the subrepresentation and the inertia action.
private def evalMap :
    Representation.IntertwiningMap
      (Representation.tprod (action U) (maps U X).toRepresentation) (X.ρ.comp (proj U)) where
  toLinearMap := TensorProduct.lift (maps U X).toSubmodule.subtype.flip
  isIntertwining' x := by
    apply TensorProduct.ext' (σ₁₂ := RingHom.id ℂ) (M := ↥U) (N := ↥(maps U X).toSubmodule)
    intro v f
    rw [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.comp_apply, TensorProduct.lift.tmul]
    change X.ρ (proj U x) (f.val (action U x⁻¹ (action U x v))) =
      X.ρ (proj U x) (f.val v)
    rw [Representation.inv_self_apply]

private theorem evaluation_ne (h : 0 < pair (pull (inside U) X) U) :
    evalMap U X ≠ 0 := by
  rw [← deg_multiplicitySpace] at h
  have : Nontrivial (maps U X).toSubmodule :=
    (Module.finrank_pos_iff (M := ↥(multiplicitySpace U X))).mp h
  obtain ⟨f, hf⟩ := exists_ne (0 : (maps U X).toSubmodule)
  intro e
  apply hf
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have he := DFunLike.congr_fun e (TensorProduct.tmul ℂ v f)
  exact he

variable [Finite G] [Simple U]

/-- Let `U` be a simple representation of a normal subgroup of a finite group and `X` a
representation of its inertia subgroup. Each element of the projection kernel acts on the dual of
the multiplicity space by the same scalar as on `U`. -/
theorem dual_scalar : ScalarOn (proj U).ker (scalar U) (contr (multiplicitySpace U X)) := by
  have hs : ScalarOn (proj U).ker (fun x => scalar U x⁻¹) (multiplicitySpace U X) := by
    intro x f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change X.ρ (proj U x.val) (f.val (action U x.val⁻¹ v)) = scalar U x⁻¹ • f.val v
    rw [show proj U x.val = 1 from x.property, map_one, one_apply_eq_self,
      show x.val⁻¹ = (x⁻¹ : (proj U).ker).val from rfl, action_scalar,
      LinearMap.smul_apply, one_apply_eq_self, map_smul]
  simpa only [inv_inv] using hs.dual

/-- If the normal type `U` and the inertia piece `X` are simple, the ambient
group is finite, and `U` occurs in the restriction of `X`, the character of the
tautological representation tensored with the multiplicity space is the
inflated character of `X`. -/
theorem evaluation_char [Simple X] (h : 0 < pair (pull (inside U) X) U) :
    (FDRep.of (action U) ⊗ multiplicitySpace U X).character =
      (pull (proj U) X).character := by
  have : Simple (pull (proj U) X) := simple_pull (proj_surjective U) X
  have hi : Representation.IsIrreducible (X.ρ.comp (proj U) : Representation ℂ (cover U) X) :=
    irreducible_of_simple_fdrep _ (pull (proj U) X)
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero (evalMap U X)).resolve_right
    (evaluation_ne U X h)
  have hd : Module.finrank ℂ (TensorProduct ℂ U (maps U X).toSubmodule) = deg X := by
    rw [Module.finrank_tensorProduct]
    change deg U * deg (multiplicitySpace U X) = _
    rw [deg_multiplicitySpace, mul_comm, ← inertia_deg U X h]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evalMap U X).toLinearMap) hd).mpr hs
  exact Representation.char_iso ((evalMap U X).ofBijective ⟨hinj, hs⟩)

end Multiplicity

/-- For a surjection of finite groups, each simple representation of the
source that is trivial on the kernel is the pullback of a simple representation
of the target. -/
theorem descend [Finite G] [Finite H] {f : G →* H} (hf : Function.Surjective f)
    {V : FDRep ℂ G} [Simple V] (hv : ScalarOn f.ker 1 V) :
    ∃ W : FDRep ℂ H, Simple W ∧ pull f W = V := by
  have hk : f.ker ≤ V.ρ.toHomUnits.ker := by
    intro x hx
    apply Units.ext
    apply LinearMap.ext
    intro v
    exact (hv ⟨x, hx⟩ v).trans (one_smul ℂ v)
  let g := f.liftOfRightInverseAux (Function.surjInv hf) (Function.rightInverse_surjInv hf)
    V.ρ.toHomUnits hk
  let ρ : Representation ℂ H V := (Units.coeHom _).comp g
  have he : ρ.comp f = V.ρ := by
    ext x v
    change (Units.val (g (f x))) v = _
    rw [show g (f x) = V.ρ.toHomUnits x from
      f.liftOfRightInverseAux_comp_apply _ _ _ _ _, MonoidHom.coe_toHomUnits]
  have he' : pull f (FDRep.of ρ) = V := by
    unfold pull
    rw [FDRep.of_ρ', he]
    rfl
  refine ⟨FDRep.of ρ, (FDRep.simple_iff_end_is_rank_one _).mpr ?_, he'⟩
  change pair (FDRep.of ρ) (FDRep.of ρ) = 1
  rw [← pair_pull hf, he', pair_self]

end SimplyReducible
