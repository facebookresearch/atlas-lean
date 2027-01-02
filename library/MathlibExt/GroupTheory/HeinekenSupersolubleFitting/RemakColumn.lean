/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakCentralLine

/-!
# Normalizing the diagonal of a sheared coordinate embedding
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key (PQ toPQ)
open Subgroup hiding commutator
variable {ι : Type*} [DecidableEq ι]
/-- The map from input coordinate `i` to output coordinate `j` induced by an automorphism. -/
abbrev entry (e : MulAut (V ι)) (i j : ι) :=
  ((Pi.evalMonoidHom (fun _ : ι => PQ) j).comp e.toMonoidHom).comp (embed i)

private theorem pair_cen {x y : PQ} (h : factorCenterProjection x = factorCenterProjection y) :
    ab x = ab y := by
  have hz : x⁻¹ * y ∈ center PQ := (QuotientGroup.eq_one_iff _).mp
    (by change factorCenterProjection (_ * _) = 1; rw [map_mul, map_inv, h, inv_mul_cancel])
  have hh : x⁻¹ * y ∈ ab.ker := Group.Abelianization.commutator_le_ker ab (center_le_derived hz)
  change ab (x⁻¹ * y) = 1 at hh
  rw [map_mul, map_inv, inv_mul_eq_one] at hh; exact hh

/-- The diagonal coordinate of a central shear maps onto `PQ`. -/
theorem diag_onto (e : shears ι) (i : ι) : Function.Surjective (entry e.val i i) := by
  have he (x : PQ) : ab (entry e.val i i x) = ab x := pair_cen ((e.property (embed i x) i).trans
    (congrArg factorCenterProjection (Pi.mulSingle_eq_same (M := fun _ : ι => PQ) i x)))
  let p := entry e.val i i (toPQ b)
  let v := entry e.val i i (toPQ c)
  have hb : b₀ p = 2 ∧ t₀ p = 0 := Prod.mk.inj (congrArg Multiplicative.toAdd (he (toPQ b)))
  have hc : b₀ v = 0 ∧ t₀ v = 1 := Prod.mk.inj (congrArg Multiplicative.toAdd (he (toPQ c)))
  exact MonoidHom.range_eq_top.mp (generate_of_det _ ⟨toPQ b, rfl⟩ ⟨toPQ c, rfl⟩
    (show det p v ≠ 0 by
      rw [det, hb.1, hb.2, hc.1, hc.2, mul_one, zero_mul, sub_zero]
      decide))

/-- The diagonal coordinate map of a shear, regarded as an automorphism of `PQ`. -/
noncomputable def diag (e : shears ι) (i : ι) : MulAut PQ := MulEquiv.ofBijective (entry e.val i i)
  ⟨Finite.injective_iff_surjective.mpr (diag_onto e i), diag_onto e i⟩

/-- The sheared coordinate embedding normalized to be the identity in its own coordinate. -/
noncomputable def column (e : shears ι) (i : ι) : PQ →* V ι :=
  e.val.toMonoidHom.comp ((embed i).comp (diag e i).symm.toMonoidHom)

/-- The normalized column has its original input in its diagonal coordinate. -/
theorem column_same (e : shears ι) (i : ι) (x : PQ) : column e i x i = x :=
    (diag e i).apply_symm_apply x

/-- Every off-diagonal entry of a normalized column is central in `PQ`. -/
theorem column_other (e : shears ι) {i j : ι} (h : j ≠ i) (x : PQ) :
    column e i x j ∈ center PQ := by
  apply (QuotientGroup.eq_one_iff _).mp
  have hh := e.property (embed i ((diag e i).symm x)) j
  change factorCenterProjection (column e i x j) = factorCenterProjection (Pi.mulSingle (M :=
    fun _ : ι => PQ) i ((diag e i).symm x) j) at hh
  rwa [Pi.mulSingle_eq_of_ne h, map_one] at hh

/-- Normalizing the diagonal leaves the image of the sheared coordinate axis unchanged. -/
theorem column_range (e : shears ι) (i : ι) :
    (column e i).range = (axis i).map e.val.toMonoidHom := by
  rw [column, MonoidHom.range_comp, MonoidHom.range_comp,
    show (diag e i).symm.toMonoidHom.range = ⊤ from
    MonoidHom.range_eq_top.mpr (diag e i).symm.surjective, Subgroup.map_top]

end HeinekenWitness.Remak
