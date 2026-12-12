/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Detection
import MathlibExt.Algebra.Category.ModuleCat.RationalQuotientTor.Residues
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits ModuleCat.RationalQuotientTor
open scoped TensorProduct
noncomputable section
namespace RationalQuotientTests

example : coefficientRow.ShortExact := coefficient_exact
example (r : ℚ) : modInt r = 0 ↔ ∃ z : ℤ, (z : ℚ) = r := by
  change (r : AddCircle (1 : ℚ)) = 0 ↔ _; rw [AddCircle.coe_eq_zero_iff]; simp

example (A : ModuleCat.{0} ℤ) (a : A) : a ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ a ∈ Submodule.torsion ℤ A :=
  tmul_one_zero_iff A a
example (A : ModuleCat.{0} ℤ) : Function.Injective (boundary A) := boundary_injective A
example (A : ModuleCat.{0} ℤ) : (boundary A).hom.range = Submodule.torsion ℤ A := range_boundary A
example (A B : ModuleCat.{0} ℤ) (f : A ⟶ B) (x) :
    (torsionEquiv B
      (((Tor (ModuleCat.{0} ℤ) 1).map f).app (ModuleCat.of ℤ (AddCircle (1 : ℚ))) x)).val =
      f (torsionEquiv A x).val := map_torsion ..

example : IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (ModuleCat.of ℤ (AddCircle (1 : ℚ)))) := (single_test _).mpr (by infer_instance)
example (B : ModuleCat.{0} ℤ) : IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℚ)).obj B) :=
  (all_coefficients _).mp (by infer_instance) B
example : addOrderOf (generator 6) = 6 := generator_order 6
example : cyclic 7 (generator 7) = 1 := (cyclic 7).apply_symm_apply 1

example (G : Type) [AddCommGroup G] (x) :
    (additiveTorsion G x).val = boundary (ModuleCat.of ℤ G) x := additiveTorsion_val _

example (A : ModuleCat.{0} ℤ) (z : Submodule.torsion ℤ A) :
    boundary A ((torsionEquiv A).symm z) = z.val :=
  congrArg Subtype.val ((torsionEquiv A).apply_symm_apply z)

-- A non-injective map, reduction from six to three, sends the marked class to the positive
-- generator in the smaller group, not to twice that generator.
private def reduce : ModuleCat.of ℤ (ZMod 6) ⟶ ModuleCat.of ℤ (ZMod 3) :=
  ModuleCat.ofHom (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.toIntLinearMap
example : ((Tor (ModuleCat.{0} ℤ) 1).map reduce).app (ModuleCat.of ℤ (AddCircle (1 : ℚ)))
    (generator 6) = generator 3 := by
  apply (cyclic 3).injective; rw [cyclic_read, generator_map, AddEquiv.apply_symm_apply]; decide

-- A map in the opposite direction uses a negative multiple: 1 modulo three goes to -2
-- modulo six. Reading the ordinary coefficient boundary distinguishes the sign.
private def negTwo : ModuleCat.of ℤ (ZMod 3) ⟶ ModuleCat.of ℤ (ZMod 6) :=
  ModuleCat.ofHom (ZMod.lift 3 ⟨zmultiplesHom (ZMod 6) (-2), by decide⟩).toIntLinearMap
example : cyclic 6 (((Tor (ModuleCat.{0} ℤ) 1).map negTwo).app
    (ModuleCat.of ℤ (AddCircle (1 : ℚ))) (generator 3)) = 4 := by
  rw [cyclic_read, generator_map]
  change (ZMod.lift 3 ⟨zmultiplesHom (ZMod 6) (-2), by decide⟩) (1 : ZMod 3) = 4
  rw [← Int.cast_one (R := ZMod 3), ZMod.lift_coe]; decide

-- A concrete mixed group: only the finite coordinate can be lifted to a Tor class.
example (x : ℤ × ZMod 4) :
    (∃! v, boundary (ModuleCat.of ℤ (ℤ × ZMod 4)) v = x) ↔ x.1 = 0 := by
  rw [existsUnique_class, isOfFinAddOrder_iff_zsmul_eq_zero]; constructor
  · rintro ⟨n, hn, he⟩
    have hc : n * x.1 = 0 := congrArg Prod.fst he
    exact (mul_eq_zero.mp hc).resolve_left hn
  · intro h; refine ⟨4, by decide, Prod.ext ?_ ?_⟩
    · change (4 : ℤ) * x.1 = 0; simp [h]
    · change (4 : ℤ) • x.2 = 0; rw [zsmul_eq_mul]; change (4 : ZMod 4) * x.2 = 0
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul]

example : addOrderOf (self.symm (((-6 / 15 : ℚ) : AddCircle (1 : ℚ)))) = 5 := by
  rw [denominator]; norm_num
example : addOrderOf (self.symm ((3 : ℚ) : AddCircle (1 : ℚ))) = 1 := by rw [denominator]; norm_num

end RationalQuotientTests
