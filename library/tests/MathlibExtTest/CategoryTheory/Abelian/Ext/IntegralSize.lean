/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.IntegralSize
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

open CategoryTheory Abelian AddCommGrpCat IntegralSize

noncomputable section

local instance : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard _

-- The free and torsion branches really differ. A free abelian group of countably infinite rank has
-- no Ext¹, but choosing the values on all its basis elements makes its integral dual uncountable.
private abbrev F := ℕ →₀ ℤ

example : ¬Countable (F →+ ℤ) ∧ Subsingleton (Ext.{1} (of F) (of ℤ) 1) := by
  have : Projective (of F) := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ F))
    infer_instance
  have hz : Subsingleton (Ext.{1} (of F) (of ℤ) 1) :=
    ⟨fun a b ↦ (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
  refine ⟨fun h ↦ ?_, hz⟩
  have : Module.Finite ℤ F := (finite_iff_countable.{1} F).mpr ⟨h, inferInstance⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℤ))
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) this

-- Add one free summand to ℚ/ℤ. A homomorphism to ℤ is completely determined by the free
-- generator, while Ext¹ is uncountable even though the source is countable.
private abbrev D := AddCircle (1 : ℚ)
private lemma tors (x : D) : IsOfFinAddOrder x := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  have he : addOrderOf (q : D) = q.den := by simpa using
    (AddCircle.addOrderOf_coe_rat (𝕜 := ℚ) (p := 1) (q := q))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, q.den_pos,
    he ▸ (addOrderOf_nsmul_eq_zero (q : D))⟩

example : Countable (D × ℤ) ∧ Countable ((D × ℤ) →+ ℤ) ∧
    ¬Countable (Ext.{1} (of (D × ℤ)) (of ℤ) 1) := by
  have ht (x : D) : IsOfFinAddOrder ((x, 0) : D × ℤ) := by
    obtain ⟨k, hk, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (tors x)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, Prod.ext he (nsmul_zero _)⟩
  have kill (f : (D × ℤ) →+ ℤ) (x : D) : f (x, 0) = 0 :=
    (isOfFinAddOrder_iff_eq_zero _).mp (AddCommGroup.le_comap_torsion f (ht x))
  refine ⟨inferInstance, ?_, fun h ↦ ?_⟩
  · apply Function.Injective.countable (f := fun f : (D × ℤ) →+ ℤ ↦ f (0, 1))
    intro f g he; change f (0, 1) = g (0, 1) at he; ext ⟨x, n⟩
    have en : ((x, n) : D × ℤ) = (x, 0) + n • (0, 1) := by ext <;> simp
    rw [en, map_add, map_add, map_zsmul, map_zsmul, kill, kill, he]
  · have := finite_torsion.{1} (M := D × ℤ)
    have : Finite D := Finite.of_injective (fun x : D ↦
      (⟨(x, 0), ht x⟩ : AddCommGroup.torsion (D × ℤ))) (fun _ _ he ↦ congrArg (·.val.1) he)
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite D) this

-- No torsion at all is needed for the Ext alternative: ℚ has zero integral dual and
-- surjects onto the infinite torsion group ℚ/ℤ, so it cannot be finitely generated.
example : Subsingleton (ℚ →+ ℤ) ∧ ¬Countable (Ext.{1} (of ℚ) (of ℤ) 1) := by
  have vanish (f : ℚ →+ ℤ) (x : ℚ) : f x = 0 := by
    by_contra ne
    let n := (f x).natAbs + 1
    have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have h : (n : ℤ) ∣ f x := ⟨f (x / n), by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]; congr 1; field_simp⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr h)
    change (f x).natAbs + 1 ≤ (f x).natAbs at hle; omega
  have hdual : Subsingleton (ℚ →+ ℤ) := ⟨fun f g ↦ AddMonoidHom.ext fun x ↦
    (vanish f x).trans (vanish g x).symm⟩
  refine ⟨hdual, fun hc ↦ ?_⟩
  have : Module.Finite ℤ ℚ := (finite_iff_countable.{1} ℚ).mpr ⟨inferInstance, hc⟩
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  have : AddGroup.FG D := Module.Finite.iff_addGroup_fg.mp
    (Module.Finite.of_surjective q.toIntLinearMap (QuotientAddGroup.mk'_surjective _))
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite D)
    (AddCommGroup.finite_of_fg_isAddTorsion D tors)

end
