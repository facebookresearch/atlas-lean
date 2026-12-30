/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.FreeGroup.FreeFactor
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for finitely generated subgroups of free groups as free factors
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.FreeFactor

open _root_.FreeGroup (of lift)
open scoped commutatorElement

/- Killing the complement gives a retraction of the subgroup of finite index onto the given one. -/
private theorem exists_retraction {F : Type*} [Group F] {H K L : Subgroup F} {hHK : H ≤ K}
    {hLK : L ≤ K} (h : Function.Bijective
      (Monoid.Coprod.lift (Subgroup.inclusion hHK) (Subgroup.inclusion hLK))) :
    ∃ r : K →* H, ∀ x : H, r (Subgroup.inclusion hHK x) = x := by
  let e := MulEquiv.ofBijective _ h
  refine ⟨Monoid.Coprod.fst.comp e.symm.toMonoidHom, fun x => ?_⟩
  have hx : e.symm (Subgroup.inclusion hHK x) = Monoid.Coprod.inl x := e.injective (by simp [e])
  simp [hx]

private theorem fg_zpowers {F : Type*} [Group F] (g : F) : (Subgroup.zpowers g).FG :=
  Subgroup.isMulFG_iff.mpr ⟨{g}, by simp [Subgroup.zpowers_eq_closure]⟩

/- The square of a generator generates a free factor of a subgroup of finite index, but not of the
whole group: there is no retraction, since the generator would go to a square root. -/
example : ∃ K L : Subgroup (FreeGroup (Fin 2)), K.FiniteIndex ∧ K ≠ ⊤ ∧
    ∃ (hHK : Subgroup.zpowers (of 0 ^ 2) ≤ K) (hLK : L ≤ K), Function.Bijective
      (Monoid.Coprod.lift (Subgroup.inclusion hHK) (Subgroup.inclusion hLK)) := by
  obtain ⟨K, L, hK, hHK, hLK, h⟩ := IsFreeGroup.exists_finiteIndex_bijective_lift
    (fg_zpowers (of (0 : Fin 2) ^ 2))
  refine ⟨K, L, hK, ?_, hHK, hLK, h⟩
  rintro rfl
  obtain ⟨r, hr⟩ := exists_retraction h
  obtain ⟨n, hn⟩ := (r ⟨of 0, trivial⟩).property
  have h2 : (r ⟨of 0, trivial⟩ ^ 2).val = of 0 ^ 2 := by
    rw [← map_pow]
    exact congrArg Subtype.val (hr ⟨of 0 ^ 2, Subgroup.mem_zpowers _⟩)
  rw [Subgroup.coe_pow, ← hn] at h2
  have h3 := congrArg (fun x => (lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) x).toAdd) h2
  simp only [map_pow, map_zpow, _root_.FreeGroup.lift_apply_of, toAdd_pow, toAdd_zpow, toAdd_ofAdd,
    smul_eq_mul, nsmul_eq_mul] at h3
  omega

/- The rank may be infinite. -/
example : ∃ K L : Subgroup (FreeGroup ℕ), K.FiniteIndex ∧
    ∃ (hHK : Subgroup.zpowers ⁅of 0, of 1⁆ ≤ K) (hLK : L ≤ K), Function.Bijective
      (Monoid.Coprod.lift (Subgroup.inclusion hHK) (Subgroup.inclusion hLK)) :=
  IsFreeGroup.exists_finiteIndex_bijective_lift (fg_zpowers _)

end MathlibExtTest.GroupTheory.FreeGroup.FreeFactor
