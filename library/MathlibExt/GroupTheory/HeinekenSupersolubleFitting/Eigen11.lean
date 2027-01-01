/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Field.ZMod

/-!
# An eigenvector for an automorphism of exponent five on an elementary eleven-group
-/

@[expose] public section

namespace HeinekenWitness.Key

open Module Polynomial
open scoped Polynomial
private instance instElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- A fifth-order operator on a nontrivial elementary abelian eleven-group has an eigenvector,
written multiplicatively. -/
theorem multiplicative_eigenvector {N : Type*} [CommGroup N] [Finite N] [Nontrivial N]
    (eleven : ∀ x : N, x ^ 11 = 1) (a : MulAut N) (ha : a ^ 5 = 1) :
    ∃ (m : ℕ) (v : N), v ≠ 1 ∧ a v = v ^ m := by
  let instModule : Module (ZMod 11) (Additive N) := AddCommGroup.zmodModule eleven
  let instFiniteModule : Module.Finite (ZMod 11) (Additive N) := Module.Finite.of_finite
  let f : End (ZMod 11) (Additive N) := a.toMonoidHom.toAdditive.toZModLinearMap 11
  have hp (n : ℕ) (v : N) : (f ^ n) (Additive.ofMul v) = Additive.ofMul ((a ^ n) v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => exact ih (a v)
  have h5 : f ^ 5 = 1 := LinearMap.ext fun v => (hp 5 v.toMul).trans (by rw [ha]; rfl)
  have h11 : f ^ 11 = f := by
    change f ^ (5 * 2 + 1) = f
    rw [pow_add, pow_mul, h5]; simp
  have hi : IsIntegral (ZMod 11) f := Algebra.IsIntegral.isIntegral f
  have hd : (minpoly (ZMod 11) f) ∣ (X ^ 11 - X : (ZMod 11)[X]) := by
    apply minpoly.dvd
    simp [h11]
  have hs := (Polynomial.splits_X_pow_char_sub_X (ZMod 11) 11).of_dvd
    (Polynomial.X_pow_sub_X_ne_zero (by decide : 1 < 11)) hd
  obtain ⟨k, hk⟩ := hs.exists_eval_eq_zero (ne_of_gt (minpoly.degree_pos hi))
  obtain ⟨v, hv, hne⟩ := (Module.End.hasEigenvalue_of_isRoot hk).exists_hasEigenvector
  refine ⟨k.val, v.toMul, hne, ?_⟩
  have hval := Module.End.mem_eigenspace_iff.mp hv
  have hscalar : k • v = k.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 11), ZMod.natCast_zmod_val]
  exact congrArg Additive.toMul (hval.trans hscalar)

end HeinekenWitness.Key
