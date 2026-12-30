/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod

/-!
# Johnson's presentation with exponent fifteen

We let the generators act on sixteen copies of `ℤ`. On the indices, `a` rotates the first
fifteen copies and `b` fixes copy zero. To lift the permutation action, let `a` preserve heights
and let `b` translate by an amount depending on the starting copy. The relation `ab = b³a³`
then asks for the height change on one `b`-step to equal the sum on three `b`-steps starting
after three `a`-steps. The table below solves these linear equations with a unit translation
on copy zero, so the powers of `b` are distinct.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-00700462` (`KOU-8.10`)), CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.JohnsonPresentationsInfiniteKourovka8Problem10Wanted

/-- The group `⟨a, b | aⁿ = 1, ab = b³a³⟩`, with `a = of 0` and `b = of 1`. -/
public abbrev johnsonGroup (n : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ n,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 ^ 3 * FreeGroup.of 0 ^ 3)⁻¹} :
      Set (FreeGroup (Fin 2)))

/-- Kourovka 8.10 (D. L. Johnson), case `n = 15`: `⟨a, b | a¹⁵ = 1, ab = b³a³⟩` is infinite. -/
@[expose] public def johnsonGroupFifteenInfinite : Prop := Infinite (johnsonGroup 15)

private def rotate : Equiv.Perm (Fin 16) where
  toFun := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 15]
  invFun := ![14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15]
  left_inv := by decide
  right_inv := by decide

private def shuffle : Equiv.Perm (Fin 16) where
  toFun := ![0, 2, 15, 8, 13, 1, 4, 11, 5, 3, 7, 12, 14, 9, 6, 10]
  invFun := ![0, 5, 1, 9, 6, 8, 14, 10, 3, 13, 15, 7, 11, 4, 12, 2]
  left_inv := by decide
  right_inv := by decide

private def shift : Fin 16 → ℤ := ![1, 1, -4, 3, 5, -1, 1, 1, -1, -1, -1, 1, 3, -3, -5, 0]

private def a : Equiv.Perm (Fin 16 × ℤ) := rotate.prodCongr (Equiv.refl ℤ)

private def b : Equiv.Perm (Fin 16 × ℤ) := shuffle.prodShear fun i ↦ Equiv.addRight (shift i)

private theorem a_pow : a ^ 15 = 1 := by
  have h : ∀ i : Fin 16, (rotate ^ 15) i = i := by decide
  apply Equiv.ext
  rintro ⟨i, z⟩
  have hpow (n : ℕ) : (a ^ n) (i, z) = ((rotate ^ n) i, z) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ']; rfl
  rw [hpow, h, Equiv.Perm.one_apply]

private theorem ab_eq : a * b = b ^ 3 * a ^ 3 := by
  have h : ∀ i : Fin 16, let j := (rotate ^ 3) i
    rotate (shuffle i) = (shuffle ^ 3) j ∧
      shift i = shift j + (shift (shuffle j) + shift (shuffle (shuffle j))) := by decide
  apply Equiv.ext
  rintro ⟨i, z⟩
  let j := (rotate ^ 3) i
  change (rotate (shuffle i), z + shift i) =
    ((shuffle ^ 3) j, z + shift j + shift (shuffle j) + shift (shuffle (shuffle j)))
  rw [(h i).1, (h i).2, add_assoc, add_assoc]

/-- **Johnson's group with n = 15 is infinite.**
The group $\langle a, b \mid a^{15} = 1,\ ab = b^3a^3 \rangle$ is infinite.

Source: *Unsolved Problems in Group Theory: The Kourovka Notebook*, 21st issue,
Problem 8.10 (D. L. Johnson), case $n = 15$ (not read; unverified).
See also D. J. Seal, *The orders of the Fibonacci groups* (1982) (not read; unverified),
and M. I. Prishchepov, *Asphericity, atorisity and symmetrically presented groups*
(1995) (not read; unverified).
-/
public theorem johnsonGroupFifteenInfinite_holds : johnsonGroupFifteenInfinite := by
  let ρ : johnsonGroup 15 →* Equiv.Perm (Fin 16 × ℤ) :=
    PresentedGroup.toGroup (f := ![a, b]) (by
      rintro r (rfl | hr)
      · rw [map_pow, FreeGroup.lift_apply_of]
        exact a_pow
      · rw [Set.mem_singleton_iff] at hr
        subst r
        simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
        exact ab_eq)
  let y : johnsonGroup 15 := PresentedGroup.of 1
  have hy : ρ y = b := PresentedGroup.toGroup.of _
  have orbit (n : ℕ) : ρ (y ^ n) (0, 0) = (0, (n : ℤ)) := by
    induction n with
    | zero => rw [pow_zero, map_one, Equiv.Perm.one_apply]; rfl
    | succ n ih =>
      rw [pow_succ' y n, map_mul, Equiv.Perm.mul_apply, ih, hy]
      rfl
  refine Infinite.of_injective (fun n : ℕ ↦ y ^ n) ?_
  intro m n h
  have he := (orbit m).symm.trans ((congrArg (fun g ↦ ρ g (0, 0)) h).trans (orbit n))
  exact Int.ofNat_inj.mp (congrArg Prod.snd he)

end MathlibExt.GroupTheory.JohnsonPresentationsInfiniteKourovka8Problem10Wanted
