/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizer of the elementary subgroup

Over any ring, in finite rank at least two, the centralizer of the elementary subgroup
consists exactly of the scalar matrices whose coefficients are central units.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R]

/-- In finite rank at least two, an invertible matrix centralizes the elementary subgroup
if and only if it is scalar with a coefficient that is a central unit of the ring. -/
theorem mem_centralizer_elementarySubgroup_iff [Nontrivial n] (g : GL n R) :
    g ∈ Subgroup.centralizer (elementarySubgroup n R : Set (GL n R)) ↔
      ∃ u : Rˣ, (∀ a : R, Commute (u : R) a) ∧
        (g : Matrix n n R) = Matrix.scalar n (u : R) := by
  constructor
  · intro hg
    have hsingle (i j : n) (hij : i ≠ j) (a : R) :
        Commute (g : Matrix n n R) (Matrix.single i j a) := by
      have h := Subgroup.mem_centralizer_iff.mp hg _
        (elementary_mem_elementarySubgroup i j hij a)
      have hm := congrArg (fun x : GL n R => (x : Matrix n n R)) h.symm
      change (g : Matrix n n R) * (1 + Matrix.single i j a) =
        (1 + Matrix.single i j a) * (g : Matrix n n R) at hm
      exact add_left_cancel (by simpa only [mul_add, add_mul, mul_one, one_mul] using hm)
    obtain ⟨r, hr⟩ : (g : Matrix n n R) ∈ Set.range (Matrix.scalar n) :=
      Matrix.mem_range_scalar_iff_commute_single.mpr fun i j hij => (hsingle i j hij 1).symm
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    have hcentral (a : R) : Commute r a := by
      change r * a = a * r
      have h := (hsingle i j hij a).eq
      rw [← hr] at h
      simpa only [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
        Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
        congrArg (fun m : Matrix n n R => m i j) h
    have hright : r * g.inv i i = 1 := by
      have h := g.val_inv
      change (g : Matrix n n R) * g.inv = 1 at h
      rw [← hr] at h
      simpa [Matrix.scalar, Matrix.diagonal_mul] using
        congrArg (fun m : Matrix n n R => m i i) h
    have hleft : g.inv i i * r = 1 := by
      have h := g.inv_val
      change g.inv * (g : Matrix n n R) = 1 at h
      rw [← hr] at h
      simpa [Matrix.scalar, Matrix.mul_diagonal] using
        congrArg (fun m : Matrix n n R => m i i) h
    exact ⟨⟨r, g.inv i i, hright, hleft⟩, hcentral, hr.symm⟩
  · rintro ⟨u, hu, hg⟩
    rw [Subgroup.mem_centralizer_iff]
    intro x _
    apply Units.ext
    change (x : Matrix n n R) * (g : Matrix n n R) =
      (g : Matrix n n R) * (x : Matrix n n R)
    rw [hg]
    exact (Matrix.scalar_commute _ hu _).eq.symm

end Matrix.GeneralLinearGroup
