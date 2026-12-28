/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.ConePairing
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.Triangular

/-!
# The invertible pivot block of the cone boundary

Project the boundary of an upper cube onto the lower cells. Only its paired
one face can have a nonzero coefficient at the same or higher rank. Its
coefficient is one, so the block is an isomorphism over the integers.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical

open ThompsonPositive

/-- Insert the upper-cell coordinates. -/
def upIn (n : ℕ) : (Upper n →₀ ℤ) →ₗ[ℤ] ConeChains (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ Subtype.val

/-- Read the coordinates of the pivot cells. -/
def lowOut (n : ℕ) : ConeChains n →ₗ[ℤ] (Upper n →₀ ℤ) :=
  Finsupp.lcomapDomain pivot (pivot_injective n)

/-- The block from upper cells to their matched lower cells. -/
def coneBlock (n : ℕ) : (Upper n →₀ ℤ) →ₗ[ℤ] (Upper n →₀ ℤ) :=
  (lowOut n).comp ((coneBoundary n).comp (upIn n))

private theorem nonzero_one_ne {n : ℕ} (u v : Upper n) {k : Fin (n + 1)} (hk : k ≠ 0) :
    coneFace k true u.val ≠ pivot v := by
  cases n with
  | zero => exact False.elim (hk (Fin.ext (by omega)))
  | succ n =>
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
    intro e
    apply pivot_not_upper v
    rw [← e]
    intro j hj
    change j ∈ normalForm (gen (u.val.1 i.succ + i.succ.val) * u.val.2) at hj
    rw [normalForm_gen_mul] at hj
    change u.val.1 (i.succ.succAbove 0) ≤ j
    rw [Fin.succ_succAbove_zero]
    exact lower_prepend ((u.val.1.monotone (Fin.zero_le _)).trans (Nat.le_add_right _ _))
      u.property j hj

private theorem zero_ne {n : ℕ} (u v : Upper n) (k : Fin (n + 1))
    (h : (normalForm u.val.2).length ≤ (normalForm v.val.2).length) :
    coneFace k false u.val ≠ pivot v := by
  intro e
  have he := congrArg (fun c : ConeCell n ↦ (normalForm c.2).length) e
  change (normalForm u.val.2).length = (normalForm (pivot v).2).length at he
  rw [pivot_normal, List.length_cons] at he
  omega

private theorem block_coeff {n : ℕ} (u v : Upper n)
    (h : (normalForm u.val.2).length ≤ (normalForm v.val.2).length) [DecidableEq (Upper n)] :
    coneBlock n (Finsupp.single u 1) v = if u = v then 1 else 0 := by
  classical
  change coneBoundary n (Finsupp.mapDomain _ (Finsupp.single u 1)) (pivot v) = _
  rw [Finsupp.mapDomain_single]
  simp only [coneBoundary, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · change (-1 : ℤ) ^ 0 * (Finsupp.single (pivot u) 1 (pivot v) -
      Finsupp.single (coneFace 0 false u.val) 1 (pivot v)) = _
    simp [Finsupp.single_apply, zero_ne u v 0 h, (pivot_injective n).eq_iff]
  · intro k _ hk
    simp [nonzero_one_ne u v hk, zero_ne u v k h]
  · simp

/-- The integral pivot block is invertible in every degree. -/
theorem coneBlock_bijective (n : ℕ) : Function.Bijective (coneBlock n) := by
  classical
  apply ThompsonMorse.triangular_bijective (fun u : Upper n ↦ (normalForm u.val.2).length)
  · intro u; simpa using block_coeff u u (le_refl _)
  · intro u v huv h; simpa [huv] using block_coeff u v h

end ThompsonCubical
