/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Values of a unitary coefficient at a fixed unit vector -/

open Module Set
open scoped InnerProductSpace ComplexConjugate

namespace LinearIsometryEquiv

/-- **A diagonal coefficient of a varying unitary operator fills the closed unit disc.**
Fix a unit vector $v$ in a finite-dimensional real or complex inner product space of dimension
at least two. As $U$ varies over all surjective linear isometries, the attainable scalars
$\langle Uv,v\rangle$ are precisely those of absolute value at most one: the interval $[-1,1]$
over the reals and the closed unit disc over the complex numbers.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7D, Exercise 14, p. 269](https://linear.axler.net/LADR4e.pdf#page=283), for real or complex
inner product spaces of dimension at least two. -/
public theorem exists_inner_apply_self_eq_iff {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (hd : 2 ≤ finrank K E) {v : E}
    (hv : ‖v‖ = 1) (b : K) : (∃ U : E ≃ₗᵢ[K] E, ⟪U v, v⟫_K = b) ↔ ‖b‖ ≤ 1 := by
  classical
  constructor
  · rintro ⟨U, rfl⟩; simpa [U.norm_map, hv] using norm_inner_le_norm (𝕜 := K) (U v) v
  · intro hb
    let n := finrank K E
    let i : Fin n := ⟨0, by dsimp [n]; omega⟩
    let j : Fin n := ⟨1, hd⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
    -- Extend a singleton, retaining the same first index for both bases.
    have first (z : E) (hz : ‖z‖ = 1) : ∃ B : OrthonormalBasis (Fin n) K E, B i = z := by
      let s : Set (Fin n) := {i}
      let g : Fin n → E := fun _ => z
      have : Subsingleton s := inferInstanceAs (Subsingleton ({i} : Set (Fin n)))
      have hg : Orthonormal K (s.domRestrict g) := orthonormal_subsingleton_iff.mpr fun _ => hz
      obtain ⟨B, hB⟩ := hg.exists_orthonormalBasis_extension_of_card_eq (by simp [n])
      exact ⟨B, hB i (mem_singleton i)⟩
    obtain ⟨A, hA⟩ := first v hv
    let w := A j
    have hw : ‖w‖ = 1 := A.norm_eq_one j
    have hvw : ⟪v, w⟫_K = 0 := hA ▸ A.inner_eq_zero hij
    have hwv : ⟪w, v⟫_K = 0 := hA ▸ A.inner_eq_zero hij.symm
    let r := Real.sqrt (1 - ‖b‖ ^ 2)
    have hr : r ^ 2 = 1 - ‖b‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg b])
    let y := conj b • v + (r : K) • w
    have hy : ‖y‖ = 1 := by
      have horth : ⟪conj b • v, (r : K) • w⟫_K = 0 := by
        rw [inner_smul_left, inner_smul_right, hvw, mul_zero, mul_zero]
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
      simp only [norm_smul, RCLike.norm_conj, RCLike.norm_ofReal, hv, hw, mul_one,
        abs_of_nonneg hr₀] at hp
      change ‖y‖ * ‖y‖ = _ at hp
      nlinarith [norm_nonneg y]
    obtain ⟨B, hB⟩ := first y hy
    refine ⟨A.equiv B (Equiv.refl _), ?_⟩
    have hmaps : A.equiv B (Equiv.refl _) v = y := by rw [← hA, A.equiv_apply_basis]; exact hB
    rw [hmaps]; simp [y, inner_add_left, inner_smul_left, hwv, hv]

end LinearIsometryEquiv
