/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Pairing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Physlib.Relativity.LorentzGroup.Rotations
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotations and non-isometric boosts

The time axis detects the distinction between unitary and positive Hermitian spin matrices.

## i. Overview

The unit time vector corresponds to the identity matrix. A unitary spin transformation
fixes it, so Physlib's rotation equivalence gives a spatial rotation. Conversely, the
Minkowski pairing of two distinct normalized rays determines the product of their time
factors from their angular dot product. Testing three directions shows that an isometry
has time-time entry one. A positive definite spin matrix must then be the identity.

## ii. Key results

- `unitary_action` realizes the action of a unitary spin matrix by one spatial rotation.
- `posDef_changes_dot` detects a change of angular separation for every nonidentity
  positive definite spin matrix.

## iii. Table of contents

- A. Fixing the time axis
- B. The three-direction test
- C. Positive definite spin matrices

## iv. References

- Physlib, `LorentzGroup.ofSpecialOrthogonal` in
  `Physlib.Relativity.LorentzGroup.Rotations`.
- [B. Oblak, *From the Lorentz group to the celestial sphere*
  (v3, §4.3.1, p. 47, (4.9))][oblak1508celestialv3] illustrates a boost.
  The three-direction test and the general non-isometry argument are derived here.
-/

namespace LorentzGroup.CelestialSphere

open Matrix
open scoped MatrixGroups ComplexOrder

/-! ## A. Fixing the time axis -/

private lemma X_time : X (ray 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X, ray]

private lemma rotation (L : restricted 3) (ht : L.1.1 (.inl 0) (.inl 0) = 1) :
    ∃ R : specialOrthogonalGroup (Fin 3) ℝ,
      ∀ v : Fin 3 → ℝ, L.1.1 *ᵥ ray v = ray (R.1 *ᵥ v) := by
  let U : Rotations 3 := ⟨L.1, (mem_rotations_iff L.1).mpr ⟨ht, L.2.1⟩⟩
  let R := ofSpecialOrthogonal.symm U
  have h : L.1.1 = fromBlocks 1 0 0 R.1 :=
    congrArg (fun g : Rotations 3 => g.1.1) (ofSpecialOrthogonal.apply_symm_apply U).symm
  refine ⟨R, fun v => ?_⟩
  rw [h, fromBlocks_mulVec]
  simp [ray, Function.comp_def]

/-- If the spin matrix acts on events by Hermitian conjugation and its Lorentz image
sends every future ray to a positive multiple of the ray at `f p`, then unitarity
identifies `f` with the restriction of a single proper spatial rotation. -/
public lemma unitary_action (A : SL(2, ℂ)) (L : restricted 3) (f : Sky → Sky)
    (hx : ∀ k : Event, X (L.1.1 *ᵥ k) = A.1 * X k * A.1ᴴ)
    (hf : ∀ p : Sky, ∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (f p).val)
    (hu : A.1 ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ R : specialOrthogonalGroup (Fin 3) ℝ, ∀ p : Sky, (f p).val = R.1 *ᵥ p.val := by
  have he : L.1.1 *ᵥ ray 0 = ray 0 := by
    apply X_injective
    rw [hx, X_time, mul_one]
    exact mem_unitaryGroup_iff.mp hu
  have ht : L.1.1 (.inl 0) (.inl 0) = 1 := by
    simpa [mulVec, dotProduct, ray, Fintype.sum_sum_type] using congrFun he (.inl 0)
  obtain ⟨R, hR⟩ := rotation L ht
  refine ⟨R, fun p => ?_⟩
  obtain ⟨r, _, hr⟩ := hf p
  rw [hR] at hr
  have h1 : 1 = r := by simpa [ray] using congrFun hr (.inl 0)
  rw [← h1, one_smul] at hr
  exact funext fun i => (congrFun hr (.inr i)).symm

/-! ## B. The three-direction test -/

private lemma time_entry (L : restricted 3) (f : Sky → Sky)
    (hf : ∀ p : Sky, ∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (f p).val)
    (hdot : ∀ p q : Sky, (f p).val ⬝ᵥ (f q).val = p.val ⬝ᵥ q.val) :
    L.1.1 (.inl 0) (.inl 0) = 1 := by
  choose r hr he using hf
  have pair (p q : Sky) (h : p.val ⬝ᵥ q.val ≠ 1) : r p * r q = 1 := by
    have hp := lorentz_pairing L (ray p.val) (ray q.val)
    dsimp only at hp
    rw [he, he] at hp
    change r p * 1 * (r q * 1) - (r p • (f p).val) ⬝ᵥ (r q • (f q).val) =
      1 * 1 - p.val ⬝ᵥ q.val at hp
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot] at hp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
    linear_combination hp
  let a : Sky := ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_succ]⟩
  let b : Sky := ⟨![-1, 0, 0], by simp [dotProduct, Fin.sum_univ_succ]⟩
  let d : Sky := ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_succ]⟩
  have hab := pair a b (by norm_num [a, b, dotProduct, Fin.sum_univ_succ])
  have had := pair a d (by simp [a, d, dotProduct, Fin.sum_univ_succ])
  have hbd := pair b d (by simp [b, d, dotProduct, Fin.sum_univ_succ])
  have heq := mul_right_cancel₀ (hr d).ne' (had.trans hbd.symm)
  rw [← heq] at hab
  have ha : r a = 1 := by nlinarith [hr a]
  have hsum : r a + r b = 2 * L.1.1 (.inl 0) (.inl 0) := by
    have time (p : Sky) : r p = (L.1.1 *ᵥ ray p.val) (.inl 0) := by
      rw [he]
      simp [ray]
    rw [time, time]
    simp [a, b, mulVec, dotProduct, ray, Fintype.sum_sum_type, Fin.sum_univ_succ]
    ring
  linarith

/-! ## C. Positive definite spin matrices -/

/-- For an event action by conjugation inducing `f` on all future rays, a positive
definite spin matrix distinct from the identity changes some pair's spatial dot product.
This detects non-isometry without a choice of boost axis. -/
public lemma posDef_changes_dot (A : SL(2, ℂ)) (L : restricted 3) (f : Sky → Sky)
    (hx : ∀ k : Event, X (L.1.1 *ᵥ k) = A.1 * X k * A.1ᴴ)
    (hf : ∀ p : Sky, ∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (f p).val)
    (ha : A.1.PosDef) (hne : A ≠ 1) :
    ∃ p q : Sky, (f p).val ⬝ᵥ (f q).val ≠ p.val ⬝ᵥ q.val := by
  by_contra! hdot
  obtain ⟨R, hR⟩ := rotation L (time_entry L f hf hdot)
  have h := hx (ray 0)
  rw [hR, mulVec_zero, X_time, mul_one, ha.isHermitian.eq] at h
  apply hne
  apply Subtype.ext
  change A.1 = 1
  apply (ha.add PosDef.one).isUnit.mul_right_cancel
  rw [mul_add, ← h, mul_one, one_mul, add_comm]

end LorentzGroup.CelestialSphere
