/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Physlib.Relativity.SL2C.Cover

/-!
# The spinor cover in celestial coordinates

A change of spinor basis transports Physlib's double cover to the convention of `X`.

## i. Overview

Physlib sends an event to a Hermitian matrix `Y` with upper right entry `-x + iy`
and first diagonal entry `t - z`. Exchanging the spinor coordinates and negating
the second gives `X = J Y Jᴴ`. The corresponding change on spin transformations
is conjugation by `J⁻¹`. Its inverse is defined on the whole group, so surjectivity
is preserved. The two elements in the kernel form the center.

## ii. Key results

- `exists_cover` gives the double cover, its action on every event and the induced
  isomorphism with the projective special linear group.

## iii. Table of contents

- A. Change of spinor basis
- B. The kernel and the projective quotient

## iv. References

- [B. Oblak, *From the Lorentz group to the celestial sphere*
  (v3, §2.3.2, (2.22)–(2.27))][oblak1508celestialv3] for the isomorphism and action.
  The upper right entry in (2.23) is `-x - iy`.
- Physlib, `Lorentz.ContrMod.toSelfAdjoint_apply_coe` and the `Lorentz.SL2C` lemmas
  `toMatrix_apply_contrMod`, `toLorentzGroup_eq_one_iff` and
  `toRestrictedLorentzGroup_surjective`.
- Mathlib, `Matrix.SpecialLinearGroup.mem_center_iff` and
  `QuotientGroup.quotientKerEquivOfSurjective`.
-/

namespace LorentzGroup.CelestialSphere

open Matrix Lorentz.SL2C
open scoped MatrixGroups

noncomputable section

/-! ## A. Change of spinor basis -/

/-- Physlib's Hermitian matrix of the event in the contravariant representation. -/
private def Y (k : Event) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Lorentz.ContrMod.toSelfAdjoint ⟨k⟩).1

/-- The change of spinor coordinates sending `(u, v)` to `(v, -u)`. -/
private def J : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩

private lemma X_eq (k : Event) : X k = J.1 * Y k * J.1ᴴ := by
  rw [Y, Lorentz.ContrMod.toSelfAdjoint_apply_coe]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [X, J, Lorentz.ContrMod.toFin1dℝ_eq_val, PauliMatrix.pauliMatrix]

private lemma Y_action (A : SL(2, ℂ)) (k : Event) :
    Y (toMatrix A *ᵥ k) = A.1 * Y k * A.1ᴴ := by
  change (Lorentz.ContrMod.toSelfAdjoint (Lorentz.ContrMod.mulVec (toMatrix A) ⟨k⟩)).1 = _
  rw [toMatrix_apply_contrMod, LinearEquiv.apply_symm_apply]
  rfl

/-- Spin transformations in the basis used by Physlib. -/
private def frame : SL(2, ℂ) ≃* SL(2, ℂ) := (MulAut.conj J).symm

private lemma frame_mul (A : SL(2, ℂ)) : J.1 * (frame A).1 = A.1 * J.1 := by
  change (J * frame A).1 = (A * J).1
  rw [frame, MulAut.conj_symm_apply, ← mul_assoc, mul_inv_cancel_left]

/-- The restricted Lorentz transformation acting by conjugation on `X`. -/
private def cover : SL(2, ℂ) →* restricted 3 :=
  toRestrictedLorentzGroup.comp frame.toMonoidHom

private lemma cover_action (A : SL(2, ℂ)) (k : Event) :
    X ((cover A).1.1 *ᵥ k) = A.1 * X k * A.1ᴴ := by
  have compose (M N Z : Matrix (Fin 2) (Fin 2) ℂ) :
      M * (N * Z * Nᴴ) * Mᴴ = M * N * Z * (M * N)ᴴ := by
    simp only [conjTranspose_mul, mul_assoc]
  change X (toMatrix (frame A) *ᵥ k) = _
  rw [X_eq, Y_action, compose, frame_mul, X_eq, compose]

/-! ## B. The kernel and the projective quotient -/

private lemma cover_eq_one (A : SL(2, ℂ)) : cover A = 1 ↔ A = 1 ∨ A = -1 := by
  have kernel (B : SL(2, ℂ)) : toRestrictedLorentzGroup B = 1 ↔ B = 1 ∨ B = -1 := by
    rw [Subtype.ext_iff]
    change toLorentzGroup B = 1 ↔ _
    rw [toLorentzGroup_eq_one_iff]
    have lift (C : SL(2, ℂ)) : B.1 = C.1 ↔ B = C := ⟨Subtype.ext, fun h => by rw [h]⟩
    exact or_congr (lift 1) (lift (-1))
  have hn : frame (-1) = -1 := by simp [frame]
  have hinj (B : SL(2, ℂ)) : frame A = frame B ↔ A = B := frame.injective.eq_iff
  change toRestrictedLorentzGroup (frame A) = 1 ↔ _
  rw [kernel]
  exact or_congr (by simpa only [map_one] using hinj 1) (by simpa only [hn] using hinj (-1))

private lemma cover_ker : cover.ker = Subgroup.center (SL(2, ℂ)) := by
  ext A
  rw [MonoidHom.mem_ker, cover_eq_one, SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, map_one _⟩
    · refine ⟨-1, by simp, ?_⟩
      rw [map_neg, map_one, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  · rintro ⟨r, hr, h⟩
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · rw [map_one] at h
      exact Or.inl (Subtype.ext h.symm)
    · rw [map_neg, map_one] at h
      exact Or.inr (Subtype.ext h.symm)

/-- A two-to-one homomorphism onto the restricted Lorentz group acts on the Hermitian
matrix of every event by conjugation. The quotient isomorphism sends each image to
the projective class of its spinor representative.

Source: [B. Oblak, *From the Lorentz group to the celestial sphere*
(v3, §2.3.2, (2.22)–(2.27))][oblak1508celestialv3]. The change to the coordinates
of `X` is derived here. -/
public lemma exists_cover :
    ∃ (Λ : SL(2, ℂ) →* restricted 3) (φ : restricted 3 ≃* PSL(2, ℂ)),
      Function.Surjective Λ ∧
      (∀ A : SL(2, ℂ), Λ A = 1 ↔ A = 1 ∨ A = -1) ∧
      (∀ (A : SL(2, ℂ)) (k : Event), X ((Λ A).1.1 *ᵥ k) = A.1 * X k * A.1ᴴ) ∧
      (∀ A : SL(2, ℂ), φ (Λ A) = (A : PSL(2, ℂ))) := by
  have hs : Function.Surjective cover :=
    toRestrictedLorentzGroup_surjective.comp frame.surjective
  let e : PSL(2, ℂ) ≃* restricted 3 :=
    (QuotientGroup.quotientMulEquivOfEq cover_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective cover hs)
  exact ⟨cover, e.symm, hs, cover_eq_one, cover_action, fun _ => e.symm_apply_eq.mpr rfl⟩

end

end LorentzGroup.CelestialSphere
