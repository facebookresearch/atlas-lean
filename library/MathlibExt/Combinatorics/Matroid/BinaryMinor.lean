/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.BinaryParity
public import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Duals and minors of finite binary matroids

Representability over the two-element field is preserved by duality, deletion and
contraction of arbitrary sets, and passage to minors.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).
-/

public section

namespace Matroid

universe u v w

variable {α : Type v} {M : Matroid α} [M.Finite]

private lemma delete_representable {D : Type u} [DivisionRing D]
    (hM : IsRepresentableOver.{u, v, w} D M) (X : Set α) :
    IsRepresentableOver.{u, v, w} D (M ＼ X) := by
  obtain ⟨R⟩ := (isRepresentableOver_iff D M).mp hM
  let f : (M ＼ X).E → M.E := fun i ↦ ⟨i.val, i.property.1⟩
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (congrArg (fun i : M.E ↦ i.val) he)
  rw [isRepresentableOver_iff]
  refine ⟨{ V := R.V, vec := R.vec ∘ f, indep_iff := ?_ }⟩
  intro S
  have hd : Disjoint (Subtype.val '' S) X := by
    rw [Set.disjoint_left]
    rintro x ⟨i, _, rfl⟩ hxX
    exact i.property.2 hxX
  have he : Subtype.val '' (f '' S) = Subtype.val '' S := Set.image_image ..
  rw [delete_indep_iff, and_iff_left hd, ← he, R.indep_iff]
  exact ⟨fun h ↦ h.comp_of_image hf.injOn, LinearIndepOn.image_of_comp f R.vec⟩

private lemma dual_binary (hM : IsRepresentableOver.{0, v, v} (ZMod 2) M) :
    IsRepresentableOver.{0, v, v} (ZMod 2) M✶ := by
  refine (binary_circuit_tests M✶).1.mpr fun C D hC hD ↦ ?_
  rw [Set.inter_comm]
  exact (binary_circuit_tests M).1.mp hM D C (dual_isCocircuit_iff.mp hD) (isCocircuit_def.mpr hC)

/-- If a matroid $M$ with finite ground set is representable over the two-element field,
then so are its dual, every deletion and contraction by an arbitrary set, and every minor
on the same ambient type. -/
theorem binary_dual_and_minors (hM : IsRepresentableOver.{0, v, v} (ZMod 2) M) :
    IsRepresentableOver.{0, v, v} (ZMod 2) M✶ ∧
    (∀ X : Set α, IsRepresentableOver.{0, v, v} (ZMod 2) (M ＼ X) ∧
      IsRepresentableOver.{0, v, v} (ZMod 2) (M ／ X)) ∧
    ∀ (N : Matroid α) (h : N ≤m M),
      letI : N.Finite := ⟨M.ground_finite.subset h.subset⟩
      IsRepresentableOver.{0, v, v} (ZMod 2) N := by
  have contract (X : Set α) : IsRepresentableOver.{0, v, v} (ZMod 2) (M ／ X) :=
    dual_binary (delete_representable (dual_binary hM) X)
  refine ⟨dual_binary hM, fun X ↦ ⟨delete_representable hM X, contract X⟩, ?_⟩
  rintro N ⟨C, D, rfl⟩
  exact delete_representable (contract C) D

end Matroid
