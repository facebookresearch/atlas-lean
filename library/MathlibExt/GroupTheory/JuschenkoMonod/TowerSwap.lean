/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.FullGroup
public import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

/-! # Swapping two levels of a clopen tower

A full-group transposition exchanges a clopen base and a disjoint translate by a power
of the generating homeomorphism. It fixes every point outside these two sets.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_ite_clopen {Y : Type*} [TopologicalSpace Y] {U : Set X}
    [DecidablePred (· ∈ U)] (hu : IsClopen U) {f g : X → Y} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => if x ∈ U then f x else g x) :=
  Continuous.if (by change ∀ x ∈ frontier U, _; simp [hu.frontier_eq]) hf hg

private noncomputable def exchange (F : X ≃ₜ X) (U : Set X) (x : X) : X := by
  classical
  exact if x ∈ U then F x else if x ∈ F '' U then F.symm x else x

private theorem exchange_base (F : X ≃ₜ X) (U : Set X) {x : X} (hx : x ∈ U) :
    exchange F U x = F x := by classical simp [exchange, hx]

private theorem exchange_image (F : X ≃ₜ X) (U : Set X) (hd : Disjoint U (F '' U))
    {x : X} (hx : x ∈ U) : exchange F U (F x) = x := by
  classical
  have hy := mem_image_of_mem F hx
  have hn : F x ∉ U := fun h => Set.disjoint_left.mp hd h hy
  simp [exchange, hn, hy]

private theorem exchange_outside (F : X ≃ₜ X) (U : Set X) {x : X} (hx : x ∉ U)
    (hy : x ∉ F '' U) : exchange F U x = x := by classical simp [exchange, hx, hy]

private theorem exchange_involutive (F : X ≃ₜ X) (U : Set X) (hd : Disjoint U (F '' U)) :
    Function.Involutive (exchange F U) := by
  intro x
  by_cases h : x ∈ U
  · rw [exchange_base F U h, exchange_image F U hd h]
  by_cases h' : x ∈ F '' U
  · obtain ⟨u, hu, rfl⟩ := h'
    rw [exchange_image F U hd hu, exchange_base F U hu]
  · rw [exchange_outside F U h h', exchange_outside F U h h']

private theorem exchange_continuous (F : X ≃ₜ X) (U : Set X) (hu : IsClopen U) :
    Continuous (exchange F U) := by
  classical
  have hfu : IsClopen (F '' U) := ⟨F.isClosed_image.mpr hu.1, F.isOpen_image.mpr hu.2⟩
  exact continuous_ite_clopen hu F.continuous
    (continuous_ite_clopen hfu F.symm.continuous continuous_id)

/-- The full-group element interchanging `U` and its disjoint translate `T^a U`
by the powers `a` and `-a` respectively, and fixing the complement. -/
noncomputable def towerSwap (T : X ≃ₜ X) (U : Set X) (hu : IsClopen U) (a : ℤ)
    (hd : Disjoint U ((T ^ a) '' U)) : fullGroup T := by
  classical
  let F := T ^ a
  have hf : IsClopen (F '' U) := ⟨F.isClosed_image.mpr hu.1, F.isOpen_image.mpr hu.2⟩
  let e : X ≃ₜ X :=
    { toFun := exchange F U, invFun := exchange F U
      left_inv := exchange_involutive _ _ hd, right_inv := exchange_involutive _ _ hd
      continuous_toFun := exchange_continuous F U hu
      continuous_invFun := exchange_continuous F U hu }
  refine ⟨e, fun x => if x ∈ U then a else if x ∈ F '' U then -a else 0,
    continuous_ite_clopen hu continuous_const
      (continuous_ite_clopen hf continuous_const continuous_const),
    fun x => ?_⟩
  change exchange F U x = _
  by_cases h : x ∈ U
  · simp [exchange, h, F]
  · by_cases h' : x ∈ F '' U <;> simp [exchange, h, h', zpow_neg, F]

/-- On the base, the transposition of two disjoint clopen levels is translation by `T^a`. -/
theorem towerSwap_base (T : X ≃ₜ X) (U : Set X) (hu : IsClopen U) (a : ℤ)
    (hd : Disjoint U ((T ^ a) '' U)) {x : X} (hx : x ∈ U) :
    (towerSwap T U hu a hd).val x = (T ^ a) x := exchange_base _ _ hx

/-- On the other level the transposition takes the image of a base point back to that point. -/
theorem towerSwap_image (T : X ≃ₜ X) (U : Set X) (hu : IsClopen U) (a : ℤ)
    (hd : Disjoint U ((T ^ a) '' U)) {x : X} (hx : x ∈ U) :
    (towerSwap T U hu a hd).val ((T ^ a) x) = x := exchange_image _ _ hd hx

/-- The clopen transposition fixes points in neither of its two levels. -/
theorem towerSwap_outside (T : X ≃ₜ X) (U : Set X) (hu : IsClopen U) (a : ℤ)
    (hd : Disjoint U ((T ^ a) '' U)) {x : X} (hx : x ∉ U) (hy : x ∉ (T ^ a) '' U) :
    (towerSwap T U hu a hd).val x = x := exchange_outside _ _ hx hy

end MathlibExt.GroupTheory.JuschenkoMonod
