/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.AlternatingFullGroup

/-! # Permutations of finite clopen towers

Permuting finitely many disjoint translates of the same clopen base gives a homomorphism
into the topological full group. On each tower fiber it acts by the chosen index permutation;
outside the levels it fixes every point.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set Filter
open scoped Topology

variable {X I : Type*} [TopologicalSpace X] (T : X ≃ₜ X)

/-- A clopen base and integer times whose images of that base are pairwise disjoint. -/
structure ClopenTower (I : Type*) where
  /-- Common base of all levels. -/
  base : Set X
  /-- The base is both open and closed. -/
  clopen : IsClopen base
  /-- Integer time labeling each level. -/
  time : I → ℤ
  /-- Distinct levels are disjoint. -/
  separated : ∀ ⦃i j⦄, i ≠ j → Disjoint ((T ^ time i) '' base) ((T ^ time j) '' base)

namespace ClopenTower

variable {T} (t : ClopenTower T I)

/-- The level with index `i` is the translate of the base by the power `time i`. -/
@[expose] def level (i : I) : Set X := (T ^ t.time i) '' t.base

private theorem isClopen_level (i : I) : IsClopen (t.level i) :=
  ⟨(T ^ t.time i).isClosed_image.mpr t.clopen.1, (T ^ t.time i).isOpen_image.mpr t.clopen.2⟩

private noncomputable def jump (σ : Equiv.Perm I) (x : X) : ℤ := by
  classical
  exact if hx : ∃ i, x ∈ t.level i then t.time (σ hx.choose) - t.time hx.choose else 0

private theorem jump_mem (σ : Equiv.Perm I) {i : I} {x : X} (hx : x ∈ t.level i) :
    t.jump σ x = t.time (σ i) - t.time i := by
  classical
  let h : ∃ j, x ∈ t.level j := ⟨i, hx⟩
  have he : h.choose = i := by
    by_contra hn
    exact disjoint_left.mp (t.separated hn) h.choose_spec hx
  simp [jump, h, he]

private theorem jump_out (σ : Equiv.Perm I) {x : X} (hx : x ∉ ⋃ i, t.level i) : t.jump σ x = 0 := by
  simp only [mem_iUnion] at hx
  simp [jump, hx]

private theorem jump_cont [Finite I] (σ : Equiv.Perm I) : Continuous (t.jump σ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ ⋃ i, t.level i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    apply Filter.EventuallyEq.continuousAt (y := t.time (σ i) - t.time i)
    filter_upwards [(t.isClopen_level i).isOpen.mem_nhds hi] with y hy using t.jump_mem σ hy
  · apply Filter.EventuallyEq.continuousAt (y := (0 : ℤ))
    have hc := isClosed_iUnion_of_finite fun i => (t.isClopen_level i).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy using t.jump_out σ hy

private noncomputable def move (σ : Equiv.Perm I) (x : X) : X := (T ^ t.jump σ x) x

private theorem move_mem (σ : Equiv.Perm I) (i : I) {x : X} (hx : x ∈ t.base) :
    t.move σ ((T ^ t.time i) x) = (T ^ t.time (σ i)) x := by
  have hm : (T ^ t.time i) x ∈ t.level i := mem_image_of_mem _ hx
  rw [move, t.jump_mem σ hm, ← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]

private theorem move_out (σ : Equiv.Perm I) {x : X} (hx : x ∉ ⋃ i, t.level i) : t.move σ x = x := by
  simp [move, t.jump_out σ hx]

private theorem move_inv (σ : Equiv.Perm I) (x : X) : t.move σ.symm (t.move σ x) = x := by
  by_cases h : x ∈ ⋃ i, t.level i
  · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp h
    rw [t.move_mem σ i hu, t.move_mem σ.symm _ hu, σ.symm_apply_apply]
  · rw [t.move_out σ h, t.move_out σ.symm h]

private theorem move_cont [Finite I] (σ : Equiv.Perm I) : Continuous (t.move σ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (T ^ t.jump σ x).continuous.continuousAt.congr_of_eventuallyEq
  have h := ((isOpen_discrete {t.jump σ x}).preimage (t.jump_cont σ)).mem_nhds
    (show x ∈ (t.jump σ) ⁻¹' {t.jump σ x} from rfl)
  filter_upwards [h] with y hy
  change t.jump σ y = t.jump σ x at hy
  simp only [move, hy]

private noncomputable def element [Finite I] (σ : Equiv.Perm I) : fullGroup T :=
  ⟨{ toFun := t.move σ, invFun := t.move σ.symm, left_inv := t.move_inv σ
     right_inv := t.move_inv σ.symm, continuous_toFun := t.move_cont σ
     continuous_invFun := t.move_cont σ.symm }, t.jump σ, t.jump_cont σ, fun _ => rfl⟩

/-- For a tower with finitely many levels, permutations of its indices act in the full group,
permuting corresponding points in the levels and fixing their complement. -/
noncomputable def permHom [Finite I] : Equiv.Perm I →* fullGroup T where
  toFun := t.element
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change t.move 1 x = x
    by_cases h : x ∈ ⋃ i, t.level i
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp h
      exact t.move_mem 1 i hu
    · exact t.move_out 1 h
  map_mul' σ τ := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change t.move (σ * τ) x = t.move σ (t.move τ x)
    by_cases h : x ∈ ⋃ i, t.level i
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp h
      rw [t.move_mem (σ * τ) i hu, t.move_mem τ i hu, t.move_mem σ _ hu, Equiv.Perm.mul_apply]
    · rw [t.move_out (σ * τ) h, t.move_out τ h, t.move_out σ h]

/-- On a tower level the permutation sends a point to the same base point on the new level. -/
theorem permHom_level [Finite I] (σ : Equiv.Perm I) (i : I) {x : X} (hx : x ∈ t.base) :
    (t.permHom σ).val ((T ^ t.time i) x) = (T ^ t.time (σ i)) x := t.move_mem σ i hx

/-- Outside all the levels the permutation fixes each point. -/
theorem permHom_outside [Finite I] (σ : Equiv.Perm I) {x : X} (hx : x ∉ ⋃ i, t.level i) :
    (t.permHom σ).val x = x := t.move_out σ hx

end ClopenTower

end MathlibExt.GroupTheory.JuschenkoMonod
