/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.CosetTree
public import MathlibExt.GroupTheory.AmalgamSQ.RigidSegment
public import Mathlib.GroupTheory.Index

/-!
# The faithful action on the edges of the coset tree

Pass to the image of the group action before using segment stabilizers.
At a factor, equality of incident edges is exactly equality of cosets of
the common subgroup, even if a kernel was removed.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ.CosetTree

open Monoid PushoutI MulAction

variable {G : Fin 2 → Type} [∀ i, Group (G i)] {C : Type} [Group C] (φ : ∀ i, C →* G i)

/-- The image of the action on edges. -/
abbrev Image := (MulAction.toPermHom (PushoutI φ) (Edge φ)).range

/-- The action with codomain restricted to its image. -/
def project : PushoutI φ →* Image φ :=
  (MulAction.toPermHom (PushoutI φ) (Edge φ)).rangeRestrict

/-- The image map of one factor. -/
def factorMap (i : Fin 2) : G i →* Image φ := (project φ).comp (of i)

/-- Surjectivity onto the image of the coset action, by
`MonoidHom.rangeRestrict_surjective`. -/
theorem project_onto : Function.Surjective (project φ) :=
  MonoidHom.rangeRestrict_surjective _

theorem image_preserves : (turns φ).Preserves (Image φ) := by
  intro g x i y h
  obtain ⟨p, rfl⟩ := project_onto φ g
  exact translate p h

theorem image_transitive (y : Edge φ) : ∃ g : Image φ, g • origin φ = y := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨project φ p, at_origin φ p⟩

theorem image_stabilizer (g : Image φ) (h : g • origin φ = origin φ) :
    ∃ c : C, project φ (base φ c) = g := by
  obtain ⟨p, rfl⟩ := project_onto φ g
  obtain ⟨c, hc⟩ := (fixes_origin φ p).mp h
  exact ⟨c, congrArg (project φ) hc⟩

/-- A finite common subgroup gives a finite edge stabilizer in the image, by
`Finite.of_surjective` applied to the map from the common subgroup. -/
theorem image_finite [Finite C] : Finite (stabilizer (Image φ) (origin φ)) := by
  let f : C → stabilizer (Image φ) (origin φ) := fun c =>
    ⟨project φ (base φ c), (fixes_origin φ _).mpr ⟨c, rfl⟩⟩
  apply Finite.of_surjective f
  intro g
  obtain ⟨c, hc⟩ := image_stabilizer φ g g.property
  exact ⟨c, Subtype.ext hc⟩

theorem factor_turn (i : Fin 2) (a : G i) (h : factorMap φ i a • origin φ ≠ origin φ) :
    (turns φ).step (origin φ) i (factorMap φ i a • origin φ) := of_step i a h

variable {φ}

/-- An element of a factor fixes the base edge precisely when it belongs to the
image of the common subgroup, assuming injectivity of both structure maps. -/
theorem factor_fixes (hφ : ∀ i, Function.Injective (φ i)) (i : Fin 2) (a : G i) :
    factorMap φ i a • origin φ = origin φ ↔ a ∈ (φ i).range := by
  rw [show factorMap φ i a • origin φ = of (φ := φ) i a • origin φ from rfl, fixes_origin]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, of_injective hφ i ((of_apply_eq_base φ i c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, (of_apply_eq_base φ i c).symm⟩

theorem factor_edges (hφ : ∀ i, Function.Injective (φ i)) (i : Fin 2) (a b : G i) :
    factorMap φ i a • origin φ = factorMap φ i b • origin φ ↔ a⁻¹ * b ∈ (φ i).range := by
  rw [← factor_fixes hφ, map_mul, map_inv, mul_smul, inv_smul_eq_iff, eq_comm]

/-- A proper subgroup of index different from two admits two nontrivial cosets
with representatives that still give distinct cosets after inversion. This uses
`Subgroup.index_eq_two_iff_exists_notMem_and'` and includes infinite index. -/
theorem two_choices {A : Type*} [Group A] {H : Subgroup A} (hp : H ≠ ⊤) (hi : H.index ≠ 2) :
    ∃ a b : A, a ∉ H ∧ b ∉ H ∧ a⁻¹ * b ∉ H ∧ a * b⁻¹ ∉ H := by
  by_cases hs : ∀ a : A, a * a ∈ H
  · obtain ⟨a, _, ha⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hp)
    have he : ∃ b, a⁻¹ * b ∉ H ∧ b ∉ H := by
      by_contra h
      apply hi
      refine Subgroup.index_eq_two_iff_exists_notMem_and'.mpr
        ⟨a⁻¹, fun h' => ha (H.inv_mem_iff.mp h'), fun b => ?_⟩
      exact or_iff_not_imp_left.mpr fun hn => Classical.byContradiction fun hb => h ⟨b, hn, hb⟩
    obtain ⟨b, hab, hb⟩ := he
    refine ⟨a, b, ha, hb, hab, fun he => hab ?_⟩
    have ht := H.mul_mem (H.inv_mem (hs a)) (H.mul_mem he (hs b))
    rwa [mul_inv_rev, mul_assoc a, inv_mul_cancel_left, ← mul_assoc, inv_mul_cancel_right] at ht
  · obtain ⟨a, ha⟩ := not_forall.mp hs
    have h : a ∉ H := fun he => ha (H.mul_mem he he)
    refine ⟨a, a⁻¹, h, fun he => h (H.inv_mem_iff.mp he), ?_, by rwa [inv_inv]⟩
    rwa [← mul_inv_rev, H.inv_mem_iff]

end MathlibExt.GroupTheory.AmalgamSQ.CosetTree
