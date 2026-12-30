/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.HSpaceTranslation.Monoids
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Tactic

noncomputable section
open HSpace.Translation ContinuousMap
open scoped HSpaces
namespace ComponentTranslationTests

section
variable {X : Type*} [TopologicalSpace X] [HSpace X] (h : Associative X) (hg : Grouplike X)
example (a b : X) : componentMul (.mk a) (.mk b) = .mk (a⋀b) := mul_mk ..
example (a b : X) : (left a).Homotopic (left b) ↔ Joined a b := left_class ..
example (a b : X) : (right a).Homotopic (right b) ↔ Joined a b := right_class ..
example (a b : X) (p : Joined (a⋀b) HSpace.e) (q : Joined (b⋀a) HSpace.e) (x) :
    ((fromUnitRight h a b p q).symm x).val = x.val⋀b := fromUnitRight_inv ..
example (a c : X) : pathComponent a ≃ₕ pathComponent c := componentsEquiv h hg a c
example (a c : X) (x) : (componentsEquiv h hg a c x).val = c⋀((inverse_points hg a).choose⋀x.val) :=
  componentsEquiv_apply ..
example (a : X) : ∃ E : X ≃ₕ X, E.toFun = left a := (grouplike_iff_leftEquivs h).mp hg a
end

-- A genuinely nonassociative pointwise product: x ⋆ y = x + 2y. Its unit and
-- associativity laws hold by affine homotopy, not by strict algebraic identities.
section
@[instance_reducible] private def shear : HSpace ℝ where
  hmul := ⟨fun p => p.1 + 2 * p.2, by fun_prop⟩
  e := 0
  hmul_e_e := by simp
  eHmul := ⟨.affine _ _, by
    intro t x hx; obtain rfl : x = 0 := hx
    change Path.segment (0 + 2 * (0 : ℝ)) 0 t = 0 + 2 * 0
    simp⟩
  hmulE := ⟨.affine _ _, by
    intro t x hx; obtain rfl : x = 0 := hx
    change Path.segment (0 + 2 * (0 : ℝ)) 0 t = 0 + 2 * 0
    simp⟩
attribute [local instance] shear
example : Associative ℝ := ⟨.affine _ _⟩
example : ¬ (bracketLeft ℝ = bracketRight ℝ) := by
  intro eq
  have h := DFunLike.congr_fun eq (0, 0, 1)
  change (0 + 2 * 0) + 2 * (1 : ℝ) = 0 + 2 * (0 + 2 * 1) at h
  norm_num at h
end

section
attribute [local instance] IsTopologicalGroup.toHSpace

-- Discreteness does not suffice: all components of the naturals are points, yet the
-- translation by zero of the multiplicative monoid is not a homotopy equivalence.
example : ¬ ∃ E : ℕ ≃ₕ ℕ, E.toFun = left 0 := by rw [discrete_left]; simp
example : ∃ E : ℕ ≃ₕ ℕ, E.toFun = left 1 := (discrete_left _).mpr isUnit_one

-- The discrete sign coordinate distinguishes components. On the real factor, zero is
-- not invertible, but the constant zero translation still has a homotopy inverse.
private lemma signedGrouplike : Grouplike (ℤˣ × ℝ) := by
  intro c; obtain ⟨⟨u, r⟩, rfl⟩ := ZerothHomotopy.mk_surjective c
  refine ⟨.mk (u⁻¹, (1 : ℝ)), Quotient.sound ?_, Quotient.sound ?_⟩
  · change Joined (u * u⁻¹, r * 1) (1, 1)
    simp only [mul_inv_cancel, mul_one]
    exact (Joined.refl _).prod (PathConnectedSpace.joined ..)
  · change Joined (u⁻¹ * u, 1 * r) (1, 1)
    simp only [inv_mul_cancel, one_mul]
    exact (Joined.refl _).prod (PathConnectedSpace.joined ..)

example : ∃ E : (ℤˣ × ℝ) ≃ₕ (ℤˣ × ℝ), E.toFun = left (-1, 0) :=
  (grouplike_iff_leftEquivs associativeMonoid).mp signedGrouplike _
example : ¬ IsUnit ((-1, 0) : ℤˣ × ℝ) := by
  intro h; have e := h.map (MonoidHom.snd ℤˣ ℝ); simp at e
example : ¬ Joined ((1, 0) : ℤˣ × ℝ) (-1, 0) := by
  intro h; have p := (h.map continuous_fst).map (Units.continuous_val (M := ℤ))
  have q := pathComponent_subset_component (1 : ℤ) p; simp at q

-- The left and right translations need not induce the same map of components.
local instance : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
local instance : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
example : let a := Equiv.swap (0 : Fin 3) 1
    let b := Equiv.swap (1 : Fin 3) 2
    ¬ Joined (left a b) (right a b) := by
  dsimp only
  intro h; have hc := pathComponent_subset_component _ h
  rw [connectedComponent_eq_singleton] at hc
  exact (by decide : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) hc
end
end ComponentTranslationTests
