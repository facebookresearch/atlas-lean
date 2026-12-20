/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for first properties of discrete groups of Euclidean isometries

These examples use translations and linear parts, show that a nonzero translation of the plane has
no fixed point and so generates a discrete group, apply the commutation results in a discrete
group, and check that a finite group of plane isometries fixes a point.
-/

@[expose] public section

open AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.DiscreteIsometryGroups.Basic

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- Conjugating a translation by an isometry gives a translation.
example (f : E² ≃ᵃⁱ[ℝ] E²) (v : E²) :
    f * constVAdd ℝ E² v * f⁻¹ = constVAdd ℝ E² (f.linearIsometryEquiv v) :=
  mul_constVAdd_mul_inv f v

-- Isometries with trivial linear part are the translations.
example (f : E² ≃ᵃⁱ[ℝ] E²) (h : f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E²) :
    f = constVAdd ℝ E² (f 0) :=
  (linearIsometryEquiv_eq_refl_iff f).1 h

-- A nonzero translation has no fixed point, so its powers form a discrete group.
example (v : E²) (hv : v ≠ 0) : DiscreteTopology (Subgroup.zpowers (constVAdd ℝ E² v)) :=
  discreteTopology_zpowers fun x hx ↦ hv (by simpa using hx)

-- An isometry without fixed points translates a line.
example (f : E² ≃ᵃⁱ[ℝ] E²) (hf : ∀ x, f x ≠ x) :
    ∃ y b : E², b ≠ 0 ∧ ∀ t : ℝ, f (y + t • b) = y + (t + 1) • b :=
  (forall_ne_iff_exists_line f).1 hf

-- In a discrete group, an element whose linear part is close to the identity fixes the vectors
-- of the translations in the group.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [DiscreteTopology Γ] {χ : E² ≃ᵃⁱ[ℝ] E²} (hχ : χ ∈ Γ)
    (hC : ‖(χ.linearIsometryEquiv : E² →L[ℝ] E²) - 1‖ < 1) {c : E²}
    (hc : constVAdd ℝ E² c ∈ Γ) : χ.linearIsometryEquiv c = c :=
  linearIsometryEquiv_apply_eq_of_constVAdd_mem Γ hχ hC hc

-- Translations in a discrete group commute with each other.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [DiscreteTopology Γ] {v w : E²}
    (hv : constVAdd ℝ E² v ∈ Γ) (hw : constVAdd ℝ E² w ∈ Γ) :
    Commute (constVAdd ℝ E² v) (constVAdd ℝ E² w) :=
  have h1 (u : E²) : ‖((constVAdd ℝ E² u).linearIsometryEquiv : E² →L[ℝ] E²) - 1‖ < 1 := by
    have : ((constVAdd ℝ E² u).linearIsometryEquiv : E² →L[ℝ] E²) = 1 := by
      ext x
      simp
    rw [this, sub_self, norm_zero]
    exact zero_lt_one
  commute_of_commute_linearIsometryEquiv Γ hv hw (h1 v) (h1 w)
    (by simp only [linearIsometryEquiv_constVAdd]; exact Commute.refl _)

-- A finite group of plane isometries fixes a point.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [Finite Γ] : ∃ a : E², ∀ f ∈ Γ, f a = a :=
  exists_forall_mem_apply_eq Γ

-- The translation homomorphism, evaluated at a point.
example (v x : EuclideanSpace ℝ (Fin 2)) : constVAddHom _ (Multiplicative.ofAdd v) x = v + x := by
  simp

-- The linear part of a translation is the identity.
example (v : Multiplicative (EuclideanSpace ℝ (Fin 2))) :
    linearIsometryEquivHom _ (constVAddHom _ v) = 1 := by
  simp only [constVAddHom_apply, linearIsometryEquivHom_apply, linearIsometryEquiv_constVAdd]
  rfl

-- The translation and linear-part API applies to normed spaces that are not inner product spaces,
-- such as `ℝ²` with the sup norm.
example (v : ℝ × ℝ) : (constVAdd ℝ (ℝ × ℝ) v).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ _ :=
  linearIsometryEquiv_constVAdd v

example (Γ : Subgroup ((ℝ × ℝ) ≃ᵃⁱ[ℝ] (ℝ × ℝ))) [Finite Γ] : ∃ a, ∀ f ∈ Γ, f a = a :=
  exists_forall_mem_apply_eq Γ

end MathlibExtTest.Geometry.Euclidean.DiscreteIsometryGroups.Basic
