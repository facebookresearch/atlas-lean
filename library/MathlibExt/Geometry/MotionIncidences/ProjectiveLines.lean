/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.Forms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Restriction to real projective lines

A projective line is a two-dimensional linear subspace of real four-space.
A product of linear forms separates any one line in a finite family from
all the others.
-/

namespace MathlibExt.Geometry.MotionIncidences

/-- A projective line in real projective three-space, represented by its cone. -/
public abbrev Line := {L : Submodule ℝ (Fin 4 → ℝ) // Module.finrank ℝ L = 2}

local notation "Poly" => MvPolynomial (Fin 4) ℝ
local notation "V" => Fin 4 → ℝ

/-- A polynomial vanishes on all vectors of the two-space representing a line. -/
@[expose] public def Contains (F : Poly) (L : Line) : Prop :=
  ∀ x ∈ L.val, MvPolynomial.eval x F = 0

/-- Parametrize the two-space of a projective line by two linear coordinates. -/
public noncomputable def coordinates (L : Line) : (Fin 2 → ℝ) ≃ₗ[ℝ] L.val :=
  LinearEquiv.ofFinrankEq _ _ (by rw [L.property, Module.finrank_pi, Fintype.card_fin])

/-- The inclusion of the two coordinates of a projective line into four-space. -/
@[expose] public noncomputable def parametrization (L : Line) : (Fin 2 → ℝ) →ₗ[ℝ] V :=
  L.val.subtype.comp (coordinates L).toLinearMap

/-- A polynomial vanishes on a projective line exactly when its restriction
in the two coordinates of the line is the zero polynomial. -/
public theorem contains_iff (F : Poly) (L : Line) :
    Contains F L ↔ pull (parametrization L) F = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [eval_pull, map_zero]
    exact h _ (coordinates L x).property
  · intro h x hx
    obtain ⟨u, hu⟩ := (coordinates L).surjective ⟨x, hx⟩
    have he : parametrization L u = x := congrArg Subtype.val hu
    rw [← he, ← eval_pull, h, map_zero]

/-- A product vanishes on the two-space of a projective line if and only
if one of the factors vanishes there. -/
public theorem contains_mul (F G : Poly) (L : Line) :
    Contains (F * G) L ↔ Contains F L ∨ Contains G L := by
  simp only [contains_iff, map_mul, mul_eq_zero]

/-- Two different real projective lines are separated by a linear form
vanishing on the second but not on the first. -/
public theorem separating_form {L M : Line} (hne : L ≠ M) :
    ∃ F : Poly, F.IsHomogeneous 1 ∧ ¬Contains F L ∧ Contains F M := by
  have h : ¬L.val ≤ M.val := fun hle =>
    hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (L.property.trans M.property.symm)))
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬(L.val : Set V) ⊆ M.val from h)
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : M.val →ₗ[ℝ] ℝ) hx' 1
  refine ⟨linearForm f, homogeneous_linearForm _, fun h0 => ?_, fun y hy => ?_⟩
  · have hz := h0 x hx
    rw [eval_linearForm, hfx] at hz
    exact one_ne_zero hz
  · rw [eval_linearForm]
    exact LinearMap.congr_fun hf ⟨y, hy⟩

/-- For a line in a family of `k` projective lines, a form of degree `k-1`
vanishes on all other members without vanishing on the chosen line. -/
public theorem separate_family (S : Finset Line) (L : S) :
    ∃ F : Poly, F.IsHomogeneous (S.card - 1) ∧ ¬Contains F L.val ∧
      ∀ M : S, M ≠ L → Contains F M.val := by
  classical
  let t := Finset.univ.erase L
  have h (M : S) (hm : M ∈ t) :
      ∃ F : Poly, F.IsHomogeneous 1 ∧ ¬Contains F L.val ∧ Contains F M.val :=
    separating_form (fun e => (Finset.mem_erase.mp hm).1 (Subtype.ext e.symm))
  choose! f hf hg hk using h
  refine ⟨∏ M ∈ t, f M, ?_, ?_, ?_⟩
  · have he := MvPolynomial.IsHomogeneous.prod t f (fun _ => 1) hf
    simpa [t, Finset.card_erase_of_mem] using he
  · rw [contains_iff, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun M hm => mt (contains_iff _ _).mpr (hg M hm)
  · intro M hne
    have hm : M ∈ t := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [contains_iff, map_prod]
    exact Finset.prod_eq_zero hm ((contains_iff _ _).mp (hk M hm))

end MathlibExt.Geometry.MotionIncidences
