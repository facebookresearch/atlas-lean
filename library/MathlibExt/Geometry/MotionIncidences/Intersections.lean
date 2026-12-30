/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.ProjectiveLines
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projective line intersections

Distinct projective lines meet in at most one point. If they meet,
they span a plane and every common transversal either lies in
that plane or passes through their intersection.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "V" => Fin 4 → ℝ

variable {A B L M : Line}

/-- A pair of projective lines with no common point gives complementary
two-spaces by `Submodule.isCompl_iff_disjoint`. -/
public theorem complementary (h : Disjoint A.val B.val) : IsCompl A.val B.val :=
  (Submodule.isCompl_iff_disjoint _ _ (by
    rw [A.property, B.property, Module.finrank_pi, Fintype.card_fin])).mpr h

/-- Distinct projective lines have a common subspace of dimension at most one. -/
public theorem inf_rank_le (hne : A ≠ B) :
    Module.finrank ℝ ↥(A.val ⊓ B.val) ≤ 1 := by
  by_contra! h
  have ha := Submodule.eq_of_le_of_finrank_le (inf_le_left : A.val ⊓ B.val ≤ A.val)
    (by rw [A.property]; omega)
  have hb := Submodule.eq_of_le_of_finrank_le (inf_le_right : A.val ⊓ B.val ≤ B.val)
    (by rw [B.property]; omega)
  exact hne (Subtype.ext (ha.symm.trans hb))

/-- If two subspaces meet a projective line, and their intersection on
that line is zero, the two intersections span the line. -/
public theorem split_line {P Q : Submodule ℝ (Fin 4 → ℝ)}
    (hp : ¬Disjoint L.val P) (hq : ¬Disjoint L.val Q)
    (h : Disjoint (L.val ⊓ P) (L.val ⊓ Q)) :
    L.val ⊓ P ⊔ L.val ⊓ Q = L.val := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (L.val ⊓ P) (L.val ⊓ Q)
  rw [h.eq_bot, finrank_bot] at e
  have h₁ := Submodule.one_le_finrank_iff.mpr (mt disjoint_iff.mpr hp)
  have h₂ := Submodule.one_le_finrank_iff.mpr (mt disjoint_iff.mpr hq)
  rw [L.property]
  omega

/-- Every vector in a line meeting two skew lines splits into vectors on
the two skew lines which themselves belong to the original line. -/
public theorem split_transversal (h : Disjoint A.val B.val)
    (ha : ¬Disjoint L.val A.val) (hb : ¬Disjoint L.val B.val) {x : V} (hx : x ∈ L.val) :
    ∃ u ∈ L.val ⊓ A.val, ∃ v ∈ L.val ⊓ B.val, u + v = x :=
  Submodule.mem_sup.mp ((split_line ha hb (h.mono inf_le_right inf_le_right)).symm ▸ hx)

/-- If a line meets two projective lines and lies outside their span,
all three share a nonzero vector. -/
public theorem transversal_through (ha : ¬Disjoint L.val A.val)
    (hb : ¬Disjoint L.val B.val) (hout : ¬L.val ≤ A.val ⊔ B.val) :
    ∃ x ∈ A.val ⊓ B.val, x ∈ L.val ∧ x ≠ 0 := by
  have hd : ¬Disjoint (L.val ⊓ A.val) (L.val ⊓ B.val) := by
    intro h
    exact hout ((split_line ha hb h).symm.le.trans (sup_le_sup inf_le_right inf_le_right))
  obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp (mt disjoint_iff.mpr hd)
  exact ⟨x, ⟨hx.1.2, hx.2.2⟩, hx.1.1, hn⟩

/-- A subspace containing one nonzero vector common to two distinct
projective lines contains their entire intersection. -/
public theorem contains_intersection (hne : A ≠ B) {P : Submodule ℝ (Fin 4 → ℝ)}
    {x : V} (hx : x ∈ A.val ⊓ B.val) (hn : x ≠ 0) (hp : x ∈ P) : A.val ⊓ B.val ≤ P := by
  have e := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (by rw [finrank_span_singleton hn]; exact inf_rank_le hne)
  exact e.symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)

/-- The span of two projective lines sharing a point is contained in the
zero set of a nonzero linear form. -/
public theorem plane_equation (h : ¬Disjoint A.val B.val) :
    ∃ P : MvPolynomial (Fin 4) ℝ, P.IsHomogeneous 1 ∧ P ≠ 0 ∧
      ∀ L : Line, L.val ≤ A.val ⊔ B.val → Contains P L := by
  let W := A.val ⊔ B.val
  have ht : ¬(⊤ : Submodule ℝ (Fin 4 → ℝ)) ≤ W := by
    intro htop
    have e := Submodule.finrank_sup_add_finrank_inf_eq A.val B.val
    rw [show A.val ⊔ B.val = ⊤ from top_unique htop, finrank_top, Module.finrank_pi,
      Fintype.card_fin, A.property, B.property] at e
    have := Submodule.one_le_finrank_iff.mpr (mt disjoint_iff.mpr h)
    omega
  obtain ⟨x, _, hx⟩ := Set.not_subset.mp
    (show ¬((⊤ : Submodule ℝ (Fin 4 → ℝ)) : Set V) ⊆ W from ht)
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) hx 1
  refine ⟨linearForm f, homogeneous_linearForm _, fun e => ?_, fun L hL y hy => ?_⟩
  · have he := eval_linearForm f x
    rw [e, map_zero, hfx] at he
    exact zero_ne_one he
  · rw [eval_linearForm]
    exact LinearMap.congr_fun hf ⟨y, hL hy⟩

end MathlibExt.Geometry.MotionIncidences
