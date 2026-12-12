/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SphereReflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Tests of evaluation at a marked point in ambient dimensions one, two, and three. -/

open SphereReflection Projectivization Submodule Topology
open scoped LinearAlgebra.Projectivization
noncomputable section
namespace SphereReflectionTest

-- In the plane the exceptional projective hyperplane is a single point. Even at that
-- point the target of a reflection determines the normal continuously.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : Module.finrank ℝ E = 2)
    (x : Sphere E) : IsHomeomorph (evaluation x) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : Fact (Module.finrank ℝ E = 1 + 1) := ⟨h⟩
  have hd : Module.finrank ℝ (ℝ ∙ x.val)ᗮ = 1 :=
    finrank_orthogonal_span_singleton (n := 1) (ne_zero_of_mem_unit_sphere x)
  have fix (P : ℙ ℝ E) (hp : x.val ∈ P.submoduleᗮ) : P.submodule = (ℝ ∙ x.val)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq _ (P.finrank_submodule.trans hd.symm)
    intro v hv
    exact mem_orthogonal_singleton_iff_inner_left.mpr (inner_right_of_mem_orthogonal hv hp)
  refine isHomeomorph_iff_isQuotientMap_injective.mpr ⟨quotient_evaluation h.ge x, ?_⟩
  intro L K eq
  rcases (evaluation_eq_iff x L K).mp eq with e | ⟨hL, hK⟩
  · exact e
  · exact submodule_injective ((fix L hL).trans (fix K hK).symm)

private abbrev V := EuclideanSpace ℝ (Fin 3)
private def axis (i : Fin 3) : Sphere V := ⟨EuclideanSpace.single i 1, by simp⟩
private def line (i : Fin 3) : ℙ ℝ V := mk ℝ (axis i).val (ne_zero_of_mem_unit_sphere _)

-- Above the north pole of the two-sphere there really is a collapse: the two coordinate
-- normals in the equator give distinct reflections but agree when evaluated at the pole.
example : let x := axis 2
    line 0 ≠ line 1 ∧ evaluation x (line 0) = x ∧ evaluation x (line 1) = x ∧
    reflect (line 0) ≠ reflect (line 1) := by
  have hn : line 0 ≠ line 1 := by
    intro h
    obtain ⟨c, eq⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp h
    have hc := congrArg (fun v : V ↦ v 0) eq
    simp [axis, PiLp.smul_apply] at hc
  have fixed (i : Fin 3) (hi : i ≠ 2) : evaluation (axis 2) (line i) = axis 2 := by
    rw [evaluation_apply, fixed_iff]
    rw [line, submodule_mk, mem_orthogonal_singleton_iff_inner_right]
    simp [axis, EuclideanSpace.inner_single_left, hi]
  refine ⟨hn, fixed 0 (by decide), fixed 1 (by decide), fun he ↦ hn ?_⟩
  apply (parametrization (E := V)).injective
  exact Subtype.ext (by simpa only [parametrization_val] using he)

-- Join two distinct reflections of the two-sphere. The intermediate maps square to
-- the identity because they are genuine reflections; mere homotopy would not imply this.
example : ∃ H : (reflect (line 0)).Homotopy (reflect (line 1)),
    ∀ t x, H (t, H (t, x)) = x := by
  obtain ⟨H, h⟩ := through_reflections (line 0) (line 1)
  refine ⟨H, fun t x ↦ ?_⟩
  obtain ⟨P, hp⟩ := h t
  rw [hp, hp]
  exact involutive P x

-- In dimension one there is just one reflecting hyperplane, so evaluation misses one
-- of the two sphere points. This is not a quotient map onto the whole zero-sphere.
example : ¬ Function.Surjective (evaluation (⟨1, by simp⟩ : Sphere ℝ)) := by
  let x : Sphere ℝ := ⟨1, by simp⟩
  intro onto
  obtain ⟨L, h⟩ := onto x
  have ht : L.submodule = ⊤ := eq_of_le_of_finrank_eq le_top (by simp [L.finrank_submodule])
  change evaluation x L = x at h
  rw [evaluation_apply, fixed_iff] at h
  simp [ht, x] at h

end SphereReflectionTest
