/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Conj

/-!
# Label compatibility for cutting and deleting edges

A flat face determines the label on a diagonal from its endpoints and the boundary subword.
Deleting an edge between two faces is a different operation: the inverse dart labels on that
edge cancel while the two remaining boundary paths are spliced together.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

variable {G : Type*} [Group G]

/-- If `u` and `v` are the two complementary boundary paths in a flat disk, a diagonal directed
from the start of `u` to its end has a unique label making both new faces flat. -/
public theorem flat_subdivision_iff {u v : List G} (h : (u ++ v).prod = 1) {t : G} :
    u.prod * t⁻¹ = 1 ∧ t * v.prod = 1 ↔ t = u.prod := by
  rw [List.prod_append] at h
  constructor
  · intro he
    exact (mul_inv_eq_one.mp he.1).symm
  · rintro rfl
    exact ⟨mul_inv_cancel _, h⟩

/-- In particular an identity-labelled chord is admissible precisely when its boundary subpath
already has trivial product. Equality of endpoint heights is not a substitute for this condition. -/
public theorem identity_chord_iff {u v : List G} (h : (u ++ v).prod = 1) :
    u.prod * 1⁻¹ = 1 ∧ 1 * v.prod = 1 ↔ u.prod = 1 :=
  (flat_subdivision_iff h).trans eq_comm

/-- On deleting an edge between two oriented faces, the spliced word represents a product of a
conjugate of the first boundary value and the second boundary value. -/
public theorem spliced_face_value (t : G) (u v : List G) :
    (u ++ v).prod = (t⁻¹ * (t :: u).prod * t) * (t⁻¹ :: v).prod := by
  simp [mul_assoc]

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
