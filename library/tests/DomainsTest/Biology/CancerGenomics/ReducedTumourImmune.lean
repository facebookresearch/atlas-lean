/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ReducedTumourImmune

/-!
# The protumour-free equilibrium of the reduced tumour–immune ODE: tests

With every rate equal to one, the protumour-free point is `(1, 1, 1, 0, 0)`. It is a stable
equilibrium when the critical mass is `2`, and not an equilibrium when the critical mass is `1 / 2`.
-/

namespace DomainsTest.Biology.CancerGenomics.ReducedTumourImmune

open Domains.Biology.CancerGenomics.ReducedTumourImmune

/-- Every rate equal to one, with critical mass `m`. -/
private noncomputable def ones (m : ℝ) (hm : 0 < m) : PositiveParams where
  a := 1
  δ := 1
  V := 1
  b₁ := 1
  S := 1
  γ := 1
  kr := 1
  kc := 1
  γr := 1
  τ := 1
  ψbar := 1
  m := m
  a_pos := one_pos
  δ_pos := one_pos
  V_pos := one_pos
  b₁_pos := one_pos
  S_pos := one_pos
  γ_pos := one_pos
  kr_pos := one_pos
  kc_pos := one_pos
  γr_pos := one_pos
  τ_pos := one_pos
  ψbar_pos := one_pos
  m_pos := hm

private theorem protumourFree_ones (m : ℝ) (hm : 0 < m) :
    (ones m hm).protumourFree = ![1, 1, 1, 0, 0] := by
  rw [ProtumourFreeParams.protumourFree_eq]
  norm_num [ones]

private theorem protumourFree_ones_one (m : ℝ) (hm : 0 < m) : (ones m hm).protumourFree 1 = 1 := by
  rw [protumourFree_ones]
  rfl

-- The field at a state with one tumour cell and nothing else: the cell divides and adds mass.
example (m : ℝ) (hm : 0 < m) : (ones m hm).field ![1, 0, 0, 0, 0] = ![1, 1, 0, 0, 0] := by
  rw [Params.field_apply]
  simp [ones, hm.le]

-- Below the critical mass the protumour-free point is an equilibrium.
example : (ones 2 two_pos).field (ones 2 two_pos).protumourFree = 0 :=
  (protumourFree_stability (ones 2 two_pos)).2.1.2 (by rw [protumourFree_ones_one]; norm_num [ones])

-- Below the critical mass its Jacobian is Hurwitz.
example : (LinearMap.toMatrix' (fderiv ℝ (ones 2 two_pos).field (ones 2 two_pos).protumourFree :
    (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ)).IsHurwitz :=
  ((protumourFree_stability (ones 2 two_pos)).2.2.2
    (by rw [protumourFree_ones_one]; norm_num [ones])).2.2

-- Above the critical mass it is not an equilibrium.
example : (ones (1 / 2) (by norm_num)).field (ones (1 / 2) (by norm_num)).protumourFree ≠ 0 := by
  intro h
  have hle := (protumourFree_stability (ones (1 / 2) (by norm_num))).2.1.1 h
  rw [protumourFree_ones_one] at hle
  norm_num [ones] at hle

-- The healthy state has the division rate as an eigenvalue of its Jacobian.
example : (1 : ℝ) ∈ spectrum ℝ (LinearMap.toMatrix'
    (fderiv ℝ (ones 2 two_pos).field 0 : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ)) :=
  (protumourFree_stability (ones 2 two_pos)).1.2.2.2

end DomainsTest.Biology.CancerGenomics.ReducedTumourImmune
