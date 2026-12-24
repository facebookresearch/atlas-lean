/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.ProjectiveLineArrangementCells

open Projectivization Set
open scoped LinearAlgebra.Projectivization

/-! ### A real pencil of two coordinate lines -/

private theorem e₀_ne_zero : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  simpa using congrFun h 0

private theorem e₁_ne_zero : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  simpa using congrFun h 1

private theorem e₂_ne_zero : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  simpa using congrFun h 2

private theorem ones_ne_zero : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  simpa using congrFun h 0

/-- The line `x₀ = 0`, or the point `[1 : 0 : 0]` when used as a point. -/
private noncomputable def ℓ₀ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 0, 0] e₀_ne_zero

/-- The line `x₁ = 0`. -/
private noncomputable def ℓ₁ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 1, 0] e₁_ne_zero

/-- The point `[0 : 0 : 1]`. -/
private noncomputable def p₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 0, 1] e₂_ne_zero

/-- The point `[1 : 1 : 1]`, away from the two coordinate lines. -/
private noncomputable def q : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 1, 1] ones_ne_zero

private theorem ℓ₀_ne_ℓ₁ : ℓ₀ ≠ ℓ₁ := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ e₀_ne_zero e₁_ne_zero).1 h
  simpa using congrFun ha 0

open Classical in
/-- The arrangement of `x₀ = 0` and `x₁ = 0`. -/
private noncomputable def pencil : LineArrangement ℝ :=
  ⟨{ℓ₀, ℓ₁}, (Finset.card_pair ℓ₀_ne_ℓ₁).ge⟩

private theorem p₂_orthogonal_ℓ₀ : p₂.orthogonal ℓ₀ := by
  rw [p₂, ℓ₀, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private theorem p₂_orthogonal_ℓ₁ : p₂.orthogonal ℓ₁ := by
  rw [p₂, ℓ₁, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

/-- The common point of the pencil is a vertex. -/
example : p₂ ∈ pencil.vertices := by
  change p₂ ∈ pencil.singularPoints
  rw [LineArrangement.mem_singularPoints_iff_exists]
  exact ⟨ℓ₀, by simp [pencil], ℓ₁, by simp [pencil], ℓ₀_ne_ℓ₁,
    p₂_orthogonal_ℓ₀, p₂_orthogonal_ℓ₁⟩

/-- The two coordinate lines form a trivial arrangement. -/
example : pencil.IsTrivial := by
  refine ⟨p₂, ?_⟩
  intro ℓ hℓ
  classical
  simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · exact p₂_orthogonal_ℓ₀
  · exact p₂_orthogonal_ℓ₁

private theorem ℓ₀_not_orthogonal_self : ¬ℓ₀.orthogonal ℓ₀ := by
  rw [ℓ₀, orthogonal_mk]
  norm_num [dotProduct, Fin.sum_univ_three]

private theorem ℓ₀_not_mem_vertices : ℓ₀ ∉ pencil.vertices := by
  change ℓ₀ ∉ pencil.singularPoints
  rw [LineArrangement.mem_singularPoints_iff_exists]
  rintro ⟨ℓ, hℓ, ℓ', hℓ', hne, ho, ho'⟩
  have eq_ℓ₁ {l : ℙ ℝ (Fin 3 → ℝ)} (hl : l ∈ pencil.lines) (hp : ℓ₀.orthogonal l) : l = ℓ₁ := by
    classical
    simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (ℓ₀_not_orthogonal_self hp).elim
    · rfl
  exact hne ((eq_ℓ₁ hℓ ho).trans (eq_ℓ₁ hℓ' ho').symm)

/-- The component of the punctured line `x₁ = 0` through `[1 : 0 : 0]` is an edge. -/
example : connectedComponentIn (LineArrangement.linePoints ℓ₁ \ pencil.vertices) ℓ₀ ∈
    pencil.edges := by
  refine ⟨ℓ₁, by simp [pencil], ℓ₀, ⟨?_, ℓ₀_not_mem_vertices⟩, rfl⟩
  change ℓ₀.orthogonal ℓ₁
  rw [ℓ₀, ℓ₁, orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private theorem q_not_mem_carrier : q ∉ pencil.carrier := by
  rintro ⟨ℓ, hℓ, hq⟩
  change q.orthogonal ℓ at hq
  classical
  simp only [pencil, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · rw [q, ℓ₀, orthogonal_mk] at hq
    norm_num [dotProduct, Fin.sum_univ_three] at hq
  · rw [q, ℓ₁, orthogonal_mk] at hq
    norm_num [dotProduct, Fin.sum_univ_three] at hq

/-- The component of the complement through `[1 : 1 : 1]` is a face. -/
example : connectedComponentIn pencil.carrierᶜ q ∈ pencil.faces :=
  ⟨q, q_not_mem_carrier, rfl⟩

/-- The empty set does not qualify as a triangular face. -/
example : ¬pencil.IsTriangularFace ∅ := by
  rintro ⟨⟨p, hp, h⟩, _⟩
  have hmem := mem_connectedComponentIn hp
  rw [← h] at hmem
  exact hmem
