/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Planar determinants of pointwise collinear linear maps

If a family of linear maps to a plane takes each input to a single line, the sum of the
pullbacks of the determinant is decomposable. Either every summand vanishes, or a single
surjective member controls all of them.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]

private def det (x y : F × F) := x.1 * y.2 - x.2 * y.1

private lemma multiple {x y : F × F} (hx : x ≠ 0) (h : det x y = 0) : ∃ c : F, y = c • x := by
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h₁ h₂)
    have hy : y.1 = 0 := by simpa [det, h₁, h₂] using h
    exact ⟨y.2 / x.2, Prod.ext (by simp [h₁, hy]) (by simp [h₂])⟩
  · refine ⟨y.1 / x.1, Prod.ext (by simp [h₁]) ?_⟩
    change y.2 = y.1 / x.1 * x.2
    field_simp
    unfold det at h
    linear_combination h

private lemma polar (A B : V →ₗ[F] F × F) (h : ∀ x, det (A x) (B x) = 0) (x y : V) :
    det (A x) (B y) + det (A y) (B x) = 0 := by
  have hf := h (x + y)
  rw [map_add, map_add] at hf
  dsimp [det] at hf h ⊢
  linear_combination hf - h x - h y

private lemma proportional (A B : V →ₗ[F] F × F) (h : ∀ x, det (A x) (B x) = 0)
    {u v : V} (huv : det (A u) (A v) ≠ 0) : ∃ c : F, ∀ x, B x = c • A x := by
  have hu : A u ≠ 0 := fun e => huv (by simp [det, e])
  have hv : A v ≠ 0 := fun e => huv (by simp [det, e])
  obtain ⟨c, hc⟩ := multiple hu (h u)
  obtain ⟨d, hd⟩ := multiple hv (h v)
  have hp := polar A B h u v
  rw [hc, hd] at hp
  have he : (c - d) * det (A u) (A v) = 0 := by
    dsimp [det] at hp ⊢
    linear_combination -hp
  obtain rfl : c = d := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right huv)
  refine ⟨c, fun x => ?_⟩
  have hux := polar A B h u x
  have hvx := polar A B h v x
  rw [hc] at hux
  rw [hd] at hvx
  dsimp [det] at hux hvx
  apply Prod.ext
  · apply mul_left_cancel₀ huv
    dsimp [det]
    linear_combination (A v).1 * hux - (A u).1 * hvx
  · apply mul_left_cancel₀ huv
    dsimp [det]
    linear_combination (A v).2 * hux - (A u).2 * hvx

/-- **Decomposability of the determinant sum.** Let $A_i:V\to F^2$ be a finite family of linear
maps over a field. If $A_i(x)$ and $A_j(x)$ have zero determinant for each $i,j,x$, there exist
linear forms $f,g$ on $V$ such that $\sum_i\det(A_i(x),A_i(y))=f(x)g(y)-g(x)f(y)$ for all
$x,y\in V$. -/
public theorem exists_forms_of_pointwise_collinear [Fintype I] (A : I → V →ₗ[F] F × F)
    (h : ∀ i j x, (A i x).1 * (A j x).2 - (A i x).2 * (A j x).1 = 0) :
    ∃ f g : V →ₗ[F] F, ∀ x y,
      ∑ i, ((A i x).1 * (A i y).2 - (A i x).2 * (A i y).1) = f x * g y - g x * f y := by
  classical
  by_cases hz : ∀ i x y, det (A i x) (A i y) = 0
  · refine ⟨0, 0, fun x y => ?_⟩
    change ∑ i, det (A i x) (A i y) = (0 : F) * 0 - 0 * 0
    simp [hz]
  push Not at hz
  obtain ⟨k, u, v, huv⟩ := hz
  choose c hc using fun i => proportional (A k) (A i) (h k i) huv
  let t := ∑ i, c i * c i
  refine ⟨t • (LinearMap.fst F F F).comp (A k), (LinearMap.snd F F F).comp (A k), fun x y => ?_⟩
  calc
    _ = ∑ i, (c i * c i) * det (A k x) (A k y) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc i x, hc i y]
      dsimp [det]
      ring
    _ = t * det (A k x) (A k y) := (Finset.sum_mul ..).symm
    _ = _ := by dsimp [det]; ring

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
