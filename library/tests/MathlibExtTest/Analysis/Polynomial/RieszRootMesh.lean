/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.RieszRootMesh
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RieszRootMeshTest
open Polynomial Finset

private lemma mesh_eq {p : ℝ[X]} (simple : p.roots.Nodup) {a b : ℝ} (ha : a ∈ p.roots)
    (hb : b ∈ p.roots) (lt : a < b)
    (lower : ∀ x ∈ p.roots, ∀ y ∈ p.roots, x < y → b - a ≤ y - x) :
    p.realRootMesh = ((b - a : ℝ) : WithTop ℝ) := by
  rw [realRootMesh, ite_eq_left simple]; apply le_antisymm
  · apply inf_le (b := (a, b)); simp [ha, hb, lt]
  · apply Finset.le_inf_iff.mpr; intro v hv
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (mem_filter.mp hv).imp_left mem_product.mp
    exact WithTop.coe_le_coe.mpr (lower _ (by simpa using h₁) _ (by simpa using h₂) h₃)

-- The input gaps are 3 and 5, and the derivative roots 4/3 and 6 give gap 14/3.
example : let p := (X * (X - C 3) * (X - C 8) : ℝ[X])
    p.realRootMesh = (3 : ℝ) ∧ p.derivative.realRootMesh = ((14 / 3 : ℝ) : WithTop ℝ) ∧
      p.realRootMesh < p.derivative.realRootMesh := by
  let p := (X * (X - C 3) * (X - C 8) : ℝ[X])
  have roots : p.roots = {0, 3, 8} := by
    simp [p, roots_mul, X_ne_zero, X_sub_C_ne_zero]
  have eq : p.derivative = C 3 * ((X - C (4 / 3)) * (X - C 6)) := by
    apply Polynomial.funext; intro x; simp [p, derivative_mul]; ring
  have crit : p.derivative.roots = {4 / 3, 6} := by
    rw [eq, roots_C_mul _ (by norm_num), roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
      (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]; rfl
  have nd : p.roots.Nodup := by norm_num [roots]
  have i := mesh_eq nd (a := 0) (b := 3) (by simp [roots]) (by simp [roots]) (by norm_num) (by
    intro x hx y hy hxy; simp [roots] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> linarith)
  have j := mesh_eq (p := p.derivative) (by norm_num [crit]) (a := 4 / 3) (b := 6)
    (by simp [crit]) (by simp [crit]) (by norm_num) (by
      intro x hx y hy hxy; simp [crit] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith)
  have deg : p.natDegree = 3 := by
    simp [p, natDegree_mul, X_ne_zero, X_sub_C_ne_zero]
  have sp : p.Splits := (Splits.X.mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  refine ⟨by simpa only [sub_zero] using i, ?_,
    (riesz_realRootMesh_derivative p (by omega) sp).2.2 nd⟩
  convert j using 2; norm_num

-- Strictness cannot be asserted with multiplicity: X³ and its derivative both have mesh zero.
example : let p := (X ^ 3 : ℝ[X]); p.realRootMesh = 0 ∧ p.derivative.realRootMesh = 0 := by
  have h : ((X ^ 3 : ℝ[X]).derivative) = C 3 * X ^ 2 := by simp [derivative_pow]
  dsimp only; rw [h]
  norm_num [realRootMesh, roots_C_mul, roots_X_pow, show 3 = 2 + 1 by decide, succ_nsmul,
    two_nsmul, Multiset.singleton_add]

-- The degree threshold keeps both minima finite: the derivative of a quadratic is linear.
example : (X - C (2 : ℝ)).realRootMesh = ⊤ := by simp [realRootMesh, roots_X_sub_C]

end RieszRootMeshTest
