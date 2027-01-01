/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.MeanInequalities
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Degree products on directed edges

Summing the three-term arithmetic-geometric mean inequality over directed edges bounds the
number of ordered three-edge walks from below in terms of the number of edges and vertices.
-/

public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

private theorem three_amgm {r x y : ℝ} (hr : 0 ≤ r) (hx : 0 < x) (hy : 0 < y) :
    3 * r ^ 2 ≤ x*y + r^3/x + r^3/y := by
  have h₁ : 0 ≤ x*y := by positivity
  have h₂ : 0 ≤ r^3/x := by positivity
  have h₃ : 0 ≤ r^3/y := by positivity
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3)
    (by norm_num) (by norm_num) (by norm_num) h₁ h₂ h₃ (by norm_num)
  have he : x*y * (r^3/x) * (r^3/y) = (r^2)^3 := by field_simp
  rw [← Real.mul_rpow h₁ h₂, ← Real.mul_rpow (mul_nonneg h₁ h₂) h₃, he,
    ← Real.rpow_natCast (r^2) 3, ← Real.rpow_mul (sq_nonneg r)] at h
  norm_num at h
  linarith

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem weighted_fst (f : V → ℝ) : ∑ d : G.Dart, f d.fst = ∑ v, (G.degree v : ℝ) * f v := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset G.Dart)) (t := (univ : Finset V))
    (g := fun d : G.Dart => d.fst) (fun _ _ => mem_univ _) (fun d => f d.fst)]
  apply sum_congr rfl
  intro v hv
  calc
    _ = ∑ _d ∈ univ.filter (fun d : G.Dart => d.fst = v), f v :=
      sum_congr rfl (fun d hd => congrArg f (mem_filter.mp hd).2)
    _ = _ := by simp [G.dart_fst_fiber_card_eq_degree, nsmul_eq_mul]

private theorem weighted_snd (f : V → ℝ) : ∑ d : G.Dart, f d.snd = ∑ v, (G.degree v : ℝ) * f v := by
  rw [← weighted_fst G]
  let e : G.Dart ≃ G.Dart := ⟨fun d => d.symm, fun d => d.symm, Dart.symm_symm, Dart.symm_symm⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

open Classical in
/-- **Three-step walk lower bound.** In a finite simple graph on $n>0$ vertices with $e$ edges,
$n^2$ times the number of ordered walks of length three is at least $(2e)^3$. The walk count is
the sum, over directed middle edges, of the product of their endpoint degrees. -/
theorem walks_lower (hn : 0 < Fintype.card V) :
    (2 * G.edgeFinset.card) ^ 3 ≤
      (Fintype.card V) ^ 2 * ∑ d : G.Dart, G.degree d.fst * G.degree d.snd := by
  classical
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card G.Dart
  let r := m / n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hr : 0 ≤ r := by dsimp [r,m,n]; positivity
  have hm : r * n = m := div_mul_cancel₀ _ hn'.ne'
  let df := fun v : V => (G.degree v : ℝ)
  have invsum : (∑ v, df v * (r^3/df v)) ≤ n*r^3 := by
    calc
      _ ≤ ∑ _v : V, r^3 := sum_le_sum fun v _ => by
        by_cases hz : df v = 0
        · simp [hz, hr]
        · exact le_of_eq (by field_simp)
      _ = _ := by simp [n, nsmul_eq_mul]
  have each (d : G.Dart) : 3*r^2 ≤ df d.fst * df d.snd + r^3/df d.fst + r^3/df d.snd :=
    three_amgm hr (Nat.cast_pos.mpr ((G.degree_pos _).mpr d.adj.not_isIsolated_left))
      (Nat.cast_pos.mpr ((G.degree_pos _).mpr d.adj.not_isIsolated_right))
  have total := sum_le_sum (s := univ) (fun d _ => each d)
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    weighted_fst G (fun v => r^3/df v), weighted_snd G (fun v => r^3/df v)] at total
  let Z := ∑ d : G.Dart, df d.fst * df d.snd
  change m * (3*r^2) ≤ Z + (∑ v, df v * (r^3/df v)) + (∑ v, df v * (r^3/df v)) at total
  rw [← hm] at total
  have lower : n * r^3 ≤ Z := by linarith only [total, invsum]
  have hreal : m^3 ≤ n^2 * Z := calc
    _ = n^2 * (n * r^3) := by rw [← hm]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (sq_nonneg _)
  dsimp [m,n,Z,df] at hreal
  rw [← G.dart_card_eq_twice_card_edges]
  exact_mod_cast hreal

end MathlibExt.GraphTheory.HexagonFreeCount
