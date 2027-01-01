/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RandomIntersectionDegreeClustering
import Mathlib.Tactic.NormNum

/-! # Three labeled vertices, three attributes, nine fair incidence bits -/

noncomputable section
open Finset MeasureTheory Filter Topology unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RandomIntersectionDegreeClustering
namespace MathlibExtTest.RandomIntersectionDegreeClustering

private abbrev Ω := Fin 3 → Fin 3 → Bool
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := law 3 3 half
private def count (P : Ω → Prop) [DecidablePred P] := (univ.filter P).card
private def deg (w : Ω) := (graph w).degree 0
private def E (w : Ω) := (graph w).Adj 0 1
private def W (w : Ω) := (graph w).Adj 0 1 ∧ (graph w).Adj 0 2
private def T (w : Ω) := (graph w).Adj 0 1 ∧ (graph w).Adj 0 2 ∧ (graph w).Adj 1 2
private def C (w : Ω) := ∃ j, w 0 j = true ∧ w 1 j = true ∧ w 2 j = true
private instance (w : Ω) : Decidable (E w) := by unfold E; infer_instance
private instance (w : Ω) : Decidable (W w) := by unfold W; infer_instance
private instance (w : Ω) : Decidable (T w) := by unfold T; infer_instance
private instance (w : Ω) : Decidable (C w) := by unfold C; infer_instance

private lemma counts : Fintype.card Ω = 512 ∧ count (fun w ↦ deg w = 0) = 125 ∧
    count (fun w ↦ deg w = 1) = 182 ∧ count (fun w ↦ deg w = 2) = 205 ∧
    count E = 296 ∧ count W = 205 ∧ count T = 175 ∧ count C = 169 := by decide +kernel

private lemma atom (w : Ω) : μ.real {w} = 1 / 512 := by
  let ν := randomSubsetLaw fun _ : Fin 3 ↦ half
  have row (r : Fin 3 → Bool) : ν.real {r} = 1 / 8 := by
    rw [randomSubsetLaw_real_singleton]
    have h (j) : (if r j then (half : ℝ) else 1 - half) = 1 / 2 := by cases r j <;> norm_num [half]
    simp only [h, prod_const, card_univ, Fintype.card_fin]; norm_num
  change (Measure.pi (fun _ : Fin 3 ↦ ν)).real {w} = _
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ x, ν.real {w x}) = _
  simp only [row, prod_const, card_univ, Fintype.card_fin]; norm_num
private lemma event (P : Ω → Prop) [DecidablePred P] : μ.real {w | P w} = count P / (512 : ℝ) := by
  rw [show {w | P w} = (↑(univ.filter P) : Set Ω) by ext; simp, ← sum_measureReal_singleton]
  simp [atom, count, div_eq_mul_inv]

-- The counts distinguish a genuine triangle from a shared attribute: exactly
-- six tables have three pair witnesses but no attribute on all three vertices.
example : μ.real {w | deg w = 0} = 125 / 512 ∧ μ.real {w | E w} = 37 / 64 ∧
    wedge 3 half (0 : Fin 3) 1 2 = 205 / 512 ∧ triangle 3 half (0 : Fin 3) 1 2 = 175 / 512 ∧
    μ.real {w | C w} = 169 / 512 ∧
    triangle 3 half (0 : Fin 3) 1 2 / wedge 3 half (0 : Fin 3) 1 2 = 35 / 41 := by
  obtain ⟨_, d0, _, _, ed, wed, tri, com⟩ := counts
  change μ.real {w | deg w = 0} = _ ∧ μ.real {w | E w} = _ ∧ μ.real {w | W w} = _ ∧
    μ.real {w | T w} = _ ∧ μ.real {w | C w} = _ ∧ μ.real {w | T w} / μ.real {w | W w} = _
  simp only [event, d0, ed, wed, tri, com]; norm_num

-- If the root chose two attributes, each other row hits it with probability 3/4.
example : μ.real {w | (univ.filter fun j ↦ w 0 j = true).card = 2 ∧ deg w = 2} = 27 / 128 := by
  have h := joint_degree 3 3 half 0 2 2
  norm_num [half, Nat.choose] at h; exact h

-- At equal numbers of vertices and attributes and p=1/N, the named-wedge closure
-- tends to 1/2. The projected graph has a non-Poisson isolation limit.
example : ∃ (p : ℕ → I) (x y z : (n : ℕ) → Fin (n + 3)),
    Tendsto (fun n ↦ triangle (n + 3) (p n) (x n) (y n) (z n) /
      wedge (n + 3) (p n) (x n) (y n) (z n)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n ↦ (law (n + 3) (n + 3) (p n)).real {w | (graph w).degree (x n) = 0})
      atTop (𝓝 (Real.exp (Real.exp (-1) - 1))) := by
  let p (n : ℕ) : I := ⟨1 / (n + 3 : ℝ), by positivity, by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let x (n : ℕ) : Fin (n + 3) := ⟨0, by omega⟩
  let y (n : ℕ) : Fin (n + 3) := ⟨1, by omega⟩
  let z (n : ℕ) : Fin (n + 3) := ⟨2, by omega⟩
  have size : Tendsto (fun n : ℕ ↦ n + 3) atTop atTop := tendsto_add_atTop_nat 3
  have scale : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr; intro n; dsimp [p]; push_cast; field_simp
  have cl := conditional_closure _ _ p 1 1 zero_lt_one zero_lt_one size scale scale x y z
    (fun _ ↦ by simp [x, y]) (fun _ ↦ by simp [x, z])
    (fun _ ↦ by simp [y, z])
  have iso := isolation_limit _ _ p x 1 1 zero_lt_one size scale scale
  refine ⟨p, x, y, z, ?_, by simpa using iso⟩
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using cl.2

end MathlibExtTest.RandomIntersectionDegreeClustering
