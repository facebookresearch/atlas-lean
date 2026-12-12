/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.MPC.HorizonOne
import MathlibExt.ControlTheory.MPC.NominalStability
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open ControlTheory.MPC Filter Matrix Set
open scoped Topology

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 1)

private def coord (x : E) : ℝ := x.ofLp 0
private def scalarVec (t : ℝ) : E := WithLp.toLp 2 fun _ => t
private def box (r : ℝ) : Set E := {x | ‖x‖ ≤ r}
private def f (x u : E) : E := x + u
private def ℓ (x u : E) : ℝ := coord x ^ 2 + coord u ^ 2
private def Vf (x : E) : ℝ := 2 * coord x ^ 2
private def opt (x : E) : Fin 1 → E := fun _ => (-2 / 3 : ℝ) • x
private def V (x : E) : ℝ := Cost f ℓ Vf x 1 (opt x)
private def next (x : E) : E := f x (opt x 0)
private def Good (x : E) : Prop := ∃ u, Feasible f x (box 2) (box 3) (box 1) 1 u

private theorem coord_sq (x : E) : coord x ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, coord]

private theorem coord_add (x y : E) : coord (x + y) = coord x + coord y := rfl
private theorem coord_smul (a : ℝ) (x : E) : coord (a • x) = a * coord x := rfl
private theorem coord_scalarVec (a : ℝ) : coord (scalarVec a) = a := rfl

private theorem next_eq (x : E) : next x = (1 / 3 : ℝ) • x := by
  calc
    next x = (1 : ℝ) • x + (-2 / 3 : ℝ) • x := by rw [one_smul]; rfl
    _ = (1 / 3 : ℝ) • x := by rw [← add_smul]; norm_num

private theorem opt_feasible (x : E) (hx : x ∈ box 3) :
    Feasible f x (box 2) (box 3) (box 1) 1 (opt x) := by
  change ‖x‖ ≤ 3 at hx
  refine (feasible_one_iff _ _ _ _ _ _).2 ⟨?_, hx, ?_⟩
  · change ‖(-2 / 3 : ℝ) • x‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  · change ‖next x‖ ≤ 1
    rw [next_eq, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith

private theorem good_iff (x : E) : Good x ↔ ‖x‖ ≤ 3 := by
  exact ⟨fun ⟨u, hu⟩ => ((feasible_one_iff _ _ _ _ _ u).1 hu).2.1,
    fun hx => ⟨opt x, opt_feasible x hx⟩⟩

-- Complete the square in the one-step objective; neither exact optimality nor the value
-- formula is obtained from the theorem under test.
private theorem cost_formula (x : E) (u : Fin 1 → E) :
    Cost f ℓ Vf x 1 u = (5 / 3) * coord x ^ 2 + 3 * (coord (u 0) + (2 / 3) * coord x) ^ 2 := by
  rw [cost_one]
  simp only [ℓ, Vf, f, coord_add]
  ring

private theorem value_formula (x : E) : V x = (5 / 3) * coord x ^ 2 := by
  rw [V, cost_formula]
  simp only [opt, coord_smul]
  ring

-- At the closed state boundary the optimum is u = -2, the successor is 1, and the stage
-- cost is 13. The decrease inequality has slack 1/3, so it is not a cost identity.
example : Good (scalarVec 3) ∧ Good (next (scalarVec 3)) ∧
    V (scalarVec 3) = 15 ∧ V (next (scalarVec 3)) = 5 / 3 ∧
    V (scalarVec 3) - ℓ (scalarVec 3) (opt (scalarVec 3) 0) - V (next (scalarVec 3)) = 1 / 3 := by
  have hv : ‖scalarVec 3‖ ≤ 3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [← coord_sq, coord_scalarVec]
  have hn : ‖next (scalarVec 3)‖ ≤ 3 := by
    rw [next_eq, norm_smul, Real.norm_eq_abs]
    norm_num
    linarith
  refine ⟨(good_iff _).2 hv, (good_iff _).2 hn, ?_, ?_, ?_⟩ <;>
    simp only [value_formula, next_eq, ℓ, opt, coord_smul, coord_scalarVec] <;> norm_num

-- The lower bound holds on the feasible set. On the open unit ball the upper bound is
-- 2 ‖x‖², strictly above the value off zero. In this model β = 0 cannot bound Vf there.
example (x : E) (_ : Good x) : ‖x‖ ^ 2 ≤ V x := by
  rw [value_formula, ← coord_sq]
  nlinarith [sq_nonneg (coord x)]

example (x : E) (hx : ‖x‖ < 1) : Good x ∧ V x ≤ Vf x ∧ Vf x = 2 * ‖x‖ ^ 2 := by
  refine ⟨(good_iff _).2 (by linarith), ?_, by simp [Vf, coord_sq]⟩
  rw [value_formula, Vf]
  nlinarith [sq_nonneg (coord x)]

example : ‖scalarVec (1 / 2)‖ < 1 ∧ 0 < Vf (scalarVec (1 / 2)) := by
  refine ⟨(sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
  · norm_num [← coord_sq, coord_scalarVec]
  · norm_num [Vf, coord_scalarVec]

-- Iterates can be computed directly: each step scales the state by 1/3.
private theorem iterate_formula (x : E) (k : ℕ) :
    (next^[k]) x = (1 / 3 : ℝ) ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', next_eq, ih, pow_succ', mul_smul]

private theorem norm_iterate_le (x : E) (k : ℕ) : ‖(next^[k]) x‖ ≤ ‖x‖ := by
  rw [iterate_formula, norm_smul, norm_pow]
  calc
    ‖(1 / 3 : ℝ)‖ ^ k * ‖x‖ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (by norm_num [Real.norm_eq_abs]))
        (norm_nonneg _)
    _ = ‖x‖ := one_mul _

example (x : E) (hx : Good x) :
    (∀ k, Good ((next^[k]) x)) ∧ Tendsto (fun k => (next^[k]) x) atTop (𝓝 0) := by
  refine ⟨fun k => (good_iff _).2 ((norm_iterate_le x k).trans ((good_iff _).1 hx)), ?_⟩
  have h : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [iterate_formula, zero_smul] using h.smul_const x

-- For ε = 2 the radius is clipped at the terminal radius 1. For ε = 1/2 it is not clipped.
-- In both cases the independently computed iterates remain within the claimed tolerance.
example : min 1 (2 * Real.sqrt (1 / 2)) = (1 : ℝ) ∧
    ∀ x : E, ‖x‖ < 1 → ∀ k, ‖(next^[k]) x‖ < 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hn := Real.sqrt_nonneg (1 / 2 : ℝ)
  have h : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) :=
    (sq_le_sq₀ (by norm_num) hn).mp (by rw [hs]; norm_num)
  exact ⟨min_eq_left (by linarith), fun x hx k => (norm_iterate_le x k).trans_lt (by linarith)⟩

example : min 1 ((1 / 2) * Real.sqrt (1 / 2)) = (1 / 2) * Real.sqrt (1 / 2) ∧
    ∀ x : E, ‖x‖ < (1 / 2) * Real.sqrt (1 / 2) → ∀ k, ‖(next^[k]) x‖ < 1 / 2 := by
  have hs : Real.sqrt (1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  exact ⟨min_eq_right (by linarith), fun x hx k => (norm_iterate_le x k).trans_lt (by linarith)⟩

-- Public API client: the independently computed one-step optimizer generates a feasible
-- orbit from the boundary state.
example : ∀ k, Good ((next^[k]) (scalarVec 3)) := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hα : IsLeast (range hQ.isHermitian.eigenvalues) (1 : ℝ) := by
    rw [← hQ.isHermitian.spectrum_real_eq_range_eigenvalues, spectrum.one_eq]
    exact isLeast_singleton
  have hℓ (x u : E) :
      x.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x.ofLp) +
        u.ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u.ofLp) = ℓ x u := by
    simp [dotProduct, ℓ, coord, pow_two]
  have hbox0 (r : ℝ) (hr : 0 ≤ r) : (0 : E) ∈ box r := by simpa [box] using hr
  have hsub : box 1 ⊆ box 3 := by
    intro x hx
    exact (show ‖x‖ ≤ 1 from hx).trans (by norm_num : (1 : ℝ) ≤ 3)
  have hκU : ∀ x ∈ box 1, -x ∈ box 2 := by
    intro x hx
    change ‖-x‖ ≤ 2
    rw [norm_neg]
    exact le_trans hx (by norm_num)
  have hκf : ∀ x ∈ box 1, f x (-x) ∈ box 1 := by
    intro x _
    simpa [f] using hbox0 1 zero_le_one
  have hlocal : ∀ x : E, ‖x‖ < 1 → x ∈ box 1 ∧ Vf x ≤ 2 * ‖x‖ ^ 2 :=
    fun x hx => ⟨hx.le, by simp [Vf, coord_sq]⟩
  have h := nominal_value_and_stability (f := f) (Vf := Vf) (κ := fun x => -x)
    (by norm_num : 0 < 1) (by simp [f]) (hbox0 3 (by norm_num)) (hbox0 2 (by norm_num))
    (hbox0 1 zero_le_one) hsub hQ hQ hα (fun x _ => mul_nonneg (by norm_num) (sq_nonneg _))
    (by simp [Vf, coord]) (neg_zero) hκU hκf (by norm_num) (by norm_num) hlocal opt
  dsimp only at h
  simp only [hℓ] at h
  have hterm : ∀ x ∈ box 1, Vf (f x (-x)) - Vf x ≤ -ℓ x (-x) := by
    intro x _
    simp [f, Vf, ℓ, coord]
    ring_nf
    exact le_rfl
  have hopt : ∀ x, Good x → Feasible f x (box 2) (box 3) (box 1) 1 (opt x) ∧
      IsMinOn (Cost f ℓ Vf x 1) {u | Feasible f x (box 2) (box 3) (box 1) 1 u} (opt x) := by
    intro x hx
    refine ⟨opt_feasible x ((good_iff _).1 hx), isMinOn_iff.2 fun u _ => ?_⟩
    change V x ≤ Cost f ℓ Vf x 1 u
    rw [value_formula, cost_formula]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
  have hx : Good (scalarVec 3) := (good_iff _).2 <| (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [← coord_sq, coord_scalarVec])
  exact ((h hterm hopt).2.2.1 (scalarVec 3) hx).1
