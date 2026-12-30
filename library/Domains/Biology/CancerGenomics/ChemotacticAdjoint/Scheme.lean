/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.StepEnergy
public import MathlibExt.Analysis.PDE.NeumannMultiplier

/-!
# The backward Euler construction for the tumour adjoint

The outer equations use the old adjoint values in their lower order terms. Solve
them first and use their current increments in the middle equation. In particular
the positive Neumann operator applied to the new third variable is the third force
minus its current difference quotient.
-/

open MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ}

/-- Coefficients, source and terminal datum for the linear adjoint system.
The time factors are reciprocals of the coefficients of the two time derivatives
in the first and middle solves. -/
public structure Data (Ω : Set (E 3)) (T : ℝ) where
  /-- Reciprocal of the first time coefficient. -/
  a : ℝ
  /-- Reciprocal of the middle time coefficient. -/
  b : ℝ
  /-- Chemotaxis coefficient. -/
  χ : ℝ
  /-- Positivity for the first solve. -/
  ha : 0 < a
  /-- Positivity for the middle solve. -/
  hb : 0 < b
  /-- Coefficient of the difference of the outer variables in both outer equations. -/
  A : Multiplier Ω T
  /-- Coefficient of the middle variable in the middle equation. -/
  B : Multiplier Ω T
  /-- Coefficient of the first variable in the middle equation. -/
  H : Multiplier Ω T
  /-- Coefficient of the outer difference in the middle equation. -/
  J : Multiplier Ω T
  /-- Space-time source of the middle equation. -/
  source : SpaceTimeL2 Ω T
  /-- Terminal value of the middle variable. -/
  terminal : ScalarL2 Ω

namespace Data

variable (D : Data Ω T) (G : Grid T)

/-- At terminal time only the middle variable can be nonzero. The middle gradient
slot starts at zero regardless of the terminal datum. -/
@[expose] public def start : Node Ω := ⟨0, D.terminal, 0, 0, 0, 0⟩

/-- First force, evaluated on the old node. -/
@[expose] public def first (i : ℕ) (x : Node Ω) :=
  x.q - D.A.onCell G i (x.p - x.r)

/-- Third force, evaluated on the old node. -/
@[expose] public def third (i : ℕ) (x : Node Ω) :=
  D.χ • x.q + D.A.onCell G i (x.p - x.r)

/-- Middle force, including the new outer values `p,r` in the two difference quotients. -/
@[expose] public def middle (i : ℕ) (x : Node Ω) (p r : ScalarL2 Ω) :=
  G.average i D.source - G.h⁻¹ • (p - x.p) + D.χ • (D.third G i x - G.h⁻¹ • (r - x.r)) -
    D.B.onCell G i x.q - D.H.onCell G i x.p - D.J.onCell G i (x.p - x.r)

private def outerBound := (1 + D.A.bound * 2) ^ 2 + (|D.χ| + D.A.bound * 2) ^ 2

private def middleBound :=
  (2 + |D.χ| * (|D.χ| + D.A.bound * 2 + 1) + D.B.bound + D.H.bound + D.J.bound * 2) ^ 2

/-- A grid-independent constant for the squared force bounds. -/
public def forceBound := D.outerBound + D.middleBound

/-- Nonnegativity of the force constant, a sum of squares. -/
public theorem forceBound_nonneg : 0 ≤ D.forceBound := by
  unfold forceBound outerBound middleBound
  positivity

private theorem components (x : Node Ω) {z : ℝ} (hz : x.size ≤ z) :
    ‖x.p‖ ≤ √z ∧ ‖x.q‖ ≤ √z ∧ ‖x.r‖ ≤ √z ∧ ‖x.p - x.r‖ ≤ 2 * √z := by
  unfold Node.size at hz
  have hp : ‖x.p‖ ≤ √z := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr : ‖x.r‖ ≤ √z := Real.le_sqrt_of_sq_le (by nlinarith)
  exact ⟨hp, Real.le_sqrt_of_sq_le (by nlinarith), hr,
    (norm_sub_le _ _).trans (by linarith)⟩

private theorem norm_third (i : ℕ) (x : Node Ω) {z : ℝ} (hz : x.size ≤ z) :
    ‖D.third G i x‖ ≤ (|D.χ| + D.A.bound * 2) * √z := by
  obtain ⟨_, hq, _, hd⟩ := components x hz
  have ha : 0 ≤ D.A.bound := lpNorm_nonneg
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, mul_assoc]
  exact add_le_add (by gcongr) ((D.A.norm_onCell _ _ _).trans (by gcongr))

private theorem outer_le (i : ℕ) (x : Node Ω) :
    ‖D.first G i x‖ ^ 2 + ‖D.third G i x‖ ^ 2 ≤ D.forceBound * x.size := by
  have hz : 0 ≤ x.size := by unfold Node.size; positivity
  have ha : 0 ≤ D.A.bound := lpNorm_nonneg
  obtain ⟨_, hq, _, hd⟩ := components x le_rfl
  have hf : ‖D.first G i x‖ ≤ (1 + D.A.bound * 2) * √x.size := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add hq ((D.A.norm_onCell _ _ _).trans (by gcongr))
  have h := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2)
    (pow_le_pow_left₀ (norm_nonneg _) (D.norm_third G i x le_rfl) 2)
  rw [mul_pow, mul_pow, Real.sq_sqrt hz] at h
  unfold forceBound outerBound
  linarith only [h, mul_nonneg (show 0 ≤ D.middleBound by unfold middleBound; positivity) hz]

private theorem middle_le (i : ℕ) (x y : Node Ω) :
    ‖D.middle G i x y.p y.r‖ ^ 2 ≤
      D.forceBound * (x.size + ‖G.average i D.source‖ ^ 2 + speed G.h x y) := by
  let z := x.size + ‖G.average i D.source‖ ^ 2 + speed G.h x y
  have hz : 0 ≤ z := by unfold z Node.size speed; positivity
  have hx : x.size ≤ z := by unfold z speed; nlinarith
  have hs : ‖G.average i D.source‖ ≤ √z :=
    Real.le_sqrt_of_sq_le (by unfold z Node.size speed; nlinarith)
  have hp : ‖G.h⁻¹ • (y.p - x.p)‖ ≤ √z :=
    Real.le_sqrt_of_sq_le (by unfold z Node.size speed; nlinarith)
  have hr : ‖G.h⁻¹ • (y.r - x.r)‖ ≤ √z :=
    Real.le_sqrt_of_sq_le (by unfold z Node.size speed; nlinarith)
  obtain ⟨hu, hv, _, hd⟩ := components x hx
  have h₁ : 0 ≤ D.B.bound := lpNorm_nonneg
  have h₂ : 0 ≤ D.H.bound := lpNorm_nonneg
  have h₃ : 0 ≤ D.J.bound := lpNorm_nonneg
  have hχ : ‖D.χ • (D.third G i x - G.h⁻¹ • (y.r - x.r))‖ ≤
      |D.χ| * ((|D.χ| + D.A.bound * 2 + 1) * √z) := by
    rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (D.norm_third G i x hx) hr)) (abs_nonneg _)
  have hm : ‖D.middle G i x y.p y.r‖ ≤ (2 + |D.χ| * (|D.χ| + D.A.bound * 2 + 1) +
      D.B.bound + D.H.bound + D.J.bound * 2) * √z := by
    unfold middle
    simp only [add_mul, mul_assoc] at hχ ⊢
    refine (norm_sub_le _ _).trans (add_le_add ?_
      ((D.J.norm_onCell _ _ _).trans (by gcongr)))
    refine (norm_sub_le _ _).trans (add_le_add ?_
      ((D.H.norm_onCell _ _ _).trans (by gcongr)))
    refine (norm_sub_le _ _).trans (add_le_add ?_
      ((D.B.norm_onCell _ _ _).trans (by gcongr)))
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) hχ)
  have h := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mul_pow, Real.sq_sqrt hz] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (show 0 ≤ D.outerBound by unfold outerBound; positivity)) hz)

/-- Discrete adjoint trajectory for the specified data and grid. The recurrence is
defined for every index. Only indices before the end of the grid represent time cells. -/
public structure Trajectory (x : ℕ → Node Ω) : Prop where
  /-- Values and gradient slots at terminal time. -/
  initial : x 0 = D.start
  /-- The three equations and their force bounds at each step. -/
  step : ∀ i, Advances D.a D.b D.forceBound G.h (‖G.average i D.source‖ ^ 2)
    (x i) (x (i + 1)) (D.first G i (x i))
    (D.middle G i (x i) (x (i + 1)).p (x (i + 1)).r) (D.third G i (x i))

/-- Every grid admits a trajectory. The terminal middle datum only needs to be in L². -/
public theorem exists_trajectory : ∃ x, D.Trajectory G x := by
  have h (i : ℕ) (x : Node Ω) : ∃ y : Node Ω,
      IsStep (D.a * G.h) x.p (D.first G i x) y.p y.dp ∧
      IsStep (D.b * G.h) x.q (D.middle G i x y.p y.r) y.q y.dq ∧
      IsStep G.h x.r (D.third G i x) y.r y.dr := by
    obtain ⟨p, dp, hp⟩ := exists_step (mul_pos D.ha G.pos) x.p (D.first G i x)
    obtain ⟨r, dr, hr⟩ := exists_step G.pos x.r (D.third G i x)
    obtain ⟨q, dq, hq⟩ := exists_step (mul_pos D.hb G.pos) x.q (D.middle G i x p r)
    exact ⟨⟨p, q, r, dp, dq, dr⟩, hp, hq, hr⟩
  choose next hn using h
  let x (i : ℕ) : Node Ω := Nat.rec (motive := fun _ => Node Ω) D.start next i
  refine ⟨x, rfl, fun i => ?_⟩
  have hw : HasGradient (x i).p (x i).dp ∧ HasGradient (x i).r (x i).dr := by
    cases i with
    | zero =>
      have hz : HasGradient (0 : ScalarL2 Ω) 0 := by intro i ψ h; simp
      exact ⟨hz, hz⟩
    | succ i => exact ⟨(hn i (x i)).1.weak, (hn i (x i)).2.2.weak⟩
  exact ⟨hw.1, hw.2, (hn i (x i)).1, (hn i (x i)).2.1, (hn i (x i)).2.2,
    D.outer_le G i _, D.middle_le G i _ _⟩

/-- For a fixed data set there is a common bound on the squared size plus cumulative
dissipation of every trajectory up to every grid node when the step size is at most one. -/
public theorem exists_trajectory_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : Grid T), G.h ≤ 1 → ∀ x, D.Trajectory G x →
      ∀ m ≤ G.count, (x m).size +
        ∑ i ∈ Finset.range m, dissipation D.a D.b G.h (x i) (x (i + 1)) ≤ K := by
  let M := D.start.size + ‖D.source‖ ^ 2
  have hm : 0 ≤ D.start.size := by unfold Node.size; positivity
  have hM : 0 ≤ M := add_nonneg hm (sq_nonneg _)
  obtain ⟨K, hK, h⟩ := exists_energy_bound (Ω := Ω) (T := T) D.ha D.hb D.forceBound_nonneg hM
  refine ⟨K, hK, fun G hg x hx m hn => ?_⟩
  refine h G.h G.pos hg x (fun i => ‖G.average i D.source‖ ^ 2)
    (by rw [hx.initial]; exact le_add_of_nonneg_right (sq_nonneg _))
    (by rw [hx.initial]; rfl) (by rw [hx.initial]; rfl)
    (fun i => ⟨sq_nonneg _, _, _, _, hx.step i⟩) m ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) G.pos.le).trans_eq G.total
  · refine le_trans ?_ ((G.sum_average_sq D.source).trans (le_add_of_nonneg_left hm))
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) fun _ _ _ => sq_nonneg _) G.pos.le

end Data

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
