/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Scheme

/-!
# Space-time estimates for reconstructed trajectories

The discrete bound on a node and its accumulated dissipation controls the L²
reconstructions of the new values, their spatial derivatives and the two outer
difference quotients. It also bounds the squared distance from the old values
by a constant times the grid spacing.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ}

/-- A trajectory of the given data on a grid with step size at most one. -/
public structure Run (D : Data Ω T) where
  /-- The backward grid. -/
  grid : Grid T
  /-- Upper bound on the step. -/
  small : grid.h ≤ 1
  /-- Nodal values. -/
  x : ℕ → Node Ω
  /-- The discrete equations. -/
  scheme : D.Trajectory grid x

/-- For positive time horizons there are trajectories with step sizes tending to zero. -/
public theorem exists_fine_runs (D : Data Ω T) (hT : 0 < T) :
    ∃ R : ℕ → Run D, Tendsto (fun i => (R i).grid.h) atTop (𝓝 0) := by
  have h (i : ℕ) : ∃ r : Run D, r.grid.h ≤ 1 / ((i : ℝ) + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (T * (i + 1 : ℝ))
    have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
    let G : Grid T := ⟨k, T / k, by positivity, mul_div_cancel₀ _ hk'.ne'⟩
    have hg : G.h ≤ 1 / ((i : ℝ) + 1) := by
      change T / k ≤ _
      rw [div_le_div_iff₀ hk' (by positivity), one_mul]
      exact hk.le
    obtain ⟨x, hx⟩ := D.exists_trajectory G
    exact ⟨⟨G, hg.trans (one_div_le_one_div_of_le one_pos (by simp) |>.trans (by norm_num)),
      x, hx⟩, hg⟩
  choose R hr using h
  exact ⟨R, squeeze_zero (fun i => (R i).grid.pos.le) hr tendsto_one_div_add_atTop_nhds_zero_nat⟩

namespace Run

variable {D : Data Ω T} (r : Run D)

/-- Field reconstructed from the values at the earlier end of each cell, after the step. -/
@[expose] public def current (Y : Node Ω → ScalarL2 Ω) :=
  r.grid.piece fun i => Y (r.x (i + 1))

/-- Field reconstructed from old values at the later end of each cell. -/
@[expose] public def old (Y : Node Ω → ScalarL2 Ω) :=
  r.grid.piece fun i => Y (r.x i)

/-- Difference quotients in the direction of decreasing physical time. -/
@[expose] public def rate (Y : Node Ω → ScalarL2 Ω) :=
  r.grid.piece fun i => r.grid.h⁻¹ • (Y (r.x (i + 1)) - Y (r.x i))

/-- A bound on squared size and accumulated dissipation at every grid node. -/
@[expose] public def Bounded (K : ℝ) : Prop :=
  ∀ m ≤ r.grid.count, (r.x m).size +
    ∑ i ∈ Finset.range m, dissipation D.a D.b r.grid.h (r.x i) (r.x (i + 1)) ≤ K

/-- One common nonnegative bound controls all trajectories with step size at most
one by `Data.exists_trajectory_bound`. -/
public theorem exists_bound (D : Data Ω T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : Run D, r.Bounded K := by
  obtain ⟨K, hK, h⟩ := D.exists_trajectory_bound
  exact ⟨K, hK, fun r => h _ r.small _ r.scheme⟩

variable {r} {K : ℝ}

private theorem nonneg (D : Data Ω T) (x y : Node Ω) (G : Grid T) :
    0 ≤ dissipation D.a D.b G.h x y := by
  have ha := D.ha
  have hb := D.hb
  have hh := G.pos
  unfold dissipation jump speed
  positivity

/-- At each grid node the squared size is bounded by the trajectory bound. -/
public theorem Bounded.size (h : r.Bounded K) {i : ℕ} (hi : i ≤ r.grid.count) :
    (r.x i).size ≤ K :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nonneg D _ _ r.grid)).trans (h i hi)

/-- A component dominated in square by the nodal size gives a current field with
squared space-time norm at most the time horizon times the trajectory bound. -/
public theorem Bounded.current (h : r.Bounded K) (Y : Node Ω → ScalarL2 Ω)
    (hY : ∀ x, ‖Y x‖ ^ 2 ≤ x.size) : ‖r.current Y‖ ^ 2 ≤ T * K := by
  rw [Run.current, Grid.norm_piece_sq]
  have hc : r.grid.h * ∑ _i ∈ Finset.range r.grid.count, K = T * K := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_comm r.grid.h,
      r.grid.total]
  refine le_trans ?_ hc.le
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
    (hY _).trans (h.size (Finset.mem_range.mp hi))) r.grid.pos.le

private theorem Bounded.sum (h : r.Bounded K) {f : ℕ → ℝ}
    (hf : ∀ i, f i ≤ dissipation D.a D.b r.grid.h (r.x i) (r.x (i + 1))) :
    ∑ i ∈ Finset.range r.grid.count, f i ≤ K := by
  refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
  exact (le_add_of_nonneg_left (show 0 ≤ (r.x r.grid.count).size by
    unfold Node.size; positivity)).trans (h _ le_rfl)

/-- If a component's squared jump is dominated by the sum of all squared jumps,
its two reconstructions differ in squared norm by at most twice the bound times the step. -/
public theorem Bounded.increment (h : r.Bounded K) (Y : Node Ω → ScalarL2 Ω)
    (hY : ∀ x y, ‖Y y - Y x‖ ^ 2 ≤ jump x y) :
    ‖r.current Y - r.old Y‖ ^ 2 ≤ r.grid.h * (2 * K) := by
  have hp (i : ℕ) : ‖Y (r.x (i + 1)) - Y (r.x i)‖ ^ 2 / 2 ≤
      dissipation D.a D.b r.grid.h (r.x i) (r.x (i + 1)) := by
    have ha := D.ha
    have hb := D.hb
    have hh := r.grid.pos
    unfold dissipation speed
    exact (div_le_div_of_nonneg_right (hY _ _) (by norm_num)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have hh := h.sum hp
  rw [← Finset.sum_div] at hh
  simp only [norm_sub_sq_real, Run.current, old, Grid.norm_piece_sq, Grid.inner_piece]
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hh
  linarith only [mul_le_mul_of_nonneg_left hh r.grid.pos.le]

/-- A spatial component of the outer differences whose squared quotient is bounded
by `speed` has a squared space-time norm bounded by the trajectory bound. -/
public theorem Bounded.rate (h : r.Bounded K) (Y : Node Ω → ScalarL2 Ω)
    (hY : ∀ (s : ℝ) (x y : Node Ω), ‖s⁻¹ • (Y y - Y x)‖ ^ 2 ≤ speed s x y) :
    ‖r.rate Y‖ ^ 2 ≤ K := by
  rw [Run.rate, Grid.norm_piece_sq, Finset.mul_sum]
  refine h.sum fun i => ?_
  have ha := D.ha
  have hb := D.hb
  have hh := r.grid.pos
  unfold dissipation jump
  exact (mul_le_mul_of_nonneg_left (hY _ _ _) hh.le).trans
    (le_add_of_nonneg_left (by positivity))

/-- If a gradient's squared norm times `c > 0` is controlled by the weighted sum of
squared gradients, each of its reconstructed components has squared space-time norm
at most the trajectory bound divided by `c`. -/
public theorem Bounded.gradient (h : r.Bounded K) (Y : Node Ω → Grad Ω)
    {c : ℝ} (hc : 0 < c) (hY : ∀ x, c * ‖Y x‖ ^ 2 ≤
      D.a * ‖x.dp‖ ^ 2 + D.b * ‖x.dq‖ ^ 2 + ‖x.dr‖ ^ 2) (j : Fin 3) :
    ‖r.current (fun x => Y x j)‖ ^ 2 ≤ K / c := by
  rw [le_div_iff₀ hc, Run.current, Grid.norm_piece_sq, Finset.mul_sum, Finset.sum_mul]
  refine h.sum fun i => ?_
  let y := r.x (i + 1)
  have hj := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (Y y) j) 2) hc.le).trans (hY y)
  have hh := r.grid.pos
  have ha := D.ha
  have hb := D.hb
  have h₁ : 0 ≤ jump (r.x i) y := by unfold jump; positivity
  have h₂ : 0 ≤ speed r.grid.h (r.x i) y := by unfold speed; positivity
  have h₃ : 0 ≤ D.a * ‖y.dp‖ ^ 2 + D.b * ‖y.dq‖ ^ 2 + ‖y.dr‖ ^ 2 := by positivity
  change r.grid.h * ‖Y y j‖ ^ 2 * c ≤ dissipation D.a D.b r.grid.h (r.x i) y
  unfold dissipation
  linarith only [h₁, mul_nonneg hh.le h₂, mul_nonneg hh.le h₃, mul_le_mul_of_nonneg_left hj hh.le]

/-- The norm on almost every time slice is at most the square root of the bound for
any component whose square is dominated by the nodal size. -/
public theorem Bounded.slice (h : r.Bounded K) (Y : Node Ω → ScalarL2 Ω)
    (hY : ∀ x, ‖Y x‖ ^ 2 ≤ x.size) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖slice (r.current Y) t‖ ≤ √K := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    r.grid.slice_piece (fun i => Y (r.x (i + 1)))] with t ht hv
  obtain ⟨i, hi, he⟩ := r.grid.cover ht
  rw [Run.current, hv i hi he]
  exact Real.le_sqrt_of_sq_le ((hY _).trans (h.size hi))

end Run

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
