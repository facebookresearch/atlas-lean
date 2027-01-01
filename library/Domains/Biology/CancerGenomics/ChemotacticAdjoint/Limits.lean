/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Reconstruction
public import MathlibExt.Analysis.PDE.NeumannWeakLimit
import MathlibExt.Analysis.PDE.NeumannWeakBounds

/-!
# Weak limits of reconstructed adjoint trajectories

Take all limits along the same ultrafilter as the mesh tends to zero.
The jump estimate gives the same weak limits for old and new values, so all
terms in the three equations will have limits against strongly converging tests.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ}

/-- Three L² fields, gradient slots, and two slots for rates of change in the
direction of decreasing time, all on the same cylinder. -/
public structure Fields (Ω : Set (E 3)) (T : ℝ) where
  /-- First value. -/
  p : SpaceTimeL2 Ω T
  /-- Middle value. -/
  q : SpaceTimeL2 Ω T
  /-- Third value. -/
  r : SpaceTimeL2 Ω T
  /-- First gradient. -/
  dp : Fin 3 → SpaceTimeL2 Ω T
  /-- Middle gradient. -/
  dq : Fin 3 → SpaceTimeL2 Ω T
  /-- Third gradient. -/
  dr : Fin 3 → SpaceTimeL2 Ω T
  /-- First rate. -/
  vp : SpaceTimeL2 Ω T
  /-- Third rate. -/
  vr : SpaceTimeL2 Ω T

variable {D : Data Ω T}

/-- The old values, new values and new gradient components of one nodal variable
converge against strongly varying tests to the value and gradient slots indicated. -/
public structure ComponentLimit (L : Filter ℕ) (R : ℕ → Run D)
    (Y : Node Ω → ScalarL2 Ω) (G : Node Ω → Grad Ω)
    (w : SpaceTimeL2 Ω T) (g : Fin 3 → SpaceTimeL2 Ω T) : Prop where
  /-- New values converge. -/
  current : Against L (fun i => (R i).current Y) w
  /-- Old values have the same limit. -/
  old : Against L (fun i => (R i).old Y) w
  /-- New spatial gradients converge componentwise. -/
  gradient : ∀ j, Against L (fun i => (R i).current (fun x => G x j)) (g j)

/-- Simultaneous convergence on a refining family of grids: all components, including
their gradients, and the two outer difference quotients converge against strongly
varying tests. -/
public structure Limits (L : Filter ℕ) (R : ℕ → Run D) (w : Fields Ω T) : Prop where
  /-- Mesh sizes tend to zero. -/
  mesh : Tendsto (fun i => (R i).grid.h) L (𝓝 0)
  /-- First variable and gradient. -/
  p : ComponentLimit L R Node.p Node.dp w.p w.dp
  /-- Middle variable and gradient. -/
  q : ComponentLimit L R Node.q Node.dq w.q w.dq
  /-- Third variable and gradient. -/
  r : ComponentLimit L R Node.r Node.dr w.r w.dr
  /-- First difference quotients. -/
  vp : Against L (fun i => (R i).rate Node.p) w.vp
  /-- Third difference quotients. -/
  vr : Against L (fun i => (R i).rate Node.r) w.vr

private theorem component_limit (L : Ultrafilter ℕ) (R : ℕ → Run D)
    (hm : Tendsto (fun i => (R i).grid.h) L (𝓝 0))
    (Y : Node Ω → ScalarL2 Ω) (G : Node Ω → Grad Ω)
    (hy : ∀ x, ‖Y x‖ ^ 2 ≤ x.size)
    (hj : ∀ x y, ‖Y y - Y x‖ ^ 2 ≤ jump x y)
    {c : ℝ} (hc : 0 < c) (hg : ∀ x, c * ‖G x‖ ^ 2 ≤
      D.a * ‖x.dp‖ ^ 2 + D.b * ‖x.dq‖ ^ 2 + ‖x.dr‖ ^ 2) :
    ∃ w g, ComponentLimit L R Y G w g := by
  obtain ⟨K, _, hK⟩ := Run.exists_bound D
  obtain ⟨w, hw⟩ := exists_against L (x := fun i => (R i).current Y)
    (.of_forall fun i => Real.le_sqrt_of_sq_le ((hK (R i)).current Y hy))
  choose g hd using fun j : Fin 3 => exists_against L
    (x := fun i => (R i).current fun x => G x j)
    (.of_forall fun i => Real.le_sqrt_of_sq_le ((hK (R i)).gradient G hc hg j))
  have ht : Tendsto (fun i => (R i).current Y - (R i).old Y) L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht' := (hm.mul_const (2 * K)).sqrt
    rw [zero_mul, Real.sqrt_zero] at ht'
    exact squeeze_zero (fun i => norm_nonneg _)
      (fun i => Real.le_sqrt_of_sq_le ((hK (R i)).increment Y hj)) ht'
  refine ⟨w, g, hw, ?_, hd⟩
  intro f v hv
  simpa using hw.sub (against_of_tendsto ht) hv

/-- Given a positive horizon, there is a family of refining trajectories and one
ultrafilter along which all the indicated field limits exist. -/
public theorem exists_limits (D : Data Ω T) (hT : 0 < T) :
    ∃ (L : Ultrafilter ℕ) (R : ℕ → Run D) (w : Fields Ω T), Limits L R w := by
  obtain ⟨R, hR⟩ := exists_fine_runs D hT
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hm : Tendsto (fun i => (R i).grid.h) L (𝓝 0) := hR.mono_left (Ultrafilter.of_le _)
  have ha := D.ha
  have hb := D.hb
  obtain ⟨p, dp, hp⟩ := component_limit L R hm Node.p Node.dp
    (by intro x; unfold Node.size; nlinarith) (by intro x y; unfold jump; nlinarith) ha
    (fun x => (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (sq_nonneg _)))
  obtain ⟨q, dq, hq⟩ := component_limit L R hm Node.q Node.dq
    (by intro x; unfold Node.size; nlinarith) (by intro x y; unfold jump; nlinarith) hb
    (fun x => (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right
      (sq_nonneg _)))
  obtain ⟨r, dr, hr⟩ := component_limit L R hm Node.r Node.dr
    (by intro x; unfold Node.size; nlinarith) (by intro x y; unfold jump; nlinarith) one_pos
    (fun x => by rw [one_mul]; exact le_add_of_nonneg_left (by positivity))
  obtain ⟨K, _, hK⟩ := Run.exists_bound D
  obtain ⟨vp, hvp⟩ := exists_against L (x := fun i => (R i).rate Node.p)
    (.of_forall fun i => Real.le_sqrt_of_sq_le ((hK _).rate Node.p
      fun _ _ _ => le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨vr, hvr⟩ := exists_against L (x := fun i => (R i).rate Node.r)
    (.of_forall fun i => Real.le_sqrt_of_sq_le ((hK _).rate Node.r
      fun _ _ _ => le_add_of_nonneg_left (sq_nonneg _)))
  exact ⟨L, R, ⟨p, q, r, dp, dq, dr, vp, vr⟩, hm, hp, hq, hr, hvp, hvr⟩

variable {L : Filter ℕ} [L.NeBot] {R : ℕ → Run D} {w : Fields Ω T}

/-- For every simultaneous limit along a nontrivial filter, the middle variable
has essentially bounded squared spatial L² norm in time by the uniform nodal bound
and `norm_slice_le`. -/
public theorem Limits.middle_bound (h : Limits L R w) :
    ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∫ x in Ω, w.q (x, t) ^ 2 ≤ C := by
  obtain ⟨K, hK, hk⟩ := Run.exists_bound D
  have hs := norm_slice_le (Against.fixed h.q.current) (Real.sqrt_nonneg K) (.of_forall fun i =>
    (hk (R i)).slice Node.q (by intro x; unfold Node.size; nlinarith))
  refine ⟨K, ?_⟩
  filter_upwards [hs, slice_ae w.q] with t ht he
  have hx := pairing he he
  rw [real_inner_self_eq_norm_sq] at hx
  simpa only [sq] using hx.symm.le.trans ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq
    (Real.sq_sqrt hK))

private theorem bounded_component (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hm : Tendsto (fun i => (R i).grid.h) L (𝓝 0)) (Y : Node Ω → ScalarL2 Ω)
    {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B)
    (F : ℕ → ℕ → ScalarL2 Ω) (hz : Y D.start = 0)
    (hs : ∀ i j, j < (R i).grid.count → ‖F i j‖ ≤ B ∧
      ∃ g, IsStep (a * (R i).grid.h) (Y ((R i).x j)) (F i j) (Y ((R i).x (j + 1))) g)
    {v : SpaceTimeL2 Ω T} (hv : Against L (fun i => (R i).current Y) v) :
    MemLp (⇑v) ⊤ ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
  obtain ⟨K, _, h⟩ := exists_pairing_bound hΩ (mul_pos ha hT)
  apply memLp_top_of_bound (Lp.aestronglyMeasurable v) (K * B)
  simp only [Real.norm_eq_abs]
  apply ae_le_of_pairings hΩ.isBounded (Against.fixed hv)
  intro u
  obtain ⟨s, hs₀, hu⟩ := h u
  have ht := hm.const_mul a
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hs₀)] with i hi
  let r := R i
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    r.grid.slice_piece fun j => Y (r.x (j + 1))] with t hx hy
  obtain ⟨j, hj, hc⟩ := r.grid.cover hx
  rw [Run.current, hy j hj hc]
  apply hu _ ⟨mul_pos ha r.grid.pos, hi.le⟩ (j + 1) _ B hB (fun k => Y (r.x k))
    (F i) (by rw [r.scheme.initial, hz]) (fun k hk => hs i k (lt_of_lt_of_le hk hj))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show j + 1 ≤ r.grid.count from hj)) r.grid.pos.le).trans_eq
      r.grid.total) ha.le

/-- On a smooth bounded domain with positive final time, the first and third
variables of every simultaneous limit along a nontrivial filter are essentially
bounded on the cylinder. Each spatial test only needs a pairing bound on sufficiently
fine grids. -/
public theorem Limits.outer_bound (h : Limits L R w) (hΩ : IsSmoothBoundedDomain Ω)
    (hT : 0 < T) :
    MemLp (⇑w.p) ⊤ ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) ∧
    MemLp (⇑w.r) ⊤ ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
  obtain ⟨K, _, hK⟩ := Run.exists_bound D
  have he (i j : ℕ) (hj : j < (R i).grid.count) :
      ‖D.first (R i).grid j ((R i).x j)‖ ^ 2 +
      ‖D.third (R i).grid j ((R i).x j)‖ ^ 2 ≤ D.forceBound * K :=
    ((R i).scheme.step j).outer.trans
      (mul_le_mul_of_nonneg_left ((hK (R i)).size hj.le) D.forceBound_nonneg)
  have hb := Real.sqrt_nonneg (D.forceBound * K)
  constructor
  · refine bounded_component hΩ hT h.mesh Node.p D.ha hb
      (fun i j => D.first (R i).grid j ((R i).x j)) rfl ?_ h.p.current
    exact fun i j hj => ⟨Real.le_sqrt_of_sq_le
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (he i j hj)), _, ((R i).scheme.step j).p⟩
  · refine bounded_component hΩ hT h.mesh Node.r one_pos hb
      (fun i j => D.third (R i).grid j ((R i).x j)) rfl ?_ h.r.current
    intro i j hj
    rw [one_mul]
    exact ⟨Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans (he i j hj)),
      _, ((R i).scheme.step j).r⟩

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
