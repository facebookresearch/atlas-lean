/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ChainJoin
public import MathlibExt.Geometry.TorusCollapse.Christoffel
import Mathlib.Tactic.Linarith

/-!
# Minimizing the energy of a fixed number of steps

The lower bound on the metric bounds every edge on an action sublevel.
Restrict to a compact product of balls and repeat the last vertex after
the final index. Variations with fixed endpoints can then be arbitrary
outside the product.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

/-- Uniform bounds with `B ≥ 1` on a metric, its first derivative, and its inverse,
with a lower comparison to the ambient squared norm. -/
public structure Bounds (B : ℝ) : Prop where
  one : 1 ≤ B
  lower : ∀ x v, ‖v‖ ^ 2 ≤ B * G.sq x v
  upper : ∀ x, ‖G.g x‖ ≤ B
  inverse : ∀ x, ‖(G.g x).inverse‖ ≤ B
  derivative : ∀ x u v w, ‖fderiv ℝ G.g x u v w‖ ≤ B * ‖u‖ * ‖v‖ * ‖w‖

/-- The chain has the prescribed endpoints and minimizes the unscaled
action over all chains with these endpoints and this many steps. -/
public structure Minimizes (X : ℕ → V) (n : ℕ) (x y : V) : Prop where
  start : X 0 = x
  finish : X n = y
  least : ∀ Y : ℕ → V, Y 0 = x → Y n = y → G.action X n ≤ G.action Y n

/-- The action of a chain is continuous in its vertices. -/
public theorem continuous_action (n : ℕ) : Continuous (fun X => G.action X n) := by
  unfold action sq
  have := G.smooth.continuous
  fun_prop

variable {G} {B : ℝ} {x y : V} {n : ℕ}

private theorem truncate_chain (h : G.Bounds B) (X : ℕ → V) (hx : X 0 = x) (hy : X n = y)
    {A : ℝ} (hA : G.action X n ≤ A) :
    ∃ Y ∈ Set.pi Set.univ (fun _ : ℕ => Metric.closedBall x (n * Real.sqrt (B * A))),
      Y 0 = x ∧ Y n = y ∧ G.action Y n = G.action X n := by
  let Y := fun i => X (min i n)
  refine ⟨Y, ?_, by simp [Y, hx], by simp [Y, hy], ?_⟩
  · intro i _
    rw [Metric.mem_closedBall, dist_eq_norm, ← hx]
    have hn := le_trans zero_le_one h.one
    have he (j : ℕ) (hj : j < n) : ‖X (j + 1) - X j‖ ≤ Real.sqrt (B * A) := by
      apply Real.le_sqrt_of_sq_le
      apply (h.lower (X j) _).trans
      apply mul_le_mul_of_nonneg_left _ hn
      apply le_trans _ hA
      exact Finset.single_le_sum (f := fun k => G.sq (X k) (X (k+1) - X k))
        (fun k _ => G.nonneg_sq _ _) (Finset.mem_range.mpr hj)
    have hh (j : ℕ) (hj : j ≤ n) : ‖X j - X 0‖ ≤ (j : ℝ) * Real.sqrt (B * A) := by
      induction j with
      | zero => simp
      | succ j ih =>
        push_cast
        linarith [norm_sub_le_norm_sub_add_norm_sub (X (j+1)) (X j) (X 0),
          he j hj, ih (by omega)]
    exact (hh _ (min_le_right i n)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_right _ _)) (Real.sqrt_nonneg _))
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [Y, min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]

/-- Under uniform bounds in finite dimensions, any competitor can be
replaced by a minimizing chain with the same endpoints and number of edges. -/
public theorem exists_minimum [FiniteDimensional ℝ V] (h : G.Bounds B)
    (X : ℕ → V) (hx : X 0 = x) (hy : X n = y) :
    ∃ Y, G.Minimizes Y n x y := by
  let := FiniteDimensional.proper ℝ V
  let K := Set.pi Set.univ (fun _ : ℕ => Metric.closedBall x (n * Real.sqrt (B * G.action X n)))
  let S := K ∩ {Y : ℕ → V | Y 0 = x ∧ Y n = y}
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hS : IsCompact S := hK.inter_right ((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply n) continuous_const))
  obtain ⟨Z, hz, ez, fz, az⟩ := truncate_chain h X hx hy le_rfl
  have hZ : Z ∈ S := ⟨hz, ez, fz⟩
  obtain ⟨Y, ⟨_, a, b⟩, hY⟩ :=
    hS.exists_isMinOn ⟨Z, hZ⟩ (G.continuous_action n).continuousOn
  refine ⟨Y, a, b, fun W hw ew => ?_⟩
  rcases le_total (G.action W n) (G.action X n) with hl | hl
  · obtain ⟨T, ht, et, ft, at'⟩ := truncate_chain h W hw ew hl
    exact (hY (show T ∈ S from ⟨ht, et, ft⟩)).trans at'.le
  · exact (hY hZ).trans (az.le.trans hl)

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
