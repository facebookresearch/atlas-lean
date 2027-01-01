/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ChainEquation
import Mathlib.Tactic.Linarith

/-!
# Momentum bounds independent of the number of steps

A bound on scaled action gives one slow edge in a nonempty chain.
For a minimizing chain under uniform metric bounds, the sum of the norms of the
momentum changes is also controlled by the energy, by the discrete
Euler equation. Together these control the momentum at every step.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

variable {G} {X : ℕ → V} {n : ℕ} {x y : V} {B A : ℝ}

/-- Under uniform bounds, the norm of the position derivative of half
the squared length is at most the derivative bound times the ambient
squared norm. -/
public theorem Bounds.force_le (h : G.Bounds B) (x v : V) :
    ‖G.force x v‖ ≤ B * ‖v‖ ^ 2 := by
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖(1 / 2 : ℝ) * fderiv ℝ G.g x w v v‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith only [h.derivative x w v v, norm_nonneg (fderiv ℝ G.g x w v v)]

/-- The squared length of the scaled edge velocity equals the original
squared edge length times the square of the number of edges. -/
public theorem velocity_sq (G : SmoothMetric V) (X : ℕ → V) (n i : ℕ) :
    G.sq (X i) (velocity X n i) = (n : ℝ) ^ 2 * G.sq (X i) (X (i+1) - X i) := by
  simp only [sq, velocity, map_smul, smul_apply, smul_eq_mul]
  ring

/-- A nonempty chain with scaled action at most `A` has some edge
whose squared metric speed is at most `A`. -/
public theorem slow_edge (hn : 0 < n) (ha : n * G.action X n ≤ A) :
    ∃ i < n, G.sq (X i) (velocity X n i) ≤ A := by
  by_contra! h
  have he := Finset.sum_lt_sum_of_nonempty (show (Finset.range n).Nonempty from
    ⟨0, Finset.mem_range.mpr hn⟩)
    (fun i hi => h i (Finset.mem_range.mp hi))
  simp only [velocity_sq, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at he
  unfold action at ha
  nlinarith only [he, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

private theorem change_le (h : G.Bounds B) (hm : G.Minimizes X n x y)
    (i : ℕ) (hi : i < n) :
    ‖G.momentum X n i - G.momentum X n 0‖ ≤ B ^ 2 * (n * G.action X (i + 1)) := by
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  induction i with
  | zero =>
    simp only [sub_self, norm_zero, action, zero_add, Finset.sum_range_one]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hn.le (G.nonneg_sq _ _))
  | succ i ih =>
    have hh := congrArg (fun v : V →L[ℝ] ℝ => ‖v‖) (hm.equation hi)
    simp only [norm_smul, Real.norm_of_nonneg hn.le] at hh
    have hforce := hh.le.trans ((h.force_le _ _).trans
      (mul_le_mul_of_nonneg_left (h.lower (X (i+1)) _) hb))
    rw [velocity_sq] at hforce
    have he : ‖G.momentum X n (i+1) - G.momentum X n i‖ ≤
        B ^ 2 * (n * G.sq (X (i+1)) (X (i+1+1) - X (i+1))) := by
      apply le_of_mul_le_mul_left _ hn
      linarith only [hforce]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G.momentum X n i) _).trans
    apply (add_le_add he (ih (by omega))).trans
    unfold action
    rw [Finset.sum_range_succ _ (i+1)]
    exact le_of_eq (by ring)

/-- For a minimizing chain under uniform metric bounds and a bound on
scaled action, the momentum on each edge is bounded independently of
the number of steps. -/
public theorem momentum_bound (h : G.Bounds B) (hm : G.Minimizes X n x y)
    (ha : n * G.action X n ≤ A) (i : ℕ) (hi : i < n) :
    ‖G.momentum X n i‖ ≤ B * Real.sqrt (B * A) + 2 * (B ^ 2 * A) := by
  have hb : 0 ≤ B := le_trans zero_le_one h.one
  obtain ⟨j, hj, hslow⟩ := slow_edge (by omega : 0 < n) ha
  have hvel : ‖velocity X n j‖ ≤ Real.sqrt (B * A) :=
    Real.le_sqrt_of_sq_le ((h.lower _ _).trans (mul_le_mul_of_nonneg_left hslow hb))
  have hp : ‖G.momentum X n j‖ ≤ B * Real.sqrt (B * A) :=
    ((G.g (X j)).le_opNorm _).trans (mul_le_mul (h.upper _) hvel (norm_nonneg _) hb)
  have hvar (k : ℕ) (hk : k < n) :
      ‖G.momentum X n k - G.momentum X n 0‖ ≤ B ^ 2 * A := by
    apply (change_le h hm k hk).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ ha
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun _ _ _ => G.nonneg_sq _ _)
  linarith only [hp, hvar i hi, hvar j hj,
    norm_le_norm_sub_add (G.momentum X n i) (G.momentum X n 0),
    norm_sub_norm_le (G.momentum X n 0) (G.momentum X n j),
    norm_sub_rev (G.momentum X n j) (G.momentum X n 0)]

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
