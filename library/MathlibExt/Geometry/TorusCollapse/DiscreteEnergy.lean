/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.CoordinateConnection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete energy and its asymptotic distance

Measure each edge at its left endpoint. Multiply the sum of squared
lengths by the number of edges, corresponding to equally spaced times
on the unit interval. Take the infimum of positive upper bounds for
the square root achievable with every sufficiently large number of edges.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

/-- The squared length of the edge with displacement `v` in the form at `x`. -/
@[expose] public noncomputable def sq (x v : V) := G.g x v v

/-- Nonnegativity of the squared length at every point. -/
public theorem nonneg_sq (x v : V) : 0 ≤ G.sq x v := by
  by_cases h : v = 0
  · simp [sq, h]
  exact (G.pos x v h).le

/-- The sum of the squared edge lengths, measured at the left endpoints,
without the time scale factor. -/
@[expose] public noncomputable def action (X : ℕ → V) (n : ℕ) :=
  ∑ i ∈ Finset.range n, G.sq (X i) (X (i + 1) - X i)

/-- A positive bound on the square root of the scaled action attainable
with every sufficiently large number of edges between `x` and `y`. -/
@[expose] public def Admits (x y : V) (r : ℝ) : Prop :=
  0 < r ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ X : ℕ → V,
    X 0 = x ∧ X n = y ∧ n * G.action X n ≤ r ^ 2

/-- The infimum of the asymptotically attainable positive bounds. -/
@[expose] public noncomputable def distance (x y : V) :=
  sInf {r | G.Admits x y r}

variable {G} {x y : V} {r : ℝ}

/-- Every asymptotically attainable bound dominates the distance. -/
public theorem Admits.le (hr : G.Admits x y r) : G.distance x y ≤ r :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ hr

/-- Any uniform positive upper bound on the speed of the straight
segment is attainable by equal subdivision. -/
public theorem admits_line (hr : 0 < r)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.sq (x + t • (y - x)) (y - x) ≤ r ^ 2) :
    G.Admits x y r := by
  refine ⟨hr, (Filter.eventually_gt_atTop 0).mono fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let X := fun i : ℕ => x + ((i : ℝ) / n) • (y - x)
  refine ⟨X, by simp [X], by simp [X, hn'.ne'], ?_⟩
  have hstep (i : ℕ) : X (i + 1) - X i = (n : ℝ)⁻¹ • (y - x) := by
    simp only [X, add_sub_add_left_eq_sub, ← sub_smul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hb : G.action X n ≤ ∑ _i ∈ Finset.range n, (n : ℝ)⁻¹ ^ 2 * r ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hu := h ((i : ℝ) / n) ⟨by positivity, (div_le_one hn').mpr hi'⟩
    rw [hstep, sq, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hb hn'.le).trans
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  exact le_rfl

variable (G)

/-- A straight segment has bounded metric speed, so the defining set
of attainable bounds is nonempty for every endpoint pair. -/
public theorem admits_nonempty (x y : V) : {r | G.Admits x y r}.Nonempty := by
  have h : Continuous (fun t : ℝ => G.sq (x + t • (y - x)) (y - x)) := by
    unfold sq
    have := G.smooth.continuous
    fun_prop
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image h.continuousOn
  refine ⟨|b| + 1, admits_line (by positivity) fun t ht => ?_⟩
  exact (hb (Set.mem_image_of_mem _ ht)).trans (by nlinarith [abs_nonneg b, le_abs_self b])

/-- The distance is nonnegative. -/
public theorem distance_nonneg (x y : V) : 0 ≤ G.distance x y :=
  le_csInf (G.admits_nonempty x y) fun _ h => h.1.le

/-- The distance is at most every nonnegative upper bound for the
speed of the straight segment. -/
public theorem distance_line {x y : V} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, G.sq (x + t • (y - x)) (y - x) ≤ r ^ 2) :
    G.distance x y ≤ r := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  exact (admits_line (hr.trans_lt hb) fun t ht =>
    (h t ht).trans (pow_le_pow_left₀ hr hb.le 2)).le

/-- The distance from a point to itself is zero. -/
public theorem distance_self (x : V) : G.distance x x = 0 :=
  le_antisymm (G.distance_line le_rfl fun _ _ => by simp [sq]) (G.distance_nonneg x x)

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
