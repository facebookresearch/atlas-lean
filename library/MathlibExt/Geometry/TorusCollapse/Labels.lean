/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.Axis
public import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-!
# Labeling nearby translates modulo three

Fix an additive character modulo three and assume the axis has
positive error. If a connected set contains two translates of the
same section value in the height interval with distinct labels, it
meets a level where a shift of nonzero label has displacement at
most four times the error.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

/-- The displacement of a lattice shift at the point `σ t`. -/
@[expose] public noncomputable def displacement (t : ℝ) (k : D(n)) : ℝ :=
  A.G.distance (A.σ t) (A.σ t + shift k)

/-- The distance between two translates at the same parameter is
the displacement of the difference of the two integer vectors. -/
public theorem between (t : ℝ) (k j : D(n)) :
    A.G.distance (A.σ t + shift k) (A.σ t + shift j) = A.displacement t (j - k) := by
  rw [displacement, ← A.periodic.translate (A.σ t) _ k]
  simp [add_assoc]

/-- Displacement is subadditive in the lattice vector. -/
public theorem add_le (t : ℝ) (k j : D(n)) :
    A.displacement t (k + j) ≤ A.displacement t k + A.displacement t j := by
  have h := A.G.distance_triangle (A.σ t) (A.σ t + shift k) (A.σ t + shift (k + j))
  rwa [A.between, add_sub_cancel_left] at h

/-- A shift and its inverse have the same displacement. -/
public theorem neg (t : ℝ) (k : D(n)) : A.displacement t (-k) = A.displacement t k := by
  simpa [A.bounds.symm (A.σ t + shift k), displacement] using (A.between t k 0).symm

/-- Between two levels in the height interval, a displacement increases
by at most twice the difference of the levels in absolute value. -/
public theorem change_le {s t : ℝ} (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Icc 0 l) (k : D(n)) :
    A.displacement s k ≤ A.displacement t k + 2 * |s - t| := by
  have h := A.G.distance_triangle (A.σ s) (A.σ t) (A.σ s + shift k)
  have h' := A.G.distance_triangle (A.σ t) (A.σ t + shift k) (A.σ s + shift k)
  rw [A.periodic.translate, A.bounds.symm (A.σ t) (A.σ s)] at h'
  unfold displacement
  linarith only [h, h', A.travel hs ht]

variable (χ : (D(n)) →+ ZMod 3)

/-- A level in the height interval admitting a shift of nonzero label
with displacement at most four times the error. -/
@[expose] public def Low (t : ℝ) : Prop :=
  t ∈ Set.Icc 0 l ∧ ∃ k, χ k ≠ 0 ∧ A.displacement t k ≤ 4 * ε

private theorem unique_label {x : E(n)} (hx : ¬ A.Low χ (A.H x)) {k j : D(n)}
    (hk : A.G.distance x (A.σ (A.H x) + shift k) ≤ 2 * ε)
    (hj : A.G.distance x (A.σ (A.H x) + shift j) ≤ 2 * ε) : χ k = χ j := by
  by_contra h
  refine hx ⟨A.mem x, j - k, by rw [map_sub]; exact sub_ne_zero.mpr (Ne.symm h), ?_⟩
  rw [← A.between]
  apply (A.G.distance_triangle _ x _).trans
  rw [A.bounds.symm _ x]
  linarith

private theorem continuous_height : Continuous A.H :=
  A.bounds.continuous_of_dominated fun x y =>
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (A.move x y))

/-- For positive error, a preconnected set containing two translates
of one section value in the height interval with different labels
meets a low level. -/
public theorem meets_low (he : 0 < ε) {S : Set E(n)} (hS : IsPreconnected S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 l) {k j : D(n)} (hne : χ k ≠ χ j)
    (hk : A.σ t + shift k ∈ S) (hj : A.σ t + shift j ∈ S) :
    ∃ x ∈ S, A.Low χ (A.H x) := by
  by_contra! hall
  choose g hg using A.cover
  have aux (i : D(n)) (hi : A.σ t + shift i ∈ S) :
      χ (g (A.σ t + shift i)) = χ i := by
    refine A.unique_label χ (hall _ hi) ((hg _).trans (by linarith)) ?_
    rw [A.invariant, A.level ht, A.G.distance_self]
    positivity
  apply hne
  rw [← aux _ hk, ← aux _ hj]
  refine hS.induction₂ (fun x y => χ (g x) = χ (g y)) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hk hj
  intro x hx
  let u := fun y => A.σ (A.H y) + shift (g x)
  have hc : Continuous u := (A.continuous.comp A.continuous_height).add continuous_const
  have h₁ := (A.bounds.continuous_distance x).continuousWithinAt
    (x := x) (s := S) |>.eventually (gt_mem_nhds
      (show A.G.distance x x < ε / 2 by rw [A.G.distance_self]; positivity))
  have h₂ := ((A.bounds.continuous_distance x).comp hc).continuousWithinAt
    (x := x) (s := S) |>.eventually (gt_mem_nhds
      (show A.G.distance x (u x) < 3 * ε / 2 from (hg x).trans_lt (by linarith)))
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with y hy hy' hys
  apply A.unique_label χ (hall y hys) _ ((hg _).trans (by linarith))
  apply (A.G.distance_triangle y x (u y)).trans
  rw [A.bounds.symm y x]
  change A.G.distance x y < _ at hy
  change A.G.distance x (u y) < _ at hy'
  linarith

end MathlibExt.Geometry.TorusCollapse.Axis
