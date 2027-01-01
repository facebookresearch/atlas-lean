/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Affine
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Transfer
import Mathlib.Tactic.Linarith

/-! # Short-mover and power bounds after a projected filling -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G H X Y Z : Type*} [Group G] [Group H] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z] [MulAction G X] [MulAction H Y] [MulAction G Z]
  {δ A B R : ℝ} {φ : G →* H} {π : X → Y} {ht : Y → ℝ} {μ : ℕ → ℕ}

/-- Below or at height `102 * δ`, distance is at most base distance plus `204 * δ`, and moves
of size at most `102 * δ` induce base moves of size at most `R`. -/
public structure Drop (π : X → Y) (ht : Y → ℝ) (base : X → Z) (G : Type*) [Group G]
    [MulAction G X] [MulAction G Z] (δ R : ℝ) : Prop where
  /-- At heights at most `102 * δ`, distance exceeds base distance by at most `204 * δ`. -/
  far (x y : X) : ht (π x) ≤ 102 * δ → ht (π y) ≤ 102 * δ →
    dist x y ≤ dist (base x) (base y) + 204 * δ
  /-- At height at most `102 * δ`, a move of at most `102 * δ` gives a base move at most `R`. -/
  move (x : X) (g : G) : ht (π x) ≤ 102 * δ → mv g x ≤ 102 * δ → mv g (base x) ≤ R

variable [IsIsometricSMul G X]

namespace Projection

omit [IsIsometricSMul G X] in
/-- Under a projection, every cut between points whose distance is preserved maps to a cut. -/
public theorem image_cut (p : Projection φ π ht B) {x y z : X}
    (hxy : dist x y = dist (π x) (π y)) (hz : dist x z + dist z y = dist x y) :
    dist (π x) (π z) + dist (π z) (π y) = dist (π x) (π y) := by
  linarith [p.short x z, p.short z y, dist_triangle (π x) (π z) (π y)]

/-- Propagation of the displacement bound for a lift, under the stated projection, vertex,
height and movement conditions along the interval. -/
public theorem along (p : Projection φ π ht B) (v : VertexMetric X)
    {x y : X} {g : G} (hR : R ≤ B) (hx : mv g x ≤ R)
    (hpath : ∀ z : X, dist x z + dist z y = dist x y → ht (π z) ≤ B ∧ mv (φ g) (π z) ≤ R) :
    mv g y ≤ R := by
  obtain ⟨n, hn⟩ := v.integer x y
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [mv_other g y x, dist_comm y x]
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := v.cut x y 1 (by rw [hn]; exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_one] at hz
    obtain ⟨h₁, h₂⟩ := hpath z he
    obtain ⟨a, ha, hd⟩ := p.representative z (φ g)
    have hm : mv a z ≤ R := hd.le.trans h₂
    have hg := p.unique (x := z) (g := g) (h := a) (by linarith) ha.symm (by
      change mv g z + mv a z ≤ _
      linarith [mv_other g z x, dist_comm z x, mv_nonneg a z])
    rw [← hg] at hm
    refine ih (x := z) hm ?_ ?_
    · intro w hw
      apply hpath
      linarith [dist_triangle x z w, dist_triangle x w y]
    · rw [Nat.cast_succ] at hn; linarith

variable [IsIsometricSMul H Y]

/-- Short-mover bound in the quotient from the base mover condition under the stated
projection, cap, drop, vertex, hyperbolicity and scale hypotheses. -/
public theorem short_movers (p : Projection φ π ht B) (c : Caps φ π ht (102 * δ) μ)
    {base : X → Z} (d : Drop π ht base G δ R) (u : VertexMetric X)
    (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hb : 102 * δ ≤ B)
    (ac : Movers G Z 3) (hA : 3 + 100 * R + 204 * δ ≤ A) :
    ShortMovers H Y A (100 * δ) := by
  intro a b i j hij ai aj bi bj
  by_contra hn
  obtain ⟨x, rfl⟩ := c.onto i
  obtain ⟨y, rfl, he⟩ := p.lift x j
  obtain ⟨g, rfl, hg⟩ := p.representative x a
  obtain ⟨f, rfl, hf⟩ := p.representative x b
  have hs (z : X) (hz : dist x z + dist z y = dist x y) :
      ht (π z) ≤ 102 * δ ∧ mv (φ g) (π z) ≤ 102 * δ ∧ mv (φ f) (π z) ≤ 102 * δ := by
    have hw := p.image_cut he hz
    have h₁ : mv (φ g) (π z) ≤ 102 * δ :=
      (move_of_between h hw _ _ ai aj).trans (by linarith)
    have h₂ : mv (φ f) (π z) ≤ 102 * δ :=
      (move_of_between h hw _ _ bi bj).trans (by linarith)
    exact ⟨le_of_not_gt (fun hh => hn (c.cyclic _ _ _ hh h₁ h₂)), h₁, h₂⟩
  have gx : mv g x ≤ 102 * δ := hg.le.trans (ai.trans (by linarith))
  have fx : mv f x ≤ 102 * δ := hf.le.trans (bi.trans (by linarith))
  have gy := p.along (y := y) u hb gx (fun z hz =>
    ⟨(hs z hz).1.trans hb, (hs z hz).2.1⟩)
  have fy := p.along (y := y) u hb fx (fun z hz =>
    ⟨(hs z hz).1.trans hb, (hs z hz).2.2⟩)
  have hx := (hs x (by simp)).1
  have hy := (hs y (by simp)).1
  have hc := ac g f (base x) (base y) R (by linarith [d.far x y hx hy])
    (d.move x g hx gx) (d.move y g hy gy) (d.move x f hx fx) (d.move y f hy fy)
  exact hn (hc.map φ)

/-- Drift in the quotient from high-point torsion and finite order of images of elements with
a small powered move on the base, under the stated projection, drop, vertex, hyperbolicity and
scale conditions. -/
public theorem base_drift [Nonempty Y] (p : Projection φ π ht B) (surj : Function.Surjective π)
    {base : X → Z} (d : Drop π ht base G δ R) (v : VertexMetric Y)
    (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hb : 102 * δ ≤ B) {m : ℕ} (hm : 1 ≤ m)
    (high : ∀ (a : H) (y : Y), 50 * δ < ht y → mv a y ≤ 50 * δ → IsOfFinOrder a)
    (kill : ∀ (a : G) (z : Z), mv (a ^ m) z ≤ R → IsOfFinOrder (φ a)) : Drift H Y δ m := by
  apply p.drift surj v h hd (by linarith) hm high
  intro a x hx ha
  exact kill a (base x) (d.move x _ (by linarith) (by linarith))

end Projection

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
