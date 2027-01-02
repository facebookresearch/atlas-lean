/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Centre
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-! # Detection of finite order in an orbit quotient -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G H X Y : Type*} [Group G] [Group H] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction H Y]

/-- Equivariant quotient with attained orbit distances and a protected range of heights. -/
public structure Projection (φ : G →* H) (π : X → Y) (ht : Y → ℝ) (B : ℝ) : Prop where
  /-- The group homomorphism is surjective. -/
  onto : Function.Surjective φ
  /-- The vertex map does not increase distances. -/
  short (x z : X) : dist (π x) (π z) ≤ dist x z
  /-- Each quotient vertex lifts at the same distance from a prescribed starting vertex. -/
  lift (x : X) (y : Y) : ∃ z : X, π z = y ∧ dist x z = dist (π x) y
  /-- A kernel element takes any vertex to any other vertex in its fibre. -/
  fibre (x z : X) : π x = π z → ∃ k : G, φ k = 1 ∧ k • x = z
  /-- The vertex map intertwines the actions along the homomorphism. -/
  equivariant (g : G) (x : X) : π (g • x) = φ g • π x
  /-- At projected height at most `B + 1`, a nonidentity kernel move exceeds `3 * B + 3`. -/
  gap (x : X) (g : G) : ht (π x) ≤ B + 1 → φ g = 1 → g ≠ 1 → 3 * B + 3 < dist x (g • x)
  /-- The height increase is bounded by the distance travelled. -/
  rise (y z : Y) : ht z ≤ ht y + dist y z

namespace Projection

variable {φ : G →* H} {π : X → Y} {ht : Y → ℝ} {B δ : ℝ}
  (p : Projection φ π ht B)

include p

/-- Under a projection, each quotient element lifts with the same displacement at `x`. -/
public theorem representative (x : X) (f : H) :
    ∃ g : G, φ g = f ∧ dist x (g • x) = dist (π x) (f • π x) := by
  obtain ⟨g, rfl⟩ := p.onto f
  obtain ⟨z, hz, hd⟩ := p.lift x (φ g • π x)
  obtain ⟨k, hk, he⟩ := p.fibre (g • x) z ((p.equivariant g x).trans hz.symm)
  exact ⟨k * g, by simp [hk], by rwa [mul_smul, he]⟩

variable [IsIsometricSMul G X]

/-- For an isometric action and a projection, lifts with equal images at height at most `B +
1` agree if their displacements sum to at most `3 * B + 3`. -/
public theorem unique {x : X} {g h : G} (hheight : ht (π x) ≤ B + 1) (he : φ g = φ h)
    (hd : dist x (g • x) + dist x (h • x) ≤ 3 * B + 3) : g = h := by
  by_contra hne
  have hk := p.gap x (g⁻¹ * h) hheight (by simp [he]) (mt inv_mul_eq_one.mp hne)
  rw [← dist_smul g x ((g⁻¹ * h) • x), ← mul_smul, mul_inv_cancel_left] at hk
  exact (not_le_of_gt hk) ((dist_triangle_left _ _ x).trans hd)

/-- For a projection and an isometric action at height at most `B + 1`, a lift moving by at
most `B` retains that bound up to power `n` if all corresponding quotient powers do. -/
public theorem lift_powers {x : X} {g : G} {n : ℕ} (hheight : ht (π x) ≤ B + 1)
    (hg : dist x (g • x) ≤ B) (hpow : ∀ i ≤ n, dist (π x) (φ g ^ i • π x) ≤ B) :
    ∀ i ≤ n, dist x (g ^ i • x) ≤ B := by
  intro i hi
  induction i with
  | zero => simpa using hpow 0 (by omega)
  | succ i ih =>
    have h₁ := ih (by omega)
    obtain ⟨r, hr, hrd⟩ := p.representative x (φ g ^ (i + 1))
    have h₂ := hrd.le.trans (hpow _ hi)
    have h₃ : dist x (g ^ (i + 1) • x) ≤ 2 * B := by
      rw [pow_succ, mul_smul]
      have he := dist_triangle x (g ^ i • x) (g ^ i • (g • x))
      rw [dist_smul] at he
      linarith
    have h₄ := p.unique (g := g ^ (i + 1)) (h := r) hheight (by rw [map_pow, hr]) (by linarith)
    rwa [h₄]

/-- With `VertexMetric Y` and `0 ≤ B`, a lift moving by at most `B` at height at most `B`
propagates along a quotient interval of moves bounded by `B` to a lift of the endpoint or a
point at height in `(B, B + 1]`, still moving by at most `B`. -/
public theorem follow {x : X} {g : G} {y : Y} (v : VertexMetric Y)
    (hb : 0 ≤ B) (hheight : ht (π x) ≤ B) (hg : dist x (g • x) ≤ B)
    (hpath : ∀ z, dist (π x) z + dist z y = dist (π x) y → dist z (φ g • z) ≤ B) :
    ∃ z : X, dist z (g • z) ≤ B ∧ ht (π z) ≤ B+1 ∧ (B < ht (π z) ∨ π z = y) := by
  obtain ⟨n, hn⟩ := v.integer (π x) y
  induction n generalizing x with
  | zero =>
    obtain ⟨z, hz, hd⟩ := p.lift x y
    refine ⟨z, ?_, ?_, Or.inr hz⟩
    · have H := dist_triangle z x (g • z)
      have K := dist_triangle x (g • x) (g • z)
      rw [dist_smul] at K
      rw [dist_comm z x] at H
      rw [hn, Nat.cast_zero] at hd
      linarith
    · rw [hz]; rw [Nat.cast_zero] at hn; linarith [p.rise (π x) y]
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := v.cut (π x) y 1 (by rw [hn]; exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_one] at ha
    obtain ⟨z, hz, hd⟩ := p.lift x a
    rw [ha] at hd
    have h₁ : ht (π z) ≤ B + 1 := by rw [hz]; linarith [p.rise (π x) a]
    obtain ⟨r, hr, hrd⟩ := p.representative z (φ g)
    have h₂ : dist z (r • z) ≤ B := hrd.le.trans (by rw [hz]; exact hpath a ha')
    have h₃ : dist z (g • z) ≤ B + 2 := by
      have H := dist_triangle z x (g • z)
      have K := dist_triangle x (g • x) (g • z)
      rw [dist_smul] at K
      rw [dist_comm z x] at H
      linarith
    have H := p.unique (g := g) (h := r) h₁ hr.symm (by linarith)
    rw [← H] at h₂
    by_cases hh : B < ht (π z)
    · exact ⟨z, h₂, h₁, Or.inl hh⟩
    · refine ih (x := z) (le_of_not_gt hh) h₂ ?_ ?_
      · intro w hw
        rw [hz] at hw
        apply hpath
        linarith [dist_triangle (π x) a w, dist_triangle (π x) w y]
      · rw [hz]; rw [Nat.cast_succ] at hn; linarith

/-- Finite-order detection for a short lift at low height in a hyperbolic vertex quotient,
with the alternative of a short move above height `B`. -/
public theorem detect_finite [IsIsometricSMul H Y] {x : X} {g : G} (v : VertexMetric Y)
    (h : IsDeltaHyperbolic Y δ) (hheight : ht (π x) ≤ B)
    (hB : 6 * δ + 6 ≤ B) (hg : dist x (g • x) + 2 * δ ≤ B)
    (hfin : IsOfFinOrder (φ g)) :
    IsOfFinOrder g ∨ ∃ z : X, B < ht (π z) ∧ dist z (g • z) ≤ B := by
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨c, hc⟩ := exists_orbit_centre v h (φ g) (π x) n
  have ht' := h.nonneg
  have hh : ∀ i ≤ n, dist c (φ g ^ i • c) ≤ 4 * δ + 6 := by
    simpa [hn'] using hc
  have h₁ : dist (π x) (φ g • π x) ≤ dist x (g • x) := by
    rw [← p.equivariant]
    exact p.short _ _
  have h₂ : dist c (φ g • c) ≤ 4 * δ + 6 := by simpa using hh 1 hn
  obtain ⟨z, hz, hz', he | he⟩ := p.follow v (by linarith) hheight
      (g := g) (by linarith) (y := c) (fun y hy =>
        (move_of_between h hy (φ g) (B - 2 * δ) (by linarith) (by linarith)).trans (by linarith))
  · exact Or.inr ⟨z, he, hz⟩
  · left
    have hm := p.lift_powers (g := g) (n := n) hz' hz (by
      intro i hi; rw [he]; exact (hh i hi).trans (by linarith)) n le_rfl
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn,
      p.unique (g := g ^ n) (h := 1) hz' (by rw [map_pow, hn', map_one])
        (by rw [one_smul, dist_self]; linarith)⟩

end Projection

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
