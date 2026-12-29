/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Scene
import Mathlib.Tactic.Linarith

/-! # Integral coarsening of a vertex space -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- A copy of the vertex set indexed by the coarsening factor `k`. -/
public structure Wide (X : Type*) (k : ℕ) where
  /-- Vertex in the original metric space. -/
  val : X

namespace Wide

variable {X : Type*} [MetricSpace X] {k : ℕ} [NeZero k]

private theorem kpos (k : ℕ) [NeZero k] : 0 < (k : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

/-- The ceiling of the old distance divided by a nonzero coarsening factor. -/
public noncomputable instance instMetric : MetricSpace (Wide X k) where
  dist x y := (⌈dist x.val y.val / k⌉₊ : ℝ)
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm x.val]
  dist_triangle x y z := by
    rw [← Nat.cast_add, Nat.cast_le, Nat.ceil_le]
    push_cast
    have hd : dist x.val z.val / (k : ℝ) ≤ (dist x.val y.val + dist y.val z.val) / k :=
      div_le_div_of_nonneg_right (dist_triangle _ _ _) (kpos k).le
    rw [add_div] at hd
    exact hd.trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    have H : dist x y / k ≤ (0 : ℝ) := (Nat.le_ceil _).trans h.le
    have h₁ : x = y := dist_le_zero.mp (by simpa using (div_le_iff₀ (kpos k)).mp H)
    rw [h₁]

private theorem dist_eq (x y : Wide X k) : dist x y = (⌈dist x.val y.val / k⌉₊ : ℝ) := rfl

/-- The new distance lies between the rescaled distance and its unit translate. -/
private theorem bounds (x y : Wide X k) :
    dist x.val y.val / k ≤ dist x y ∧ dist x y < dist x.val y.val / k + 1 := by
  rw [dist_eq]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg dist_nonneg (kpos k).le)⟩

/-- The new distance bounds the old distance divided by the coarsening factor. -/
public theorem old_le (x y : Wide X k) : dist x.val y.val ≤ dist x y * k :=
  (div_le_iff₀ (kpos k)).mp (bounds x y).1

/-- For a vertex metric and coarsening factor at least two, the new distance is at most half
the old distance plus one half. -/
public theorem half (v : VertexMetric X) (hk : 2 ≤ k) (x y : Wide X k) :
    dist x y ≤ dist x.val y.val / 2 + 1 / 2 := by
  obtain ⟨n, hn⟩ := v.integer x.val y.val
  have h₁ : ⌈dist x.val y.val / k⌉₊ ≤ (n+1)/2 := by
    rw [Nat.ceil_le, div_le_iff₀ (kpos k), hn]
    exact_mod_cast (show n ≤ (n+1)/2 * k by
      have H := Nat.mul_le_mul_left ((n+1)/2) hk
      omega)
  have h₂ : 2 * ((↑((n+1)/2) : ℝ)) ≤ ↑n + 1 := by
    exact_mod_cast show 2 * ((n+1)/2) ≤ n+1 by omega
  rw [dist_eq]
  linarith [show (⌈dist x.val y.val / k⌉₊ : ℝ) ≤ ↑((n+1)/2) by exact_mod_cast h₁]

/-- Coarsening by a nonzero factor preserves the vertex metric property. -/
public theorem vertex (v : VertexMetric X) : VertexMetric (Wide X k) := by
  refine ⟨fun x y => ⟨_, dist_eq x y⟩, fun x y n hn => ?_⟩
  rcases hn.eq_or_lt with e | e
  · exact ⟨y, e.symm, by simp⟩
  have h₀ : (n : ℝ) < dist x.val y.val / k := by
    have H := (bounds x y).2
    rw [dist_eq] at e H
    have h₁ : (n : ℝ) + 1 ≤ (⌈dist x.val y.val / k⌉₊ : ℝ) := by exact_mod_cast e
    linarith
  have h₁ : (↑(n*k) : ℝ) ≤ dist x.val y.val := by
    rw [Nat.cast_mul]; exact ((lt_div_iff₀ (kpos k)).mp h₀).le
  obtain ⟨z, hz, he⟩ := v.cut x.val y.val (n*k) h₁
  let t : Wide X k := ⟨z⟩
  have h₂ : dist x t = n := by
    rw [dist_eq, show t.val = z from rfl, hz, Nat.cast_mul, mul_div_cancel_right₀ _ (kpos k).ne',
      Nat.ceil_natCast]
  have h₃ : dist t y ≤ ↑(⌈dist x.val y.val / k⌉₊ - n) := by
    rw [dist_eq, Nat.cast_le, Nat.ceil_le, Nat.cast_sub (by rw [dist_eq] at hn; exact_mod_cast hn),
      div_le_iff₀ (kpos k), sub_mul]
    rw [Nat.cast_mul] at hz
    have H := old_le x y
    rw [dist_eq] at H
    change dist z y.val ≤ _
    linarith
  have h₄ : n ≤ ⌈dist x.val y.val / k⌉₊ := by rw [dist_eq] at hn; exact_mod_cast hn
  rw [Nat.cast_sub h₄, ← dist_eq] at h₃
  exact ⟨t, h₂, by linarith [dist_triangle x t y]⟩

/-- A δ-hyperbolic metric becomes 4-hyperbolic after coarsening by a nonzero factor at least
`δ`. -/
public theorem hyp {δ : ℝ} (h : IsDeltaHyperbolic X δ) (hk : δ ≤ k) :
    IsDeltaHyperbolic (Wide X k) 4 := by
  refine ⟨by norm_num, fun w x y z => ?_⟩
  have H := cross_le h w.val x.val y.val z.val
  have h₁ := (bounds w y).2
  have h₂ := (bounds x z).2
  have h₃ := (bounds w x).1
  have h₄ := (bounds y z).1
  have h₅ := (bounds w z).1
  have h₆ := (bounds x y).1
  have hj : δ / (k : ℝ) ≤ 1 := (div_le_iff₀ (kpos k)).mpr (by rwa [one_mul])
  have H' := div_le_div_of_nonneg_right H (kpos k).le
  rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq]
  have aux (a b c : ℝ) (h' : a - 4 ≤ c ∨ b - 4 ≤ c) : min a b - 4 ≤ c := by
    rcases h' with h' | h' <;> linarith [min_le_left a b, min_le_right a b]
  apply aux
  rcases max_choice (dist w.val x.val + dist y.val z.val)
      (dist w.val z.val + dist x.val y.val) with e | e
  · right; rw [e, add_div, add_div, add_div, mul_div_assoc] at H'; linarith
  · left; rw [e, add_div, add_div, add_div, mul_div_assoc] at H'; linarith

/-- Finite closed balls are preserved. -/
public theorem balls (fin : ∀ x : X, ∀ r, {y : X | dist x y ≤ r}.Finite)
    (x : Wide X k) (r : ℝ) : {y : Wide X k | dist x y ≤ r}.Finite := by
  have hi : Function.Injective (val (X := X) (k := k)) := by rintro ⟨a⟩ ⟨b⟩ e; cases e; rfl
  refine ((fin x.val (r * k)).preimage hi.injOn).subset ?_
  intro y hy
  exact (old_le x y).trans (mul_le_mul_of_nonneg_right hy (kpos k).le)

variable {G : Type*} [Group G] [MulAction G X]

/-- The coarsening carries the original action. -/
public instance instAction : MulAction G (Wide X k) where
  smul a x := ⟨a • x.val⟩
  one_smul x := congrArg (Wide.mk (k := k)) (one_smul G x.val)
  mul_smul a b x := congrArg (Wide.mk (k := k)) (mul_smul a b x.val)

/-- An isometric action remains isometric after coarsening. -/
public instance instIso [IsIsometricSMul G X] : IsIsometricSMul G (Wide X k) := by
  refine ⟨fun g => isometry_iff_dist_eq.mpr fun x y => ?_⟩
  rw [dist_eq, dist_eq, show (g • x).val = g • x.val from rfl,
    show (g • y).val = g • y.val from rfl, dist_smul]

/-- Coarsening by a nonzero factor at least `A` turns `Movers G X A` into the mover bound with
additive constant three. -/
public theorem movers {A : ℝ} (ac : Movers G X A) (hk : A ≤ k) : Movers G (Wide X k) 3 := by
  intro g f x y u hxy gx gy fx fy
  have step {a : G} {z : Wide X k} (h : mv a z ≤ u) : mv a z.val ≤ u * k :=
    (old_le z (a • z)).trans (mul_le_mul_of_nonneg_right h (kpos k).le)
  apply ac g f x.val y.val (u * k) _ (step gx) (step gy) (step fx) (step fy)
  have h₀ := (bounds x y).2
  have h₁ := (lt_div_iff₀ (kpos k)).mp (show 2 + 100 * u < dist x.val y.val / k by linarith)
  linarith [kpos k]

/-- Properness of the orbit at each vertex survives coarsening. -/
public theorem proper (pr : ProperOrbit G X) : ProperOrbit G (Wide X k) := by
  intro x r
  refine (pr x.val (r * k)).subset ?_
  intro g hg
  exact (old_le x (g • x)).trans (mul_le_mul_of_nonneg_right hg (kpos k).le)

end Wide

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
