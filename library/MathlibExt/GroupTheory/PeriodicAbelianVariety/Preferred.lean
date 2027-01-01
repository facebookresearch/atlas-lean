/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Steps
import Mathlib.Tactic.Linarith

/-! # Excess bounds for slim systems of preferred sets -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- For `K ≥ 1`, a symmetric family of sets with a unit-scale bound and a triangle splitting
estimate, both with constant `K`. -/
public structure Slim {X : Type} [MetricSpace X] (P : X → X → Set X) (K : ℝ) : Prop where
  /-- The common bound is at least one. -/
  pos : 1 ≤ K
  /-- Swapping the endpoints preserves the preferred set. -/
  symm (a b : X) : P a b = P b a
  /-- For endpoints at distance at most one, the preferred set lies within `K` of the first. -/
  small {a b z : X} : dist a b ≤ 1 → z ∈ P a b → dist a z ≤ K
  /-- Each preferred point is within `K` of one of the other two preferred sets. -/
  split {a b z : X} (c : X) : z ∈ P a b → ∃ w, dist z w ≤ K ∧ (w ∈ P a c ∨ w ∈ P c b)

namespace Slim

variable {X : Type} [MetricSpace X] {P : X → X → Set X} {K : ℝ} {a b c z w : X}

private theorem change_view (a b z w : X) :
    gromovProduct z a b ≤ gromovProduct w a b + dist z w := by
  rw [gromovProduct_eq, gromovProduct_eq]
  linarith [dist_triangle z w a, dist_triangle z w b]

private theorem subinterval {u v : X} (path : dist a u + dist u v + dist v b = dist a b) (z : X) :
    gromovProduct z a b ≤ gromovProduct z u v := by
  rw [gromovProduct_eq, gromovProduct_eq]
  linarith [dist_triangle z u a, dist_triangle z v b, dist_comm a u]

private theorem shorten_left (h : dist a c + dist c b = dist a b) (z : X) :
    gromovProduct z a b ≤ gromovProduct z c b :=
  subinterval (by rwa [dist_self, add_zero]) z

private theorem shrink (S : Slim P K) (hz : z ∈ P a b) (path : dist a c + dist c b = dist a b)
    {R : ℝ} (ha : ∀ w ∈ P a c, gromovProduct w a c ≤ R)
    (hb : ∀ w ∈ P c b, gromovProduct w c b ≤ R) : gromovProduct z a b ≤ R + K := by
  obtain ⟨w, hw, h⟩ := S.split c hz
  refine (change_view a b z w).trans (add_le_add ?_ hw)
  rcases h with h | h
  · exact (subinterval (by rwa [dist_self, zero_add]) w).trans (ha w h)
  · exact (shorten_left path w).trans (hb w h)

private theorem unit (S : Slim P K) (hz : z ∈ P a b) (h : dist a b ≤ 1) :
    gromovProduct z a b ≤ K := by
  exact (gromovProduct_le_dist_left _ _ _).trans (by rw [dist_comm]; exact S.small h hz)

private theorem crude (S : Slim P K) (v : VertexMetric X) (hz : z ∈ P a b) :
    gromovProduct z a b ≤ (dist a b + 1) * K := by
  have hk := S.pos
  obtain ⟨n, hn⟩ := v.integer a b
  induction n generalizing a z with
  | zero =>
    rw [hn, Nat.cast_zero, zero_add, one_mul]
    exact unit S hz (by rw [hn]; simp)
  | succ n ih =>
    obtain ⟨p, hp, he⟩ := v.cut a b 1 (by rw [hn]; exact_mod_cast Nat.succ_pos n)
    rw [Nat.cast_one] at hp
    rw [Nat.cast_succ] at hn
    have hh : dist p b = n := by linarith
    have hw : K ≤ (dist p b + 1) * K := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg dist_nonneg (by linarith))
    have H := shrink S hz he (fun _ h => (unit S h hp.le).trans hw) (fun _ h => ih h hh)
    rw [← he, hp]
    linarith

/-- A convenient allowance for short intervals. -/
@[expose] public noncomputable def allowance (K : ℝ) : ℝ := 1000 * K * K

private theorem linear (S : Slim P K) (v : VertexMetric X) (hz : z ∈ P a b) :
    gromovProduct z a b ≤ allowance K + dist a b / 100 := by
  have hk := S.pos
  obtain ⟨n, hn⟩ := v.integer a b
  induction n using Nat.strong_induction_on generalizing a b z with
  | ind n ih =>
    by_cases h : dist a b ≤ 300 * K
    · have hm := mul_le_mul_of_nonneg_right (by linarith : dist a b + 1 ≤ 1000 * K)
        (show 0 ≤ K by linarith)
      unfold allowance
      linarith [crude S v hz, dist_nonneg (x := a) (y := b)]
    obtain ⟨c, hc, he⟩ := v.cut a b (n/2) (by rw [hn]; exact_mod_cast Nat.div_le_self n 2)
    have h₁ : (n : ℝ) ≤ 2 * (↑(n/2) : ℝ) + 1 := by exact_mod_cast show n ≤ 2*(n/2)+1 by omega
    have h₂ : 2 * (↑(n/2) : ℝ) ≤ n := by exact_mod_cast show 2*(n/2) ≤ n by omega
    have part {x y : X} (hx : dist x y + 100 * K ≤ dist a b) (w : X) (hw : w ∈ P x y) :
        gromovProduct w x y ≤ allowance K + dist a b / 100 - K := by
      obtain ⟨m, hm⟩ := v.integer x y
      have lt : m < n := by exact_mod_cast (show (m : ℝ) < n by linarith)
      linarith [ih m lt hw hm]
    linarith [shrink S hz he (part (by linarith)) (part (by linarith))]

/-- Uniform excess bound. -/
@[expose] public noncomputable def cost (K : ℝ) : ℝ := 2 * allowance K + 10 * K

private theorem trim (S : Slim P K) (hz : z ∈ P a b) (hc : a = c ∨
    dist a c + 3 * cost K ≤ dist z a + K)
    (old : ∀ w ∈ P a c, gromovProduct w a c ≤ cost K) :
    ∃ w ∈ P c b, dist z w ≤ K := by
  have hk := S.pos
  have hp : 0 ≤ allowance K := by
    unfold allowance
    have : 0 ≤ K := by linarith
    positivity
  have hh : 10 * K ≤ cost K := by unfold cost; linarith
  rcases hc with rfl | hc
  · exact ⟨z, hz, by rw [dist_self]; linarith⟩
  obtain ⟨w, hw, hw'⟩ := S.split c hz
  rcases hw' with h | h
  · have H := (change_view a c z w).trans (add_le_add (old w h) hw)
    rw [gromovProduct_eq] at H
    exfalso; linarith [dist_triangle z c a, dist_comm c a]
  exact ⟨w, h, hw⟩

private theorem choose_end {d e t : ℝ} (h : e ≤ d) (ht : 0 < t) (he : 0 < e)
    (hd : d ≤ e + t) : ∃ m : ℕ, (m : ℝ) < t ∧ m + e ≤ d ∧ d ≤ m + 3 * e + 1 ∧
      (m = 0 ∨ m + 3 * e ≤ d) := by
  by_cases h₀ : 0 ≤ d - 3 * e
  · let m := ⌊d - 3 * e⌋₊
    have h₁ : (m : ℝ) ≤ d - 3 * e := Nat.floor_le h₀
    have h₂ : d - 3 * e < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨m, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
  · exact ⟨0, by simpa, by simpa, by rw [Nat.cast_zero]; linarith, Or.inl rfl⟩

private theorem window (v : VertexMetric X) (ht : 0 < dist a b) {e : ℝ}
    (he : gromovProduct z a b = e) (hp : 0 < e) :
    ∃ u w, dist a u + dist u w + dist w b = dist a b ∧ dist u w ≤ 4 * e + 2 ∧
      dist a u < dist a b ∧ dist b w < dist a b ∧
      (a = u ∨ dist a u + 3 * e ≤ dist z a) ∧ (b = w ∨ dist b w + 3 * e ≤ dist z b) := by
  have h₁ := (he.ge.trans (gromovProduct_le_dist_left _ _ _))
  have h₂ := (he.ge.trans (gromovProduct_le_dist_right _ _ _))
  rw [gromovProduct_eq] at he
  obtain ⟨m, hm, hm₁, hm₂, hm₃⟩ := choose_end h₁ ht hp (by linarith)
  obtain ⟨n, hn, hn₁, hn₂, hn₃⟩ := choose_end h₂ ht hp (by linarith)
  obtain ⟨u, hu, h₃⟩ := v.cut a b m hm.le
  obtain ⟨w, hw, h₄⟩ := v.cut b u n (by linarith [dist_comm b u])
  rw [dist_comm b u, dist_comm w u] at h₄
  refine ⟨u, w, by linarith [dist_comm b w], by linarith, hu.trans_lt hm, hw.trans_lt hn, ?_, ?_⟩
  · rcases hm₃ with e | e
    · exact Or.inl (dist_eq_zero.mp (by rwa [e, Nat.cast_zero] at hu))
    · exact Or.inr (by rwa [hu])
  · rcases hn₃ with e | e
    · exact Or.inl (dist_eq_zero.mp (by rwa [e, Nat.cast_zero] at hw))
    · exact Or.inr (by rwa [hw])

/-- In a vertex metric, a point in a slim preferred set has Gromov product at most `cost K`
with the two endpoints. -/
private theorem excess (S : Slim P K) (v : VertexMetric X) (hz : z ∈ P a b) :
    gromovProduct z a b ≤ cost K := by
  have hk := S.pos
  have hp : 0 ≤ allowance K := by
    unfold allowance
    have : 0 ≤ K := by linarith
    positivity
  have hc : 10 * K ≤ cost K := by unfold cost; linarith
  obtain ⟨n, hn⟩ := v.integer a b
  induction n using Nat.strong_induction_on generalizing a b z with
  | ind n ih =>
    by_cases hs : dist a b ≤ 1
    · exact (unit S hz hs).trans (by linarith)
    by_contra! he
    have old {x y : X} (h : dist x y < dist a b) (p : X) (hw : p ∈ P x y) :
        gromovProduct p x y ≤ cost K := by
      obtain ⟨m, hm⟩ := v.integer x y
      exact ih m (by exact_mod_cast (show (m : ℝ) < n by linarith)) hw hm
    obtain ⟨u, w, h₀, h₁, hu, hw, h₂, h₃⟩ := window (a := a) (b := b) (z := z) v
      (by linarith) rfl (by linarith)
    obtain ⟨p, hp', hpz⟩ := trim S hz (h₂.imp_right (fun h => by linarith)) (old hu)
    rw [S.symm] at hp'
    obtain ⟨q, hq, hpq⟩ := trim S hp' (h₃.imp_right (fun h => by linarith [dist_triangle z p b]))
      (old hw)
    rw [S.symm] at hq
    have H := linear S v hq
    have h₄ := subinterval h₀ z
    have h₅ := change_view u w z q
    unfold cost at he
    linarith [dist_triangle z p q]

/-- Distance estimate to a third vertex for a point of a slim preferred set in a vertex
metric, given a distance coordinate accurate to `K`. -/
private theorem arm (S : Slim P K) (v : VertexMetric X) (hz : z ∈ P a b)
    {t : ℝ} (ht : |dist a z - t| ≤ K) (x : X) :
    dist z x ≤ max (dist a x - t) (dist b x - dist a b + t) + 2 * cost K + 3 * K := by
  obtain ⟨p, hp, H⟩ := S.split x hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  rcases H with he | he
  · have hu := S.excess v he
    rw [gromovProduct_eq, dist_comm p a] at hu
    linarith [dist_triangle a p z, dist_comm p z, dist_triangle z p x,
      le_max_left (dist a x - t) (dist b x - dist a b + t)]
  · have hu := S.excess v he
    rw [gromovProduct_eq, dist_comm x b] at hu
    linarith [dist_triangle a z b, dist_triangle z p b, dist_triangle z p x,
      le_max_right (dist a x - t) (dist b x - dist a b + t)]

/-- A vertex metric with a `Slim P K` system realising each interval distance coordinate to
within `K` is hyperbolic with constant `2 * cost K + 3 * K`. -/
public theorem hyperbolic (S : Slim P K) (v : VertexMetric X)
    (meet : ∀ a b : X, ∀ t : ℝ, 0 ≤ t → t ≤ dist a b → ∃ z ∈ P a b, |dist a z - t| ≤ K) :
    IsDeltaHyperbolic X (2 * cost K + 3 * K) := by
  have hk : 0 < K := by linarith [S.pos]
  refine ⟨by unfold cost allowance; positivity, fun a x b y => ?_⟩
  let t := gromovProduct a x b
  obtain ⟨z, hz, ht⟩ := meet a b t (gromovProduct_nonneg _ _ _) (gromovProduct_le_dist_right _ _ _)
  have h₁ := S.arm v hz ht x
  have h₂ := S.arm v hz ht y
  have he : t = (dist a x + dist a b - dist b x) / 2 := by
    rw [dist_comm b x]; exact gromovProduct_eq _ _ _
  rw [max_eq_left (by linarith : dist b x - dist a b + t ≤ dist a x - t)] at h₁
  rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq, dist_comm x b, sub_le_iff_le_add]
  rcases max_choice (dist a y - t) (dist b y - dist a b + t) with e | e
  · rw [e] at h₂
    exact min_le_of_left_le (by linarith [dist_triangle_left x y z])
  · rw [e] at h₂
    exact min_le_of_right_le (by linarith [dist_triangle_left x y z])

end Slim

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
