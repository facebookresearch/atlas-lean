/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Corner
import Mathlib.Tactic.Linarith

/-! # Recovering the two run lengths from a common axis -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ L A s t u w : ℝ} {x y z : X} {f g : G} {S T : Set X}

/-- An invariant set with labelled corners, a two-step segment of lengths `s ≤ t`, and bounds
on spacing, displacement and splitting. -/
public structure Track (f : G) (L s t : ℝ) (S : Set X) : Prop where
  /-- The shorter run length exceeds `10 ^ 9 * L`. -/
  long : 10 ^ 9 * L < s
  /-- The first run length does not exceed the second. -/
  order : s ≤ t
  /-- The shift is at least the sum of the run lengths minus `8 * L`. -/
  shift_lower : s + t - 8 * L ≤ shift X f
  /-- On the set the move exceeds the shift by at most `7 * L`. -/
  near (a : X) : a ∈ S → mv f a ≤ shift X f + 7 * L
  /-- Each point has two labelled arms of length at least `s` with noncommuting labels. -/
  exists_corner (a : X) : a ∈ S → ∃ (p q : X) (r r' : G), p ∈ S ∧ q ∈ S ∧
    s ≤ dist a p ∧ s ≤ dist a q ∧ ¬ Commute r r' ∧
    mv r a ≤ L ∧ mv r p ≤ L ∧ mv r' a ≤ L ∧ mv r' q ≤ L
  /-- Some point and its translate are joined in the set by strokes of lengths `s` and `t`. -/
  segment : ∃ x y : X, x ∈ S ∧ y ∈ S ∧ f • x ∈ S ∧ dist x y = s ∧ dist y (f • x) = t ∧
    Stroke G L x y ∧ Stroke G L y (f • x)
  /-- The translation preserves the set. -/
  forward (a : X) : a ∈ S → f • a ∈ S
  /-- The inverse translation preserves the set. -/
  backward (a : X) : a ∈ S → f⁻¹ • a ∈ S
  /-- Each point and its translate have a two-stroke split with lengths ≤ `t` and excess ≤ `L`. -/
  split (a : X) : a ∈ S → ∃ b : X, b ∈ S ∧ dist a b ≤ t ∧ dist b (f • a) ≤ t ∧
    dist a b + dist b (f • a) ≤ dist a (f • a) + L ∧ Stroke G L a b ∧ Stroke G L b (f • a)
  /-- Distinct points of the set have distance at least `s - 20 * L`. -/
  spaced (a b : X) : a ∈ S → b ∈ S → a ≠ b → s - 20 * L ≤ dist a b

namespace Track

omit [IsIsometricSMul G X] in
private theorem nearest (p : Track f L s t S) (v : VertexMetric X) (z : X) :
    ∃ a ∈ S, ∀ b ∈ S, dist z a ≤ dist z b := by
  classical
  let P (n : ℕ) := ∃ a ∈ S, dist z a = n
  have ex : ∃ n, P n := by
    obtain ⟨x, _, hx, _⟩ := p.segment
    obtain ⟨n, hn⟩ := v.integer z x
    exact ⟨n, x, hx, hn⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec ex
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := v.integer z b
  rw [he, hn]
  exact_mod_cast Nat.find_min' ex (show P n from ⟨b, hb, hn⟩)

omit [IsIsometricSMul G X] in
private theorem large (p : Track f L s t S) (hd : 1 ≤ δ) (hl : δ ≤ L) :
    20 * δ < shift X f := by linarith [p.shift_lower, p.order, p.long]

private theorem near_of_mem (p : Track f L s t S) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hl : δ ≤ L) (hc : Commute f g)
    (hx : x ∈ S) : Near g L x := by
  unfold Near
  linarith [p.near x hx, mv_of_commute v h hd (p.large hd hl) hc x]

private theorem corner_of_mem (p : Track f L s t S) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hl : δ ≤ L) (hc : Commute f g)
    (hx : x ∈ S) : Corner g L x := by
  obtain ⟨a, b, r, r', ha, hb, h₁, h₂, hrr, hr, hr', hs, hs'⟩ := p.exists_corner x hx
  have H {z : X} (hz : z ∈ S) := p.near_of_mem v h hd hl hc hz
  exact ⟨H hx, a, b, r, r', H ha, H hb, by linarith [p.long], by linarith [p.long],
    hrr, hr, hr', hs, hs'⟩

private theorem covers (p : Track f L s t S) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (hl : δ ≤ L) (hz : Near f L z) :
    ∃ a b : X, a ∈ S ∧ b ∈ S ∧ dist a b ≤ t ∧ Stroke G L a b ∧
      dist z a + dist z b ≤ dist a b + 1000 * L := by
  obtain ⟨x, hx, hmin⟩ := p.nearest v z
  have hx' : mv f x ≤ shift X f + 22 * L := by linarith [p.near x hx]
  have H := near_side v h hd (p.large hd hl) hl hz hx'
  have h₁ := hmin (f • x) (p.forward x hx)
  have h₂ := hmin (f⁻¹ • x) (p.backward x hx)
  have h₃ := p.large hd hl
  have h₄ : 54 * L < shift X f := by linarith [p.shift_lower, p.long, p.order]
  have h₅ : min (dist z (f • x)) (dist z (f⁻¹ • x)) ≤ shift X f - dist z x + 54 * L := by
    rcases max_choice (dist z x - shift X f) (shift X f - dist z x) with e | e
    · rw [e] at H; linarith [le_min h₁ h₂]
    · rwa [e] at H
  have h₆ : ∃ a ∈ S, dist z a + dist z (f • a) ≤ dist a (f • a) + 54 * L := by
    rcases min_le_iff.mp h₅ with hj | hj
    · refine ⟨x, hx, ?_⟩
      change _ ≤ mv f x + _
      linarith [shift_le f x]
    · refine ⟨f⁻¹ • x, p.backward x hx, ?_⟩
      rw [smul_inv_smul, dist_comm (f⁻¹ • x) x]
      change _ ≤ mv f⁻¹ x + _
      rw [mv_inv]; linarith [shift_le f x]
  obtain ⟨a, ha, hh⟩ := h₆
  obtain ⟨b, hb, hab, hbc, hd', p₁, p₂⟩ := p.split a ha
  have h₇ := cross_le h z a b (f • a)
  rcases max_choice (dist z a + dist b (f • a)) (dist z (f • a) + dist a b) with e | e
  · rw [e] at h₇
    exact ⟨b, f • a, hb, p.forward a ha, hbc, p₂, by linarith⟩
  · rw [e] at h₇
    exact ⟨a, b, ha, hb, hab, p₁, by linarith⟩

private theorem nearby (p : Track f L s t S) (q : Track g L u w T) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A) (ct : RigidCentre G)
    (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L) (hc : Commute f g) (hx : x ∈ S) :
    ∃ y ∈ T, dist x y ≤ 10 ^ 7 * L := by
  have H := p.corner_of_mem v h hd hl hc hx
  obtain ⟨a, b, ha', hb', _, hr, he⟩ := q.covers v h hd hl H.1
  have hq {z : X} (hz : z ∈ T) := q.near_of_mem v h hd hl (Commute.refl g) hz
  rcases H.excluded v h hd ac ct ha hA hl (q.large hd hl) (hq ha') (hq hb') hr he with h₁ | h₂
  · exact ⟨a, ha', h₁⟩
  · exact ⟨b, hb', h₂⟩

/-- Upper bound on the second track’s short distance in terms of the first for commuting
tracks under the stated action, mover, centraliser and scale hypotheses. -/
public theorem short_le (p : Track f L s t S) (q : Track g L u w T) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A) (ct : RigidCentre G)
    (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L) (hc : Commute f g) : u ≤ s + 10 ^ 8 * L := by
  obtain ⟨x, y, hx, hy, _, e, _⟩ := p.segment
  obtain ⟨a, ha', h₁⟩ := p.nearby q v h hd ac ct ha hA hl hc hx
  obtain ⟨b, hb', h₂⟩ := p.nearby q v h hd ac ct ha hA hl hc hy
  have hne : a ≠ b := by
    rintro rfl
    linarith [p.long, dist_triangle_right x y a]
  linarith [q.spaced a b ha' hb' hne, dist_triangle a x b, dist_triangle x y b, dist_comm x a]

/-- Upper bound on the first track’s long distance in terms of the second for commuting tracks
under the stated action, mover, centraliser and scale hypotheses. -/
public theorem long_le (p : Track f L s t S) (q : Track g L u w T) (v : VertexMetric X)
    (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ) (ac : Movers G X A) (ct : RigidCentre G)
    (ha : 0 ≤ A) (hA : A ≤ L) (hl : δ ≤ L) (hc : Commute f g) : t ≤ w + 10 ^ 8 * L := by
  obtain ⟨o, x, _, hx, hy, _, e, _, hr⟩ := p.segment
  let y := f • o
  change dist x y = t at e
  obtain ⟨z, hz, hz₁, hz₂⟩ := cut_diff v x y (t := 0) le_rfl dist_nonneg
  rw [dist_comm x z] at hz hz₁ hz₂
  have h₁ : mv g x ≤ shift X g + 19 * L := by
    linarith [p.near x hx, mv_of_commute v h hd (p.large hd hl) hc x]
  have h₂ : mv g y ≤ shift X g + 19 * L := by
    linarith [p.near y hy, mv_of_commute v h hd (p.large hd hl) hc y]
  have h₃ : Near g L z := by
    have H := move_of_between h (x := x) (z := z) (y := y) (by rwa [dist_comm x z]) g _ h₁ h₂
    unfold Near; unfold mv at h₁ h₂ ⊢; linarith
  obtain ⟨a, b, ha', hb', hw, _, h₄⟩ := q.covers v h hd hl h₃
  have h₅ : ∃ c ∈ T, 2 * dist z c ≤ w + 1000 * L := by
    rcases le_total (dist z a) (dist z b) with e' | e'
    · exact ⟨a, ha', by linarith⟩
    · exact ⟨b, hb', by linarith⟩
  obtain ⟨c, hc', hd'⟩ := h₅
  have hj := q.corner_of_mem v h hd hl (Commute.refl g) hc'
  by_contra! hh
  have hx' : Near g L x := by unfold Near; linarith
  have hy' : Near g L y := by unfold Near; linarith
  have hp := mid_overlap v h hd hl (q.large hd hl) hx' hy' h₃ hj.1 hz
    (by linarith [q.long, q.order]) (by linarith [q.long, q.order]) (by linarith) (by linarith)
  rcases hj.excluded v h hd ac ct ha hA hl (q.large hd hl) hx' hy' hr hp with H | H
  · linarith [dist_triangle z c x]
  · linarith [dist_triangle z c y]

end Track

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
