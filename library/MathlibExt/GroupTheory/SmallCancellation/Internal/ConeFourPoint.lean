/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.GuessedUniform

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hyperbolicity of the cone-off

This file proves `coneHyp_of_axGeo`: let the axes of a hyperbolic space be quasi-convex with bounded
overlaps (`GSpace.AxGeo`), let `i₀ + 3 ≤ r₀` and `i₀ ≤ i₁ ≤ r₀`, and suppose that for every point of
an axis and every `i ≥ i₁` there is a point of the same axis at distance between `2 ^ i / 2` and
`2 ^ i`. Then the cone-off of height `r₀` over the axes satisfies the four-point condition. The
constant depends on `r₀` only through a number `μ` as in `GSpace.gu_geod`, that is, with
`104 · 2 ^ i₀ m + 520 · 2 ^ i₀ + 8 r₀ + 40 ≤ 2 ^ m` for every `m ≥ μ`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ Q B i₀ : ℕ}

/-- For axes as in `AxGeo` and `μ` as in `GSpace.gu_geod`, some geodesic between two base points
passes within `errM i₀ μ` of every vertex of the guessed geodesic between them. -/
private theorem gu_at (G : AxGeo S x₀ Rel r₀ Q B i₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m) (a b : S.V) :
    ∃ (g : ℕ → {v // S.CVvalid x₀ Rel r₀ v}) (ℓ : ℕ), S.GeoSeq x₀ Rel r₀ g ℓ ∧
      g 0 = ⟨.base a, trivial⟩ ∧ g ℓ = ⟨.base b, trivial⟩ ∧
      ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, S.gu x₀ Rel i₀ (dep δ Q i₀) a b v.1 →
        ∃ j ≤ ℓ, (S.coneGraph x₀ Rel r₀).dist v (g j) ≤ errM i₀ μ := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  obtain ⟨g, hg, h0, hℓ⟩ := S.exists_geoSeq hr₀ (⟨.base a, trivial⟩ :
    {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base b, trivial⟩
  exact ⟨g, _, hg, h0, hℓ, fun v hv => gu_geod G μ hμ hg h0 hℓ v hv⟩

/-- The cone point at level `i ≥ i₀` above a point `u` of an axis lies on the guessed geodesic from
`u` to a base point `w`, if `2 ^ i` is at most `8` times the distance from `u` to the projection of
`w`. -/
private theorem anchor_gu {Y : Set S.V} {u w : S.V} (hu : u ∈ Y) {i L : ℕ}
    (hi₀ : i₀ ≤ i) (hfar : 2 ^ i ≤ 8 * S.d u (S.pr Y w)) :
    S.gu x₀ Rel i₀ L u w (.cone Y u i) := by
  have h0 := pr_self (Y := Y) u hu
  have t := S.d_tri u (S.pr Y u) (S.pr Y w)
  refine ⟨hi₀, by omega, Or.inl ?_⟩
  rw [S.d_comm, h0]; exact Nat.zero_le _

/-- **Cone points seen from base points**, for axes as in `AxGeo` and `μ` as in `GSpace.gu_geod`: if
`i₀ ≤ i ≤ r₀` and `2 ^ i / 2 ≤ d(y, u) ≤ 2 ^ i` for points `y`, `u` of an axis `Y`, then for every
base point `w` one of them, `a`, satisfies `d((Y, y, i), w) + i ≤ d(a, w) + 2 errM i₀ μ + 1` in the
cone-off. -/
private theorem cone_base_far (G : AxGeo S x₀ Rel r₀ Q B i₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m)
    {Y : Set S.V} {y u : S.V} {i : ℕ} (hx : S.CVvalid x₀ Rel r₀ (.cone Y y i)) (hu : u ∈ Y)
    (hi₀ : i₀ ≤ i) (h1 : 2 ^ i ≤ 2 * S.d y u) (h2 : S.d y u ≤ 2 ^ i) (w : S.V) :
    ∃ a, (a = y ∨ a = u) ∧ (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, hx⟩ ⟨.base w, trivial⟩ + i ≤
      (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ ⟨.base w, trivial⟩ + 2 * errM i₀ μ + 1 := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have tr := S.d_tri y (S.pr Y w) u
  have c := S.d_comm (S.pr Y w) u
  have hp : 0 < 2 ^ i := by positivity
  obtain ⟨a, ha, haY, haf, had⟩ : ∃ a, (a = y ∨ a = u) ∧ a ∈ Y ∧
      2 ^ i ≤ 8 * S.d a (S.pr Y w) ∧ S.d y a ≤ 2 ^ i := by
    by_cases h : 2 ^ i ≤ 8 * S.d y (S.pr Y w)
    · exact ⟨y, Or.inl rfl, hx.2.1, h, by rw [S.d_self]; omega⟩
    · exact ⟨u, Or.inr rfl, hu, by omega, h2⟩
  refine ⟨a, ha, ?_⟩
  have hz : S.CVvalid x₀ Rel r₀ (.cone Y a i) := ⟨hx.1, haY, hx.2.2.1, hx.2.2.2⟩
  obtain ⟨g, ℓ, hg, h0, hℓ, hgu⟩ := gu_at G μ hμ a w
  obtain ⟨j, hj, hd⟩ := hgu ⟨_, hz⟩ (anchor_gu haY hi₀ haf)
  have d1 := hg 0 j (Nat.zero_le _) hj
  have d2 := hg j ℓ hj le_rfl
  have d3 := hg 0 ℓ (Nat.zero_le _) le_rfl
  rw [h0] at d1 d3
  rw [hℓ] at d2 d3
  have e1 := cd_cone_cone hr₀ hx hz 0 had
  have lv := S.lvl_dist hr₀ (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base a, trivial⟩
  change i ≤ 0 + _ at lv
  have t1 := hc.dist_triangle (u := (⟨_, hx⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := ⟨_, hz⟩)
    (w := ⟨.base w, trivial⟩)
  have t2 := hc.dist_triangle (u := (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g j)
    (w := ⟨.base w, trivial⟩)
  have t3 := hc.dist_triangle (u := (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g j)
    (w := ⟨.base a, trivial⟩)
  have c1 : (S.coneGraph x₀ Rel r₀).dist (g j) ⟨.base a, trivial⟩ =
    (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ (g j) := SimpleGraph.dist_comm
  omega

/-- **Cone points seen from cone points**, for axes as in `AxGeo` and `μ` as in `GSpace.gu_geod`: if
`i₀ ≤ i ≤ r₀` and `2 ^ i / 2 ≤ d(y, u) ≤ 2 ^ i` for two points `y`, `u` of an axis `Y`, then for
every cone point `v` with the same property one of them, `a`, satisfies
`d((Y, y, i), v) + i ≤ d(a, v) + 6 errM i₀ μ + 3` in the cone-off. -/
private theorem cone_cone_far (G : AxGeo S x₀ Rel r₀ Q B i₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m)
    {Y : Set S.V} {y u : S.V} {i : ℕ} (hx : S.CVvalid x₀ Rel r₀ (.cone Y y i)) (hu : u ∈ Y)
    (hi₀ : i₀ ≤ i) (h1 : 2 ^ i ≤ 2 * S.d y u) (h2 : S.d y u ≤ 2 ^ i)
    {Y' : Set S.V} {y' u' : S.V} {j : ℕ} (hx' : S.CVvalid x₀ Rel r₀ (.cone Y' y' j)) (hu' : u' ∈ Y')
    (hj₀ : i₀ ≤ j) (h1' : 2 ^ j ≤ 2 * S.d y' u') (h2' : S.d y' u' ≤ 2 ^ j) :
    ∃ a, (a = y ∨ a = u) ∧
      (S.coneGraph x₀ Rel r₀).dist ⟨.cone Y y i, hx⟩ ⟨.cone Y' y' j, hx'⟩ + i ≤
      (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ ⟨.cone Y' y' j, hx'⟩ + 6 * errM i₀ μ + 3 := by
  have hr₀ : 1 ≤ r₀ := by have := G.one; have := G.le; omega
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  have hbig := G.big
  have hp : 0 < 2 ^ i := by positivity
  have hp' : 0 < 2 ^ j := by positivity
  have hpi : 2 ^ i₀ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi₀
  -- anchors far from each other's projections
  obtain ⟨a, b, ha, haY, hb, hbY, haf, hbf, had, hbd⟩ : ∃ a b, (a = y ∨ a = u) ∧ a ∈ Y ∧
      (b = y' ∨ b = u') ∧ b ∈ Y' ∧ 2 ^ i ≤ 8 * S.d a (S.pr Y b) ∧ 2 ^ j ≤ 8 * S.d b (S.pr Y' a) ∧
      S.d y a ≤ 2 ^ i ∧ S.d y' b ≤ 2 ^ j := by
    have pick : ∀ p : S.V, ∃ a, (a = y ∨ a = u) ∧ a ∈ Y ∧ 2 ^ i ≤ 4 * S.d a p ∧
        S.d y a ≤ 2 ^ i := by
      intro p
      have tr := S.d_tri y p u
      have c := S.d_comm p u
      by_cases h : 2 ^ i ≤ 4 * S.d y p
      · exact ⟨y, Or.inl rfl, hx.2.1, h, by rw [S.d_self]; omega⟩
      · exact ⟨u, Or.inr rfl, hu, by omega, h2⟩
    have pick' : ∀ p : S.V, ∃ b, (b = y' ∨ b = u') ∧ b ∈ Y' ∧ 2 ^ j ≤ 4 * S.d b p ∧
        S.d y' b ≤ 2 ^ j := by
      intro p
      have tr := S.d_tri y' p u'
      have c := S.d_comm p u'
      by_cases h : 2 ^ j ≤ 4 * S.d y' p
      · exact ⟨y', Or.inl rfl, hx'.2.1, h, by rw [S.d_self]; omega⟩
      · exact ⟨u', Or.inr rfl, hu', by omega, h2'⟩
    by_cases hYY : Y = Y'
    · subst hYY
      rcases Nat.le_total i j with hij | hij
      · -- fix the anchor of the lower vertex
        have hle : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
        obtain ⟨b, hb, hbY, hbf, hbd⟩ := pick' y
        have e1 := pr_self (Y := Y) y hx.2.1
        have e2 := pr_self (Y := Y) b hbY
        have t1 := S.d_tri b (S.pr Y y) y
        have t2 := S.d_tri b y (S.pr Y b)
        have t3 := S.d_tri y (S.pr Y b) b
        have c1 := S.d_comm (S.pr Y y) y
        have c2 := S.d_comm b y
        have c3 := S.d_comm (S.pr Y b) b
        exact ⟨y, b, Or.inl rfl, hx.2.1, hb, hbY, by omega, by omega, by rw [S.d_self]; omega, hbd⟩
      · have hle : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hij
        obtain ⟨a, ha, haY, haf, had⟩ := pick y'
        have e1 := pr_self (Y := Y) y' hx'.2.1
        have e2 := pr_self (Y := Y) a haY
        have t1 := S.d_tri a (S.pr Y y') y'
        have t3 := S.d_tri y' (S.pr Y a) a
        have c1 := S.d_comm (S.pr Y y') y'
        have c2 := S.d_comm a y'
        have c3 := S.d_comm (S.pr Y a) a
        exact ⟨a, y', ha, haY, Or.inl rfl, hx'.2.1, by omega, by omega, had, by
          rw [S.d_self]; omega⟩
    · obtain ⟨a, ha, haY, haf, had⟩ := pick (S.pr Y y')
      obtain ⟨b, hb, hbY, hbf, hbd⟩ := pick' (S.pr Y' a)
      have hpx := pr_axis G hx.1 hx'.1 hYY hx'.2.1 hbY
      have t1 := S.d_tri a (S.pr Y b) (S.pr Y y')
      have c1 := S.d_comm (S.pr Y b) (S.pr Y y')
      exact ⟨a, b, ha, haY, hb, hbY, by omega, by omega, had, hbd⟩
  refine ⟨a, ha, ?_⟩
  have hz : S.CVvalid x₀ Rel r₀ (.cone Y a i) := ⟨hx.1, haY, hx.2.2.1, hx.2.2.2⟩
  have hz' : S.CVvalid x₀ Rel r₀ (.cone Y' b j) := ⟨hx'.1, hbY, hx'.2.2.1, hx'.2.2.2⟩
  obtain ⟨g, ℓ, hg, h0, hℓ, hgu⟩ := gu_at G μ hμ a b
  obtain ⟨s, hs, hds⟩ := hgu ⟨_, hz⟩ (anchor_gu haY hi₀ haf)
  obtain ⟨t, ht, hdt⟩ := hgu ⟨_, hz'⟩ (gu_symm (anchor_gu hbY hj₀ hbf))
  have dcomm : ∀ a b : {v // S.CVvalid x₀ Rel r₀ v},
      (S.coneGraph x₀ Rel r₀).dist a b = (S.coneGraph x₀ Rel r₀).dist b a :=
    fun a b => SimpleGraph.dist_comm
  have d1 := hg 0 s (Nat.zero_le _) hs
  have d2 := hg s ℓ hs le_rfl
  have d3 := hg 0 t (Nat.zero_le _) ht
  have d4 := hg t ℓ ht le_rfl
  rw [h0] at d1 d3
  rw [hℓ] at d2 d4
  have dst : (S.coneGraph x₀ Rel r₀).dist (g s) (g t) ≤ (t - s) + (s - t) := by
    rcases Nat.le_total s t with h | h
    · rw [hg s t h ht]; omega
    · rw [dcomm, hg t s h hs]; omega
  have e1 := cd_cone_cone hr₀ hx hz 0 had
  have e2 := cd_cone_cone hr₀ hx' hz' 0 hbd
  -- levels
  have l1 := S.lvl_dist hr₀ (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base a, trivial⟩
  have l2 := S.lvl_dist hr₀ (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base b, trivial⟩
  have l3 := S.lvl_dist hr₀ (⟨_, hz'⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base a, trivial⟩
  change i ≤ 0 + _ at l1
  change i ≤ 0 + _ at l2
  change j ≤ 0 + _ at l3
  have u2 := S.coneOff_d_cone_base hr₀ Y' b j hz'
  change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at u2
  have t1 := hc.dist_triangle (u := (⟨_, hx⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := ⟨_, hz⟩)
    (w := ⟨_, hx'⟩)
  have t2 := hc.dist_triangle (u := (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g s)
    (w := ⟨_, hx'⟩)
  have t3 := hc.dist_triangle (u := g s) (v := g t) (w := (⟨_, hx'⟩ :
    {v // S.CVvalid x₀ Rel r₀ v}))
  have t4 := hc.dist_triangle (u := g t) (v := (⟨_, hz'⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (w := ⟨_, hx'⟩)
  have c1 := dcomm (g t) ⟨_, hz'⟩
  have c2 := dcomm (⟨_, hz'⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨_, hx'⟩
  -- distances along the geodesic
  have q1 := hc.dist_triangle (u := (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g s)
    (w := ⟨.base a, trivial⟩)
  have q2 := hc.dist_triangle (u := (⟨_, hz⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g s)
    (w := ⟨.base b, trivial⟩)
  have q3 := hc.dist_triangle (u := g t) (v := (⟨_, hz'⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (w := ⟨.base b, trivial⟩)
  have q4 := hc.dist_triangle (u := (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨_, hx'⟩) (w := g t)
  have q5 := hc.dist_triangle (u := (⟨_, hx'⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
    (v := ⟨_, hz'⟩) (w := g t)
  have q6 := hc.dist_triangle (u := (⟨_, hz'⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (v := g t)
    (w := ⟨.base a, trivial⟩)
  have c3 := dcomm (g s) ⟨.base a, trivial⟩
  have c4 := dcomm (g t) ⟨.base a, trivial⟩
  omega

/-- **Extending the four-point condition** from a set `𝒷` to a larger set `𝒢`, for a symmetric `d`
that satisfies the triangle inequality: if it holds on `𝒷` with the error `E`, and every `x ∈ 𝒢` has
a height `i` such that for every `w ∈ 𝒢` some `a ∈ 𝒷` satisfies `d(x, w) + i ≤ d(a, w) + c` and
`d(a, x) ≤ i + 1`, then it holds on `𝒢` with the error `E + 4 (c + 1)`. -/
private theorem four_ext {V : Type} (d : V → V → ℕ) (dc : ∀ a b, d a b = d b a)
    (dt : ∀ a b c, d a c ≤ d a b + d b c) (𝒷 𝒢 : Set V) (E c : ℕ) (hsub : 𝒷 ⊆ 𝒢)
    (h4 : ∀ x ∈ 𝒷, ∀ y ∈ 𝒷, ∀ z ∈ 𝒷, ∀ w ∈ 𝒷,
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + E)
    (hfar : ∀ x ∈ 𝒢, ∃ i, ∀ w ∈ 𝒢, ∃ a ∈ 𝒷, d x w + i ≤ d a w + c ∧ d a x ≤ i + 1) :
    ∀ x ∈ 𝒢, ∀ y ∈ 𝒢, ∀ z ∈ 𝒢, ∀ w ∈ 𝒢,
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + (E + 4 * (c + 1)) := by
  have s1 : ∀ x ∈ 𝒢, ∀ y ∈ 𝒷, ∀ z ∈ 𝒷, ∀ w ∈ 𝒷,
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + (E + (c + 1)) := by
    intro x hx y hy z hz w hw
    obtain ⟨i, hi⟩ := hfar x hx
    obtain ⟨a, ha, h1, h2⟩ := hi y (hsub hy)
    have h := h4 a ha y hy z hz w hw
    have t1 := dt a x z
    have t2 := dt a x w
    simp only [max_def] at h ⊢
    split_ifs at h ⊢ <;> omega
  have s2 : ∀ x ∈ 𝒢, ∀ y ∈ 𝒢, ∀ z ∈ 𝒷, ∀ w ∈ 𝒷,
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + (E + 2 * (c + 1)) := by
    intro x hx y hy z hz w hw
    obtain ⟨i, hi⟩ := hfar y hy
    obtain ⟨a, ha, h1, h2⟩ := hi x hx
    have h := s1 x hx a ha z hz w hw
    have t1 := dt a y z
    have t2 := dt a y w
    have c1 := dc x y
    have c2 := dc x a
    simp only [max_def] at h ⊢
    split_ifs at h ⊢ <;> omega
  have s3 : ∀ x ∈ 𝒢, ∀ y ∈ 𝒢, ∀ z ∈ 𝒢, ∀ w ∈ 𝒷,
      d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + (E + 3 * (c + 1)) := by
    intro x hx y hy z hz w hw
    obtain ⟨i, hi⟩ := hfar z hz
    obtain ⟨a, ha, h1, h2⟩ := hi w (hsub hw)
    have h := s2 x hx y hy a ha w hw
    have t1 := dt x z a
    have t2 := dt y z a
    have c1 := dc z a
    simp only [max_def] at h ⊢
    split_ifs at h ⊢ <;> omega
  intro x hx y hy z hz w hw
  obtain ⟨i, hi⟩ := hfar w hw
  obtain ⟨a, ha, h1, h2⟩ := hi z hz
  have h := s3 x hx y hy z hz a ha
  have t1 := dt x w a
  have t2 := dt y w a
  have c1 := dc w a
  have c2 := dc z w
  have c3 := dc z a
  simp only [max_def] at h ⊢
  split_ifs at h ⊢ <;> omega

end GSpace

-- As the distance is symmetric, this is `MinimumConditionCountable.Rotations.System.FourPoint` for
-- the distance of the cone-off, with the additive error `2 * Δ` and the points in another order.
/-- The cone-off satisfies the four-point condition with constant `Δ`. -/
def ConeHyp {δ : ℕ} (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (r₀ Δ : ℕ) : Prop :=
  ∀ a b u v : {v // S.CVvalid x₀ Rel r₀ v},
    (S.coneGraph x₀ Rel r₀).dist a b + (S.coneGraph x₀ Rel r₀).dist u v ≤
      max ((S.coneGraph x₀ Rel r₀).dist a u + (S.coneGraph x₀ Rel r₀).dist b v)
        ((S.coneGraph x₀ Rel r₀).dist a v + (S.coneGraph x₀ Rel r₀).dist b u) + 2 * Δ

/-- **The cone-off is hyperbolic**: let the axes satisfy `AxGeo`, let `i₀ + 3 ≤ r₀` and
`i₀ ≤ i₁ ≤ r₀`, let `μ` be as in `GSpace.gu_geod`, and suppose that for every point of an axis and
every `i ≥ i₁` there is a point of the same axis at distance between `2 ^ i / 2` and `2 ^ i`. Then
the cone-off satisfies the four-point condition with the constant
`delB i₀ μ + 12 errM i₀ μ + 4 i₁ + 12`, which depends on the cone height `r₀` only through `μ`. -/
theorem coneHyp_of_axGeo {δ : ℕ} {S : GSpace Γ δ} {x₀ : S.V} {Rel : Set Γ} {r₀ Q B i₀ : ℕ}
    (G : GSpace.AxGeo S x₀ Rel r₀ Q B i₀) (h3 : i₀ + 3 ≤ r₀) (μ : ℕ)
    (hμ : ∀ m, μ ≤ m → 104 * 2 ^ i₀ * m + 520 * 2 ^ i₀ + 8 * r₀ + 40 ≤ 2 ^ m) (i₁ : ℕ)
    (hi₁ : i₀ ≤ i₁) (hir : i₁ ≤ r₀)
    (unb : ∀ Y ∈ S.axes x₀ Rel, ∀ y ∈ Y, ∀ i, i₁ ≤ i →
      ∃ u ∈ Y, 2 ^ i ≤ 2 * S.d y u ∧ S.d y u ≤ 2 ^ i) :
    ConeHyp S x₀ Rel r₀ (GSpace.delB i₀ μ + 12 * GSpace.errM i₀ μ + 4 * i₁ + 12) := by
  have hr₀ : 1 ≤ r₀ := by omega
  have h1 := G.one
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  let 𝒷 : Set {v // S.CVvalid x₀ Rel r₀ v} := {v | ∃ a, v = ⟨.base a, trivial⟩}
  let 𝒢 : Set {v // S.CVvalid x₀ Rel r₀ v} := {v | (∃ a, v = ⟨.base a, trivial⟩) ∨
    ∃ Y y i, ∃ h : S.CVvalid x₀ Rel r₀ (.cone Y y i), v = ⟨.cone Y y i, h⟩ ∧ i₁ ≤ i}
  have hfar : ∀ x ∈ 𝒢, ∃ i, ∀ w ∈ 𝒢, ∃ a ∈ 𝒷, (S.coneGraph x₀ Rel r₀).dist x w + i ≤
      (S.coneGraph x₀ Rel r₀).dist a w + (6 * GSpace.errM i₀ μ + 3) ∧
      (S.coneGraph x₀ Rel r₀).dist a x ≤ i + 1 := by
    rintro x (⟨a, rfl⟩ | ⟨Y, y, i, hx, rfl, hi⟩)
    · exact ⟨0, fun w _ => ⟨_, ⟨a, rfl⟩, by omega, by rw [SimpleGraph.dist_self]; omega⟩⟩
    · obtain ⟨u, hu, hu1, hu2⟩ := unb Y hx.1 y hx.2.1 i hi
      have near : ∀ a, (a = y ∨ a = u) →
          (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩ ⟨.cone Y y i, hx⟩ ≤ i + 1 := by
        rintro a (rfl | rfl)
        · have := S.coneOff_d_cone_base hr₀ Y a i hx
          change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at this
          rw [SimpleGraph.dist_comm] at this
          omega
        · have hz : S.CVvalid x₀ Rel r₀ (.cone Y a i) := ⟨hx.1, hu, hx.2.2.1, hx.2.2.2⟩
          have := S.coneOff_d_cone_base hr₀ Y a i hz
          change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at this
          rw [SimpleGraph.dist_comm] at this
          have e := GSpace.cd_cone_cone hr₀ hx hz 0 hu2
          rw [SimpleGraph.dist_comm] at e
          have t := hc.dist_triangle (u := (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
            (v := ⟨_, hz⟩) (w := ⟨_, hx⟩)
          omega
      refine ⟨i, ?_⟩
      rintro w (⟨b, rfl⟩ | ⟨Y', y', j, hx', rfl, hj⟩)
      · obtain ⟨a, ha, h⟩ := GSpace.cone_base_far G μ hμ hx hu (by omega) hu1 hu2 b
        exact ⟨_, ⟨a, rfl⟩, by omega, near a ha⟩
      · obtain ⟨u', hu', hu1', hu2'⟩ := unb Y' hx'.1 y' hx'.2.1 j hj
        obtain ⟨a, ha, h⟩ := GSpace.cone_cone_far G μ hμ hx hu (by omega) hu1 hu2 hx' hu'
          (by omega) hu1' hu2'
        exact ⟨_, ⟨a, rfl⟩, by omega, near a ha⟩
  have h𝒢 := GSpace.four_ext (fun a b => (S.coneGraph x₀ Rel r₀).dist a b)
    (fun a b => SimpleGraph.dist_comm) (fun a b c => hc.dist_triangle) 𝒷 𝒢
    (2 * GSpace.delB i₀ μ) (6 * GSpace.errM i₀ μ + 3) (fun v hv => Or.inl hv) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
      exact GSpace.four_base G h3 μ hμ x y z w) hfar
  -- every vertex is close to a good one
  have hnear : ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, ∃ v' ∈ 𝒢,
      (S.coneGraph x₀ Rel r₀).dist v v' ≤ i₁ + 1 := by
    rintro ⟨vr, hv⟩
    cases vr with
    | base a => exact ⟨_, Or.inl ⟨a, rfl⟩, by rw [SimpleGraph.dist_self]; omega⟩
    | cone Y y i =>
      by_cases hi : i₁ ≤ i
      · exact ⟨_, Or.inr ⟨Y, y, i, hv, rfl, hi⟩, by rw [SimpleGraph.dist_self]; omega⟩
      · refine ⟨_, Or.inl ⟨y, rfl⟩, ?_⟩
        have := S.coneOff_d_cone_base hr₀ Y y i hv
        change (S.coneGraph x₀ Rel r₀).dist _ _ ≤ _ at this
        omega
    | apex Y =>
      obtain ⟨y, hy⟩ := GSpace.axes_ne hv
      have hz : S.CVvalid x₀ Rel r₀ (.cone Y y r₀) := ⟨hv, hy, hr₀, le_rfl⟩
      refine ⟨_, Or.inr ⟨Y, y, r₀, hz, rfl, hir⟩, ?_⟩
      rw [S.apex_cone_dist hr₀ Y y r₀ hz hv]; omega
  intro a b u v
  obtain ⟨a', ha', da⟩ := hnear a
  obtain ⟨b', hb', db⟩ := hnear b
  obtain ⟨u', hu', du⟩ := hnear u
  obtain ⟨v', hv', dv⟩ := hnear v
  have h := h𝒢 a' ha' b' hb' u' hu' v' hv'
  beta_reduce at h
  have move : ∀ p q p' q' : {v // S.CVvalid x₀ Rel r₀ v},
      (S.coneGraph x₀ Rel r₀).dist p p' ≤ i₁ + 1 → (S.coneGraph x₀ Rel r₀).dist q q' ≤ i₁ + 1 →
      (S.coneGraph x₀ Rel r₀).dist p q ≤ (S.coneGraph x₀ Rel r₀).dist p' q' + 2 * (i₁ + 1) ∧
      (S.coneGraph x₀ Rel r₀).dist p' q' ≤ (S.coneGraph x₀ Rel r₀).dist p q + 2 * (i₁ + 1) := by
    intro p q p' q' h1 h2
    have t1 := hc.dist_triangle (u := p) (v := p') (w := q)
    have t2 := hc.dist_triangle (u := p') (v := q') (w := q)
    have t3 := hc.dist_triangle (u := p') (v := p) (w := q')
    have t4 := hc.dist_triangle (u := p) (v := q) (w := q')
    have c1 : (S.coneGraph x₀ Rel r₀).dist q' q = (S.coneGraph x₀ Rel r₀).dist q q' :=
      SimpleGraph.dist_comm
    have c2 : (S.coneGraph x₀ Rel r₀).dist p' p = (S.coneGraph x₀ Rel r₀).dist p p' :=
      SimpleGraph.dist_comm
    omega
  have m1 := (move a b a' b' da db).1
  have m2 := (move u v u' v' du dv).1
  have m3 := (move a u a' u' da du).2
  have m4 := (move b v b' v' db dv).2
  have m5 := (move a v a' v' da dv).2
  have m6 := (move b u b' u' db du).2
  simp only [max_def] at h ⊢
  split_ifs at h ⊢ <;> omega

end MathlibExt.GroupTheory.SmallCancellation.Internal
